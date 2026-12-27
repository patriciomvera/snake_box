import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136355146301546) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 107764488667204) (lf 103915728511141) (lf 103915728511141)) (lf 16644833497) (lf 3195149)) (node (node (lf 10805715085) (lf 123159530176596) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 118759605043220) (lf 135802102669479) (lf 135802102669479)) (lf 15504007331) (lf 3424599)) (node (node (lf 18143888187405) (lf 1130514566540247052) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833775) (lf 1071975470382039088) (lf 140200551833775) (lf 140200551833775)) (lf 61030076833839) (lf 123155772080156)) (node (node (lf 10773348923200854310916) (lf 134703463465030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1486246156383641666) (lf 8523800631) (lf 128654404042796))) (node (node (node (lf 4630618117) (lf 136351656640566) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 7231790286609372577804) (lf 3154468903) (lf 3154468903)) (lf 9224362949183415074970) (lf 3522845)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (node (lf 12886417590) (lf 828753601236353050) (lf 12886417590) (lf 12886417590)) (lf 1892455) (lf 3506533)) (node (node (lf 103914386137229) (lf 1130517865746268182) (lf 103914386137229) (lf 103914386137229)) (lf 106115691389089) (lf 1958125) (lf 8043645193033766928412)) (node (node (lf 100067236438178) (lf 765688911594078220) (lf 100067236438178) (lf 100067236438178)) (lf 14027448519) (lf 16711884985) (lf 128655075131446))) (node (node (node (lf 9664798852) (lf 9150449853951027707962) (lf 9664798852) (lf 9664798852)) (node (lf 8781505959783715651750) (lf 972868788372684812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101288655) (lf 3244331)) (node (node (lf 954848892909928580) (lf 137998105640972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276699) (lf 972874287541518372) (lf 105015911276699) (lf 105015911276699)) (lf 16711999717) (lf 3375481)) (node (node (lf 35736342749213) (lf 1130496975696117792) (lf 35736342749213) (lf 35736342749213)) (lf 14161584323) (lf 811059) (lf 9150593952646429409308)) (node (node (lf 10994736881380318601250) (lf 101165137199126) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 745555) (lf 2056413) (lf 136352327729216))) (node (node (node (lf 94568470126724) (lf 123158187999296) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388643) (lf 828750302298767380) (lf 12282388643) (lf 12282388643)) (lf 15101272273) (lf 3522881)) (node (node (lf 10404368998033204142098) (lf 134703463071814) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738356244535) (lf 909828290939273254) (lf 35738356244535) (lf 35738356244535)) (lf 9224444023324234498218) (lf 3359103)) (node (node (lf 1335331) (lf 1130514568285077542) (lf 1335331) (lf 1335331)) (lf 125358554259588) (lf 1859763) (lf 100067101294636)) (node (node (lf 26941055131685) (lf 101166076723236) (lf 26941055131685) (lf 26941055131685)) (lf 121510599237829) (lf 140204310388927) (lf 139652204838996)))) (node (node (node (node (lf 548899) (lf 7822257256844736544822) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 130854232850542) (lf 130303739076749) (lf 130303739076749)) (lf 50033349713947) (lf 3162383)) (node (node (lf 11879456905) (lf 136353669906516) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 828753600967917590) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3440987)) (node (node (lf 88521223397525) (lf 1130493676355878932) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287656622) (lf 118760007991358) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16040943823) (lf 136349911810076)) (node (node (lf 125355869642914) (lf 1130514569895690302) (lf 125355869642914) (lf 125355869642914)) (lf 119860593516738) (lf 16712130791) (lf 8634058105779951190060))) (node (node (node (lf 9463472261) (lf 8486529194683838267446) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 828744804203675660) (lf 7449468967) (lf 7449468967)) (lf 6241869853) (lf 3277089)) (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 828753601639006240) (lf 136352328261814) (lf 136352328261814)) (lf 13208400238163494748198) (lf 3457383)) (node (node (lf 8117414157133615939732) (lf 1130494776270176282) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557105825) (lf 1941713) (lf 9371810766343270563868)) (node (node (lf 1035927981531652258) (lf 693635715602530324) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 16040714443) (lf 1007723) (lf 116560715481146))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 972874285930905612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15034171598) (lf 3244337)) (node (node (lf 12215050386) (lf 137999045165082) (lf 12215050386) (lf 12215050386)) (node (lf 9224227824150620029082) (lf 909828290805055524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925227) (lf 3473785)) (node (node (lf 53330676293661) (lf 1130534359092019232) (lf 53330676293661) (lf 53330676293661)) (lf 15235342531) (lf 2056437) (lf 100067101294636)) (node (node (lf 129204227498147) (lf 118757323243542) (lf 129204227498147) (lf 129204227498147)) (lf 14698569923) (lf 2007229) (lf 1835104))) (node (node (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (node (lf 837769598262853778) (lf 6272631656766815633428) (lf 837769598262853778) (lf 837769598262853778)) (lf 123709622460577) (lf 3490121)) (node (node (lf 120409073885339) (lf 138002669043792) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 972886382303821862) (lf 69823216705591) (lf 69823216705591)) (lf 1941613) (lf 3473791)) (node (node (lf 11208532131) (lf 138001058709546) (lf 11208532131) (lf 11208532131)) (lf 13826056386) (lf 958565) (lf 8633913990591875072044)) (node (node (lf 26941055082509) (lf 101166210940966) (lf 26941055082509) (lf 26941055082509)) (lf 9003002018649834406036) (lf 3187075) (lf 128657491050586)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 118760812904522) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832853203) (lf 3293455)) (node (node (lf 14027202705) (lf 128657491050586) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 891813891356016662) (lf 135801968320663) (lf 135801968320663)) (lf 13134604257418382180388) (lf 3375457)) (node (node (lf 86322065875085) (lf 1130488178931875862) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 118760544862278) (lf 175926223028272) (lf 175926223028272)) (lf 16040911023) (lf 100066027552796)) (node (node (lf 125355869642884) (lf 1130534361642156102) (lf 125355869642884) (lf 125355869642884)) (lf 1695823) (lf 16577781943) (lf 9371981911925203976236))) (node (node (node (lf 10000375941) (lf 9371981917422762115126) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 972862191302819852) (lf 12819243183) (lf 12819243183)) (lf 12839366271999406669852) (lf 3211559)) (node (node (lf 5704491029) (lf 8634103167064992415834) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 118759605141536) (lf 34638576050203) (lf 34638576050203)) (lf 15504007335) (lf 3211631)) (node (node (lf 2214846491) (lf 1130507970409906202) (lf 2214846491) (lf 2214846491)) (lf 869299194305052832) (lf 130857723101360) (lf 125354795368476)) (node (node (lf 19864616998) (lf 792714907404861460) (lf 19864616998) (lf 19864616998)) (lf 1712209) (lf 2056427) (lf 128655343566906))) (node (node (node (lf 86321394720901) (lf 8634103149472806371386) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766673) (lf 6124994653782087483412) (lf 106114751766673) (lf 106114751766673)) (lf 17047437518) (lf 3359035)) (node (node (lf 153933775552532) (lf 137999850471462) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953559227) (lf 972885282657959972) (lf 12953559227) (lf 12953559227)) (lf 61030076801099) (lf 3219847)) (node (node (lf 123705863938193) (lf 1130514568150859812) (lf 123705863938193) (lf 123705863938193)) (lf 1613893) (lf 2056439) (lf 116559775957036)) (node (node (lf 129205167055019) (lf 855768600723046426) (lf 129205167055019) (lf 129205167055019)) (lf 12544308438262509879364) (lf 1126034063100707004) (lf 2031736))) (node (node (node (lf 1187857) (lf 8486511185782886891584) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 828753600833699860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7181475939) (lf 3178833)) (node (node (lf 119859250954395) (lf 1130484879725854732) (lf 119859250954395) (lf 119859250954395)) (node (lf 106115691405487) (lf 118759605223466) (lf 106115691405487) (lf 106115691405487)) (lf 1941739) (lf 94568469331996)) (node (node (lf 11476983971) (lf 1130514568553513002) (lf 11476983971) (lf 11476983971)) (lf 126457663250626) (lf 2007253) (lf 8633941012189639344172)) (node (node (lf 11068532859376786243596) (lf 118758396985382) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 188024407867462) (lf 3252619) (lf 128657893703776)))) (node (node (node (node (lf 106663500726404) (lf 9150449851752004452406) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 6124985642184786214924) (lf 3288719403) (lf 3288719403)) (lf 121510733373595) (lf 3162395)) (node (node (lf 1812127763) (lf 128657893703776) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 828750302701420570) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906676901) (lf 3375461)) (node (node (lf 88521223348365) (lf 1130496975025029142) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421881) (lf 1071975471858434118) (lf 106115691421881) (lf 106115691421881)) (lf 140203773485263) (lf 7084387479601361141788)) (node (node (lf 10847144912193109418018) (lf 666609719791747084) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5302214727) (lf 206716307161204) (lf 119858981978166))) (node (node (node (lf 13221666949) (lf 105565599039546) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 972865489837752332) (lf 16040452267) (lf 16040452267)) (lf 15101305045) (lf 3457321)) (node (node (lf 85771907383428) (lf 9371999958209550696550) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559979) (lf 972868789983297572) (lf 105016045559979) (lf 105016045559979)) (lf 15503777959) (lf 3359091)) (node (node (lf 4228112411) (lf 1130534358689366042) (lf 4228112411) (lf 4228112411)) (lf 5033746499) (lf 974931) (lf 139648446742556)) (node (node (lf 58827831877675) (lf 909808497716707348) (lf 58827831877675) (lf 58827831877675)) (lf 123159329751184) (lf 1007709) (lf 119859653066816))) (node (node (node (lf 774704907479523460) (lf 9150639005135377612858) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 864788446912544912) (lf 7010456383720266088468) (lf 864788446912544912) (lf 864788446912544912)) (lf 1585320401323032608) (lf 3350935)) (node (node (lf 1269787) (lf 16845832328) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 828759099599880230) (lf 12953559197) (lf 12953559197)) (lf 131407411962027) (lf 3441021)) (node (node (lf 123156108116112) (lf 134702523793446) (lf 123156108116112) (lf 123156108116112)) (lf 125358554259650) (lf 2056419) (lf 126455380754476)) (node (node (lf 1053944579064430763) (lf 101165808287776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311307530389) (lf 14093884496544902529086) (lf 125358553464916))) (node (node (node (lf 3288604689) (lf 9150639008433912496192) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 855785094202769428) (lf 105015777091751) (lf 105015777091751)) (lf 15369789635) (lf 3473749)) (node (node (lf 18143888236565) (lf 1130494775330652172) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 118759605272624) (lf 140200686117039) (lf 140200686117039)) (lf 1941677) (lf 102265050841116)) (node (node (lf 15235113123) (lf 1130507971886301232) (lf 15235113123) (lf 15235113123)) (lf 22012362820) (lf 991351) (lf 119858310889516)) (node (node (lf 130304007577771) (lf 101166882029616) (lf 130304007577771) (lf 130304007577771)) (lf 136354476007636) (lf 3514795) (lf 136354743648356))))) (node (node (node (node (node (lf 286725) (lf 139653681234026) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 108864000294982) (lf 97318390243469) (lf 97318390243469)) (lf 136354476007636) (lf 3260685)) (node (node (lf 11879456909) (lf 125358553464916) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 828747003898052630) (lf 135802102669463) (lf 135802102669463)) (lf 15772442819) (lf 3490135)) (node (node (lf 51129505521685) (lf 1130488178797658132) (lf 51129505521685) (lf 51129505521685)) (node (lf 864796144299327662) (lf 882809992917844030) (lf 864796144299327662) (lf 864796144299327662)) (lf 13503516619794991923246) (lf 125354795368476)) (node (node (lf 125905692565667) (lf 134704134553680) (lf 125905692565667) (lf 125905692565667)) (lf 129206509461699) (lf 974951) (lf 136350985551916))) (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 7305577262904345001996) (lf 4228243499) (lf 4228243499)) (lf 1810525) (lf 3178785)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 855785094605422618) (lf 136352328261814) (lf 136352328261814)) (lf 61029808136231) (lf 3539301)) (node (node (lf 121506572181645) (lf 1130534358420930582) (lf 121506572181645) (lf 121506572181645)) (lf 106115691323553) (lf 16040960209) (lf 8486367050803601473564)) (node (node (lf 126455515504802) (lf 792710509358350348) (lf 126455515504802) (lf 126455515504802)) (lf 1712335) (lf 1121531563521802424) (lf 139650191573046))) (node (node (node (lf 9664798852) (lf 126456320278586) (lf 9664798852) (lf 9664798852)) (node (lf 1450033) (lf 828755799320117260) (lf 1450033) (lf 1450033)) (lf 17114603739) (lf 3309867)) (node (node (lf 116558702747780) (lf 81372988268564) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015911211163) (lf 855785095276511268) (lf 105015911211163) (lf 105015911211163)) (lf 2040039) (lf 3408249)) (node (node (lf 4362346527) (lf 1130507970812559392) (lf 4362346527) (lf 4362346527)) (lf 15235326147) (lf 679987) (lf 8634112140179386712092)) (node (node (lf 96218878664867) (lf 855766401699790870) (lf 96218878664867) (lf 96218878664867)) (lf 14698586323) (lf 2056381) (lf 139650862661696))) (node (node (node (lf 647185) (lf 125357211287616) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 7010483405318030360596) (lf 12282388627) (lf 12282388627)) (lf 15101272225) (lf 3547567)) (node (node (lf 10404369013426501148690) (lf 138001997955142) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 69823350956091) (lf 936849888703545382) (lf 69823350956091) (lf 69823350956091)) (lf 9224444023324234301610) (lf 3383707)) (node (node (lf 2617548835) (lf 1130517866820010022) (lf 2617548835) (lf 2617548835)) (lf 581699) (lf 1728691) (lf 7084387488397454164012)) (node (node (lf 26941055131661) (lf 891802895300214820) (lf 26941055131661) (lf 26941055131661)) (lf 119311307415701) (lf 17114783935) (lf 123159932829786)))) (node (node (node (node (lf 1161964990027153412) (lf 8486340043499488362550) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 6936768500368374268044) (lf 118760007598142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12765696388745191374922) (lf 3211535)) (node (node (lf 14026940553) (lf 139652204838996) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 972868789043773462) (lf 105015642742935) (lf 105015642742935)) (lf 13134604257418382426180) (lf 3490139)) (node (node (lf 88521223397517) (lf 1130494775867523092) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196298414) (lf 118760410644548) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16040943791) (lf 139648446742556)) (node (node (lf 1026915284114751620) (lf 1130534361105285182) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 128656686538946) (lf 16712130743) (lf 9371954890327439704108))) (node (node (node (lf 10000343173) (lf 8634103147273783115830) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 828747003226963980) (lf 7449600047) (lf 7449600047)) (lf 6510321749) (lf 3293473)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 855785095008075808) (lf 16644571321) (lf 16644571321)) (lf 13208400242012120989734) (lf 3359083)) (node (node (lf 8117414157133615939724) (lf 1130496975293464602) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288670369) (lf 1941681) (lf 116558702215196)) (node (node (lf 3288653861) (lf 720657313366802452) (lf 3288653861) (lf 3288653861)) (lf 1695943) (lf 1007707) (lf 119859250413626))) (node (node (node (lf 9887652997286160605188) (lf 8634031091878768312378) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106114751783085) (lf 855785093665898508) (lf 106114751783085) (lf 106114751783085)) (lf 17047486682) (lf 3309873)) (node (node (lf 1237138) (lf 137999447818272) (lf 1237138) (lf 1237138)) (node (lf 9224227824150619963546) (lf 936849888569327652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 61030211084363) (lf 3506553)) (node (node (lf 6510092321) (lf 1130496975964553252) (lf 6510092321) (lf 6510092321)) (lf 14161633475) (lf 2007267) (lf 102266124582956)) (node (node (lf 129205167038635) (lf 720660611901685786) (lf 129205167038635) (lf 129205167038635)) (lf 14698569875) (lf 1941725) (lf 1867876))) (node (node (node (lf 1695889) (lf 139650862661696) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 6493992585651732906004) (lf 1499191) (lf 1499191)) (lf 1013430876934635680) (lf 3162443)) (node (node (lf 120409073868947) (lf 16443441288) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 828759099868315690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7315742821) (lf 3506559)) (node (node (lf 11476967587) (lf 1130507971483648042) (lf 11476967587) (lf 11476967587)) (lf 126457663250626) (lf 958549) (lf 9150422824656682041388)) (node (node (lf 59926403915789) (lf 882796795557085222) (lf 59926403915789) (lf 59926403915789)) (lf 9002984002601856041108) (lf 3195139) (lf 139652607492186)))) (node (node (node (node (lf 1335443) (lf 7822284278442500816950) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 118761215557712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832853195) (lf 3178773)) (node (node (lf 7674638256168252833928) (lf 136354072559706) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 936849887629803542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369789637) (lf 3440993)) (node (node (lf 103914386186389) (lf 1130491477466808342) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 118760813297738) (lf 175926223028256) (lf 175926223028256)) (lf 17114718415) (lf 8264961085922410414108)) (node (node (lf 1368103) (lf 1130517869235929162) (lf 1368103) (lf 1368103)) (lf 5436465227) (lf 1144050661371723958) (lf 9372062976718496792620))) (node (node (node (lf 11074117765) (lf 9150639002936354357302) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 828750301761896460) (lf 16040468655) (lf 16040468655)) (lf 15101305051) (lf 3227943)) (node (node (lf 10182981046450943836164) (lf 8634112174264247173210) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 1071957877122252832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16577847527) (lf 3285391)) (node (node (lf 2214846487) (lf 1130512368456482842) (lf 2214846487) (lf 2214846487)) (lf 869299194036617376) (lf 958515) (lf 126454307012636)) (node (node (lf 19864616996) (lf 101165002981396) (lf 19864616996) (lf 19864616996)) (lf 1513262256791076880) (lf 2056411) (lf 136351925076026))) (node (node (node (lf 95117487743109) (lf 8634112156672061128762) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460909) (lf 972859992816402452) (lf 12953460909) (lf 12953460909)) (lf 1843297) (lf 3391803)) (node (node (lf 18790662164) (lf 138000118906922) (lf 18790662164) (lf 18790662164)) (node (lf 12685107373) (lf 972886382169604132) (lf 12685107373) (lf 12685107373)) (lf 61030076604459) (lf 3375485)) (node (node (lf 123708011454621) (lf 1130534359360454692) (lf 123708011454621) (lf 123708011454621)) (lf 6778691653) (lf 2023651) (lf 119858310889516)) (node (node (lf 129205167022243) (lf 891797397742075930) (lf 129205167022243) (lf 129205167022243)) (lf 12544308438262509879316) (lf 2089087) (lf 2080894))) (node (node (node (lf 2214731789) (lf 9150593972437638709312) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 6494019607249497178132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7181492323) (lf 3342673)) (node (node (lf 981886983818403986) (lf 1130488178260787212) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 140200686117051) (lf 855785096081817648) (lf 140200686117051) (lf 140200686117051)) (lf 15906726117) (lf 8486276978811053899804)) (node (node (lf 12013854883) (lf 1130517867088445482) (lf 12013854883) (lf 12013854883)) (lf 5436399685) (lf 2023543) (lf 9150449846254446313516)) (node (node (lf 97318390292645) (lf 792727002032767018) (lf 97318390292645) (lf 97318390292645)) (lf 188024407867414) (lf 3260675) (lf 136354475212896)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 6493920523659648335884) (lf 3288719399) (lf 3288719399)) (lf 14698569931) (lf 3195163)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 7010483408616565243930) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369543845) (lf 3391845)) (node (node (lf 103914654638229) (lf 138001058545686) (lf 103914654638229) (lf 103914654638229)) (lf 106115691421873) (lf 140203773485231) (lf 102265050841116)) (node (node (lf 100617059360931) (lf 693631317556019212) (lf 100617059360931) (lf 100617059360931)) (lf 7449731147) (lf 206716307161204) (lf 123157516910646))) (node (node (node (lf 13221798021) (lf 7822284280641524072506) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 828752500785184780) (lf 12819226791) (lf 12819226791)) (lf 15101304989) (lf 3522857)) (node (node (lf 954848892909928580) (lf 9372063008604333998182) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105016045559963) (lf 828755800930730020) (lf 105016045559963) (lf 105016045559963)) (lf 131407143297191) (lf 3391859)) (node (node (lf 4228112407) (lf 738678307671015456) (lf 4228112407) (lf 4228112407)) (lf 5570617411) (lf 1007715) (lf 8043735265026314502172)) (node (node (lf 10994520702001000833058) (lf 936830095480979476) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1728595) (lf 893021) (lf 125357211287616))) (node (node (node (lf 85771571798148) (lf 9371999934020294885434) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466419) (lf 7305604288900155785236) (lf 1466419) (lf 1466419)) (lf 15101305049) (lf 3375425)) (node (node (lf 50031738724379) (lf 138001461084222) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 855785095410728998) (lf 12684992669) (lf 12684992669)) (lf 131407411765419) (lf 3473789)) (node (node (lf 123158188531868) (lf 138001058676774) (lf 123158188531868) (lf 123158188531868)) (lf 116561454579844) (lf 2056403) (lf 128654404042796)) (node (node (lf 1053944578930204834) (lf 118757994332192) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 121510330785989) (lf 1720444884832141374) (lf 126458065109076))) (node (node (node (lf 5436088337) (lf 9371999937318829768768) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 882806691967041556) (lf 105015777091735) (lf 105015777091735)) (lf 15369789603) (lf 3490133)) (node (node (lf 18143888236557) (lf 1130496974353940492) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 972885283463266352) (lf 105015911309487) (lf 105015911309487)) (lf 15906676909) (lf 105563585773596)) (node (node (lf 8338730055520019054755) (lf 1130514568956166192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1663051) (lf 8121147447) (lf 123156845821996)) (node (node (lf 103915460059301) (lf 891809492369981488) (lf 103915460059301) (lf 103915460059301)) (lf 15034163412) (lf 3547567) (lf 139653278580836))))) (node (node (node (node (node (lf 286739) (lf 139654620758136) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 114361558433872) (lf 130304007577741) (lf 130304007577741)) (lf 1794139) (lf 3293453)) (node (node (lf 14026940557) (lf 126458065109076) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 828752501456273430) (lf 105015642841255) (lf 105015642841255)) (lf 15772442787) (lf 3359067)) (node (node (lf 51129505521677) (lf 1130491477332590612) (lf 51129505521677) (lf 51129505521677)) (node (lf 1144019871287689398) (lf 891817192172601406) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 16040943847) (lf 126454307012636)) (node (node (lf 125905692565637) (lf 138004682702958) (lf 125905692565637) (lf 125905692565637)) (lf 129207314800843) (lf 974903) (lf 139649520484396))) (node (node (node (lf 4630683653) (lf 9371900852629469298742) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 7674512144379207122956) (lf 7449468971) (lf 7449468971)) (lf 6510321755) (lf 3211553)) (node (node (lf 12013723795) (lf 128658296356966) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 118759605092378) (lf 136352328261814) (lf 136352328261814)) (lf 13208400242012121219142) (lf 3359079)) (node (node (lf 6936696433977169445004) (lf 1130491477735243802) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557171377) (lf 1958097) (lf 8633941003393546321948)) (node (node (lf 126456052375714) (lf 101164466110476) (lf 126456052375714) (lf 126456052375714)) (lf 13893198023) (lf 2056315) (lf 105565599039546))) (node (node (node (lf 1122436) (lf 128655343566906) (lf 1122436) (lf 1122436)) (node (lf 4362477613) (lf 972870987395973132) (lf 4362477613) (lf 4362477613)) (lf 17114603727) (lf 3391789)) (node (node (lf 1237015) (lf 137998642511892) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 882806693040783396) (lf 102816351084699) (lf 102816351084699)) (lf 2040037) (lf 3424633)) (node (node (lf 4362346525) (lf 1130514567882424352) (lf 4362346525) (lf 4362346525)) (lf 13624729795) (lf 111830139851395718072385586) (lf 9150620974244193681436)) (node (node (lf 129204361732267) (lf 891795198718820374) (lf 129204361732267) (lf 129204361732267)) (lf 14295916739) (lf 2007277) (lf 1736788))) (node (node (node (lf 385055) (lf 126456722931776) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 7305631310497920057364) (lf 12550824099) (lf 12550824099)) (lf 15101206689) (lf 3424585)) (node (node (lf 102814874558611) (lf 138002266390602) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956087) (lf 118759605190694) (lf 69823350956087) (lf 69823350956087)) (lf 9224435015574619766954) (lf 3408255)) (node (node (lf 2885984291) (lf 1130534359494672422) (lf 2885984291) (lf 2885984291)) (lf 6912860231) (lf 9224480056518695862450) (lf 102266124582956)) (node (node (lf 24741897609229) (lf 118758262767652) (lf 24741897609229) (lf 24741897609229)) (lf 121510330671253) (lf 17114718399) (lf 125358956118106)))) (node (node (node (node (lf 1204357) (lf 8633913996089433210934) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 118760410251332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12765696388745191374874) (lf 3244303)) (node (node (lf 11879587985) (lf 123159932829786) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322663) (lf 855785094336987158) (lf 135802505322663) (lf 135802505322663)) (lf 13134604257418382426148) (lf 3178845)) (node (node (lf 103914654638235) (lf 1130507970007253012) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 909835988728627270) (lf 1581121) (lf 1581121)) (lf 17114718439) (lf 6863008536317934354460)) (node (node (lf 125355399856260) (lf 1130514570432561222) (lf 125355399856260) (lf 125355399856260)) (lf 128657491869899) (lf 17114783975) (lf 8634103141776224976940))) (node (node (node (lf 11074084997) (lf 9371972910223507357750) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 7010456379322219577356) (lf 11879702699) (lf 11879702699)) (lf 6510321693) (lf 3326241)) (node (node (lf 7748434236364146507923) (lf 139653681234026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 891813892027105312) (lf 1531963) (lf 1531963)) (lf 16040911075) (lf 3391851)) (node (node (lf 8117414155484147122316) (lf 1130500273828397082) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 869299194305118384) (lf 15906513073) (lf 119857237147676)) (node (node (lf 162730942447652) (lf 738671711876317204) (lf 162730942447652) (lf 162730942447652)) (lf 16040714439) (lf 1007675) (lf 125356808634426))) (node (node (node (lf 1206980094371930116) (lf 9371900854828492554298) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11879702701) (lf 118759604977676) (lf 11879702701) (lf 11879702701)) (lf 139653010899150) (lf 3359031)) (node (node (lf 1491095) (lf 134701181370404) (lf 1491095) (lf 1491095)) (node (lf 9224218816401005428890) (lf 118759605174308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 61030211084331) (lf 3539321)) (node (node (lf 87046201075363972919820304) (lf 138001058660388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 15235375299) (lf 2007251) (lf 105564659515436)) (node (node (lf 102816082649251) (lf 747682209665957914) (lf 102816082649251) (lf 102816082649251)) (lf 981901281160872082) (lf 1941693) (lf 1884262))) (node (node (node (lf 1695919) (lf 9371900858127027437632) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 828752501322055700) (lf 34638307581975) (lf 34638307581975)) (lf 1859683) (lf 3195211)) (node (node (lf 102265051635858) (lf 16846094472) (lf 102265051635858) (lf 102265051635858)) (node (lf 96114251527134608588390430) (lf 972874287944171562) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 7315742765) (lf 3539327)) (node (node (lf 12013838499) (lf 1130511270018580522) (lf 12013838499) (lf 12013838499)) (lf 15436669122) (lf 2040053) (lf 105564659515436)) (node (node (lf 11068532859376786292772) (lf 891803994811842598) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 9003002017000365523092) (lf 3219847) (lf 125359358771296)))) (node (node (node (node (lf 1597587) (lf 8486367065097252634678) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 130856380334190) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832853147) (lf 3424537)) (node (node (lf 1204243) (lf 139652607492186) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 118759605059606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789605) (lf 3490145)) (node (node (lf 103914386186381) (lf 1130493676490096662) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 130856380727406) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 17114718383) (lf 9150404801462079504412)) (node (node (lf 6912598055) (lf 1130534361910591562) (lf 6912598055) (lf 6912598055)) (lf 5436465223) (lf 2039929) (lf 1490998))) (node (node (node (lf 13221601413) (lf 9371999931821271629878) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 7010483400919983849484) (lf 11745452199) (lf 11745452199)) (lf 14832853205) (lf 3408169)) (node (node (lf 117108525670547) (lf 9150639022727563657306) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909018) (lf 972886381901168672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16040911047) (lf 3309935)) (node (node (lf 4228128799) (lf 1130514567479771162) (lf 4228128799) (lf 4228128799)) (lf 869298094524989600) (lf 1007735) (lf 128653330300956)) (node (node (lf 1400875) (lf 855765302188163092) (lf 1400875) (lf 1400875)) (lf 15101206735) (lf 2056379) (lf 1572928))) (node (node (node (lf 95118293082253) (lf 9150620990736868098106) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 6493947549655459119124) (lf 11879686289) (lf 11879686289)) (lf 193520556802128) (lf 3277119)) (node (node (lf 18790744086) (lf 138000521560112) (lf 18790744086) (lf 18790744086)) (node (lf 12685107357) (lf 972891879727824932) (lf 12685107357) (lf 12685107357)) (lf 109412288176133265261609002) (lf 3391869)) (node (node (lf 123708011454609) (lf 1130496976098770982) (lf 123708011454609) (lf 123708011454609)) (lf 125908377182403) (lf 2023635) (lf 123156845821996)) (node (node (lf 837765199746654370) (lf 936833394015862810) (lf 837765199746654370) (lf 837765199746654370)) (lf 12544308438262509764628) (lf 69826975227967) (lf 119860995244116))) (node (node (node (lf 3288473613) (lf 8634112159970596012096) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 972870987932844052) (lf 105015777091763) (lf 105015777091763)) (lf 15504023779) (lf 3391829)) (node (node (lf 119859250946194) (lf 1130491476795719692) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691372719) (lf 891813893100847152) (lf 106115691372719) (lf 106115691372719)) (lf 15906726061) (lf 8633850931400998748188)) (node (node (lf 15235080355) (lf 1130534359763107882) (lf 15235080355) (lf 15235080355)) (lf 180325276237892) (lf 8523817079) (lf 9371810775139363586092)) (node (node (lf 103915728511147) (lf 101166479376426) (lf 103915728511147) (lf 103915728511147)) (lf 188024407769110) (lf 3318163) (lf 126459138850916)))) (node (node (node (node (lf 1409392645) (lf 119858981978166) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 828743704692031500) (lf 4228259887) (lf 4228259887)) (lf 14698569883) (lf 3277083)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 7305631313796454940698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 130307497435301) (lf 3424613)) (node (node (lf 103914654638221) (lf 1130512368188047382) (lf 103914654638221) (lf 103914654638221)) (lf 106115691421857) (lf 140203773452463) (lf 9371783744745506291740)) (node (node (lf 127005875298467) (lf 720652915320291340) (lf 127005875298467) (lf 127005875298467)) (lf 7449731143) (lf 16712130777) (lf 125356540198966))) (node (node (node (lf 7231862348606289805445) (lf 8486367067296275890234) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 972867688861040652) (lf 16040452263) (lf 16040452263)) (lf 14832803997) (lf 3162411)) (node (node (lf 116558702747794) (lf 9372063010803357253738) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399583387) (lf 972870989006585892) (lf 103916399583387) (lf 103916399583387)) (lf 9076870067985174806694) (lf 3506547)) (node (node (lf 1318945) (lf 1130493677161185312) (lf 1318945) (lf 1318945)) (lf 13356277955) (lf 1007699) (lf 8486457122796149047324)) (node (node (lf 10994736874783114616866) (lf 118757189025812) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 696403) (lf 1711434936395595868) (lf 126456722931776))) (node (node (node (lf 94567664820356) (lf 9372062984415078187066) (lf 94567664820356) (lf 94567664820356)) (node (lf 3959873587) (lf 7674539170375017906196) (lf 3959873587) (lf 3959873587)) (lf 15101305041) (lf 3408193)) (node (node (lf 50031738740763) (lf 134703328854084) (lf 50031738740763) (lf 50031738740763)) (node (lf 864795044787617948) (lf 882806693175001126) (lf 864795044787617948) (lf 864795044787617948)) (lf 129207851638955) (lf 3506557)) (node (node (lf 1008911880453062800) (lf 1130507971215212582) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 125357547602052) (lf 2056371) (lf 136350985551916)) (node (node (lf 1053944579064422562) (lf 765702105733611556) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 121510330785941) (lf 1720444884832075838) (lf 128657088397396))) (node (node (node (lf 5436219409) (lf 9372062987713613070400) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 891813891221798932) (lf 135802505339063) (lf 135802505339063)) (lf 15772475619) (lf 3359063)) (node (node (lf 51129505521691) (lf 138001058463756) (lf 51129505521691) (lf 51129505521691)) (node (lf 140200551866551) (lf 972886382974910512) (lf 140200551866551) (lf 140200551866551)) (lf 1957999) (lf 1277980)) (node (node (lf 1351717) (lf 1130534360165761072) (lf 1351717) (lf 1351717)) (lf 58829979607107) (lf 8523800679) (lf 125355869110316)) (node (node (lf 95119232770189) (lf 118759068074032) (lf 95119232770189) (lf 95119232770189)) (lf 136354476007636) (lf 3383707) (lf 136354877866086))))) (node (node (node (node (node (lf 548883) (lf 102266795671606) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 14497022088) (lf 103915460010125) (lf 103915460010125)) (lf 51133398212635) (lf 3326221)) (node (node (lf 10805715081) (lf 128657088397396) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841239) (lf 972867689532129302) (lf 105015642841239) (lf 105015642841239)) (lf 8634112179769926238370) (lf 3391835)) (node (node (lf 10478164982626875817996) (lf 1103472078591655956) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1144019871287689390) (lf 936853188446388286) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 17114718443) (lf 128653330300956)) (node (node (lf 94569074278532) (lf 1130512370872401982) (lf 94569074278532) (lf 94569074278532)) (lf 129207314768067) (lf 17114800375) (lf 8634031084182186917932))) (node (node (node (lf 4630814725) (lf 8486484158687564480566) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 972858892767887372) (lf 4228243495) (lf 4228243495)) (lf 6241869909) (lf 3244321)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 972867690203217952) (lf 16644513974) (lf 16644513974)) (lf 13208400242012121219110) (lf 3424615)) (node (node (lf 8117288054694580748428) (lf 1130493676758532122) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557171361) (lf 1958065) (lf 9150449837458353291292)) (node (node (lf 126456052433063) (lf 675621317093015572) (lf 126456052433063) (lf 126456052433063)) (lf 1695947) (lf 1040507) (lf 1523770))) (node (node (node (lf 1179785) (lf 136351925076026) (lf 1179785) (lf 1179785)) (node (lf 4362477585) (lf 828759097855049740) (lf 4362477585) (lf 4362477585)) (lf 17114554575) (lf 3211569)) (node (node (lf 450583) (lf 137998776729622) (lf 450583) (lf 450583)) (node (lf 9224227824150620029098) (lf 891813892295540772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16644882660) (lf 3449251)) (node (node (lf 6509830173) (lf 1130517866417356832) (lf 6509830173) (lf 6509830173)) (lf 14161600707) (lf 2023669) (lf 9371981903129110954012)) (node (node (lf 102815948431523) (lf 936831194992607254) (lf 102815948431523) (lf 102815948431523)) (lf 14295916691) (lf 2007261) (lf 1785946))) (node (node (node (lf 1216014783430770704) (lf 128655746220096) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12550824083) (lf 972865490374623252) (lf 12550824083) (lf 12550824083)) (lf 123709890896033) (lf 3457353)) (node (node (lf 120407060603027) (lf 134704134160464) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956063) (lf 1071957877524906022) (lf 69823350956063) (lf 69823350956063)) (lf 9224444022773874507946) (lf 3441023)) (node (node (lf 2886000675) (lf 1130500274902138922) (lf 2886000675) (lf 2886000675)) (lf 843847) (lf 991349) (lf 8486340038001930223660)) (node (node (lf 59926403964941) (lf 1071946880395362340) (lf 59926403964941) (lf 59926403964941)) (lf 9003002018649834406084) (lf 1148555360443678910) (lf 126458467762266)))) (node (node (node (node (lf 1335429) (lf 9150422830154240180278) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 118760544469062) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12765696388745191309338) (lf 3260687)) (node (node (lf 14027071633) (lf 126458467762266) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 882806692101259286) (lf 135802505322647) (lf 135802505322647)) (lf 13134604253569890156580) (lf 3318163)) (node (node (lf 121506840682651) (lf 118757188919316) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 936857586492899398) (lf 35738356162593) (lf 35738356162593)) (lf 16040911055) (lf 7084369465202851627036)) (node (node (lf 1026915284114751620) (lf 1130517868967493702) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1053962173398212802) (lf 17114783927) (lf 9150620983040286703660))) (node (node (node (lf 13221568645) (lf 8634112154473037873206) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 7305604284502109274124) (lf 11879702695) (lf 11879702695)) (lf 6241820701) (lf 3227941)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 936849888300892192) (lf 34638576115739) (lf 34638576115739)) (lf 15504007367) (lf 3457387)) (node (node (lf 8117414157133615890572) (lf 138001058578458) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 869299194305118368) (lf 1712305) (lf 123155772080156)) (node (node (lf 19864535076) (lf 765693309640589332) (lf 19864535076) (lf 19864535076)) (lf 1958095) (lf 2089211) (lf 126456320278586))) (node (node (node (lf 1206988890464952324) (lf 8634058113476532584506) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12953460911) (lf 972886380558991372) (lf 12953460911) (lf 12953460911)) (lf 17047486670) (lf 3522871)) (node (node (lf 2214780949) (lf 137999716253732) (lf 2214780949) (lf 2214780949)) (node (lf 9224227823600260169882) (lf 1071957877390688292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 59930564976683) (lf 3187075)) (node (node (lf 106113677893777) (lf 1130507971080994852) (lf 106113677893777) (lf 106113677893777)) (lf 8338874188302428700867) (lf 2007219) (lf 1409068)) (node (node (lf 129204361715875) (lf 101165405634586) (lf 129204361715875) (lf 129204361715875)) (lf 1744981) (lf 1810621) (lf 1917034))) (node (node (node (lf 13825851536) (lf 8412724209487914467392) (lf 13825851536) (lf 13825851536)) (node (lf 11437512784544503578662) (lf 972867689397911572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6913040483) (lf 3293515)) (node (node (lf 119857237680274) (lf 138004682309742) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115691405495) (lf 891813892698193962) (lf 106115691405495) (lf 106115691405495)) (lf 7315693613) (lf 94568469331996)) (node (node (lf 15235063971) (lf 1130512369530224682) (lf 15235063971) (lf 15235063971)) (lf 15436726471) (lf 2007269) (lf 8486367059599694495788)) (node (node (lf 11068532859376786292748) (lf 936839991085629478) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 9003002018649834291348) (lf 3227907) (lf 126458870415456)))) (node (node (node (node (lf 1597603) (lf 8633941017687197483062) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 6051198665889813790732) (lf 1433647) (lf 1433647)) (lf 121510733439179) (lf 3490073)) (node (node (lf 1812111379) (lf 125359358771296) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 972886381230080022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906676933) (lf 3514795)) (node (node (lf 121506572230797) (lf 1130494776001740822) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926222913568) (lf 8781560015069509140550) (lf 175926222913568) (lf 175926222913568)) (lf 140203773485287) (lf 9371765730346996776988)) (node (node (lf 6912663591) (lf 1130534362313244752) (lf 6912663591) (lf 6912663591)) (lf 7449747535) (lf 206716307161204) (lf 116560447045686))) (node (node (node (lf 11074183301) (lf 9372062982216054931510) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 7305631306099873546252) (lf 12819226795) (lf 12819226795)) (lf 14832853149) (lf 3424553)) (node (node (lf 117108525670533) (lf 9371999951612480929882) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957843482) (lf 828753601907441700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16040911015) (lf 3482023)) (node (node (lf 2080595991) (lf 138003206062106) (lf 2080595991) (lf 2080595991)) (lf 5033730115) (lf 974947) (lf 136349911810076)) (node (node (lf 32438747504683) (lf 891794099207192596) (lf 32438747504683) (lf 32438747504683)) (lf 15101206673) (lf 1007725) (lf 116561118134336))) (node (node (node (lf 95118293049477) (lf 9371981919621785370682) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460881) (lf 828747003763834900) (lf 12953460881) (lf 12953460881)) (lf 193520556802080) (lf 3309887)) (node (node (lf 18790744084) (lf 16443179144) (lf 18790744084) (lf 18790744084)) (node (lf 12953559213) (lf 828755801064947750) (lf 12953559213) (lf 12953559213)) (lf 109412288167125515646877738) (lf 3416479)) (node (node (lf 105563922071696) (lf 1130500274633703462) (lf 105563922071696) (lf 105563922071696)) (lf 125908377182341) (lf 2023603) (lf 125355869110316)) (node (node (lf 1053937981860438178) (lf 118757591679002) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311307530437) (lf 1720444884832141422) (lf 123159530176596))) (node (node (node (lf 5435957261) (lf 9371981922920320254016) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 972874286467776532) (lf 101717107957927) (lf 101717107957927)) (lf 15772459235) (lf 3424597)) (node (node (lf 1286173) (lf 1130493675819008012) (lf 1286173) (lf 1286173)) (node (lf 140200686117047) (lf 909828291610361904) (lf 140200686117047) (lf 140200686117047)) (lf 1941733) (lf 100066027552796)) (node (node (lf 12013887651) (lf 138001058758704) (lf 12013887651) (lf 12013887651)) (lf 22012280900) (lf 8121147495) (lf 116559775957036)) (node (node (lf 97318390292621) (lf 118758665420842) (lf 97318390292621) (lf 97318390292621)) (lf 136904298930389) (lf 3449251) (lf 128658162139236)))) (node (node (node (node (lf 2483134469) (lf 123157516910646) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 7010429357724455305228) (lf 7449485359) (lf 7449485359)) (lf 14698504347) (lf 3293467)) (node (node (lf 12013707411) (lf 128658162139236) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 972865490777276442) (lf 136902151184567) (lf 136902151184567)) (lf 9003074083391570215076) (lf 3457381)) (node (node (lf 121506840682637) (lf 1130514567211335702) (lf 121506840682637) (lf 121506840682637)) (lf 106115691389105) (lf 9372022478413690945710) (lf 105563585773596)) (node (node (lf 127005875364007) (lf 738667313829806092) (lf 127005875364007) (lf 127005875364007)) (lf 14027448523) (lf 16712130745) (lf 126456051843126))) (node (node (node (lf 9664798852) (lf 8633941019886220738618) (lf 9664798852) (lf 9664798852)) (node (lf 16040583343) (lf 828753600296828940) (lf 16040583343) (lf 16040583343)) (lf 1008927827197329564) (lf 3195179)) (node (node (lf 116558232961156) (lf 138000118751274) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276715) (lf 828759099465662500) (lf 105015911276715) (lf 105015911276715)) (lf 1892581) (lf 3252619)) (node (node (lf 2214846493) (lf 1130494776672829472) (lf 2214846493) (lf 2214846493)) (lf 13624713411) (lf 811091) (lf 8486511165991677591580)) (node (node (lf 10994736881380318609451) (lf 765694409152217110) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6107603027) (lf 2056429) (lf 128655746220096))) (node (node (node (lf 94568470151309) (lf 116561118134336) (lf 94568470151309) (lf 94568470151309)) (node (lf 12550856883) (lf 972862191839690772) (lf 12550856883) (lf 12550856883)) (lf 15101304993) (lf 3440961)) (node (node (lf 10404224882845128286226) (lf 138001863737412) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564735) (lf 891813892429758502) (lf 1564735) (lf 1564735)) (lf 9224444023324234498250) (lf 3539325)) (node (node (lf 123158188531856) (lf 1130512369261789222) (lf 123158188531856) (lf 123158188531856)) (lf 1026937276495052932) (lf 1859795) (lf 139649520484396)) (node (node (lf 1417261) (lf 792723703497883684) (lf 1417261) (lf 1417261)) (lf 117112149942421) (lf 17114783983) (lf 136353669906516))) (node (node (node (lf 9731940489) (lf 119860995244116) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 936849887495585812) (lf 101717107859607) (lf 101717107859607)) (lf 15504007363) (lf 3408215)) (node (node (lf 15944730714125) (lf 1130507969470382092) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 972891880533131312) (lf 140200551866543) (lf 140200551866543)) (lf 69826438324327) (lf 119857237147676)) (node (node (lf 6778363941) (lf 134703329247300) (lf 6778363941) (lf 6778363941)) (lf 1486237360290619458) (lf 1040503) (lf 126455380754476)) (node (node (lf 103915460059277) (lf 104465953783870) (lf 103915460059277) (lf 103915460059277)) (lf 16644776148) (lf 3178765) (lf 139653412798566))))))
set_option maxRecDepth 524288 in
private def p27208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1122f8c08b008d17b64be85ed07360e7447c45ed92fa17a44a38079043e310c46980670c1618342f685f10c7e18cc3258c1303c62f744604c1392fa087c033860d0be218cc30585ed0c7e059c2da85af037a134c47c84a3033209ac308830d06092f764af85bf00663052325c167043e16d42d781df037a134c47288f917ba128c3258c130331310e2da85b1046e076460881fd12bd251e2f4897d128e310c4654c4982ce128c0cc4c478d7e18ca621cbfd00da25da613c0751181257e0d588ce929707a40f1894a928f251c190808702ae00fc610800d1799251e10f85b50b5e24f401f806900fe022c1838c1111ea251c1868bf9184e078c4a0493d805a06ac49e48f98b6616c44728b6b11c517a64be821f051616d42d788f9188609ec5f7830506160c3403680c917d624a449f813112be16cc2d7809b121603e403386090bd211343118453029923e603888f898870a2c48b85b30b5e310c49f8bed17f9311601580449887033c468890b005600fc035897692bf16cc2d8839b073a25845b5895e984716fc2d985af184523e603a88d117ee23e203ec07d00cd310603c88ca987f04cc09b892491ef078447b4c3d80562d3261dc9610946263261cc6d10c012cc62a285bd16621ae22fec5fd0bb530de2b385fd173518c631886d10c7d30d60a9833498670eac4bb4c31826203ec033804d185f182436785fe985b00a402c4c25808230862e185c1005200ac0964bdd873e2f7260dc39b073a26325eec5b30b620e324bbc5b311fb16bc228428b983630445fc8c2112d2308411d85c30b6a16bc5ee897712fa306c610823b0b6a16bc183830b0516309447e4c2b805a010a613c07d072e1842612c91b184a04dc613464b8c960e5c4744c2780ea078c1868225184e01bc614c3910c21309e2df808f0a6130964978bcd180600340a78c1892ef25dc610c23b0b6a16bc600464b843e3084308c0670c2209242fac5f50c95308e59c8530984301f44744c1f89fe1d6260dc5af047616d41858279183600a446c4c1d847609e40d0461d8d66187260dc23b0b6a16bc1858279182e306601f88d8982f170c2da85af01022f7260ac5311817021402e497d92fa302c5fb88ee98270c3413583048217042c6014bfb8da2186a4bec97d182208c42da85af060e25f45fd8c118b8616fc2da85b10422085411b8c0c981725f42e185bf0b6a16c42d78069060e09446058211181f0854606c16b03b9302e03f88ee98130e9c2284c078da2182a602c5b50b5e08c4191830697bf170c2da85af17bd2fa60338be90c45300e2da85b301e12ffe18f830697fb16d42d78321060d2f6e03f803e930b026c064497d97fe261418f897d17b616d42d7818912a606ac4b28bfd180309e41854bff8b6a16bc1838bfd97b608ec118896512fa06ac0c4895297f70c7c4c24bf98b6a16c45f8499780f6265a5fbc029007d2fd637286ad8dae1ab25f9c27b01912fae2da85b317d52fc611b81d883130624007819097df16d42d7827b06420c125f6c06d08a12fae05180f497d31b3c3044be78b6a16bc1854be58b6a16bc5f1c06906152f860b481a097b723bc5ed804497bf01a40448bdd866a0c1a5edc5bf0ab21524016802f093d2f660448bd7805e010a5eac5750bb22c9e593859697a70cf41b64bd18022005c0c34bcf805e2cda2fec6e10bfa1b4e36985bc979b16d45e5c5b301e92f261d58450978f16d42d7823f060d193e28685e68bf717ec3274bc582e605d42b245f98bf21b2a5e1c42d028e115a5e0c5770b2d2e6e2ba8ba88ca32e6c32845f78d8a17dc32f8310977f090c1884bbd8b060d9c1f84bbb860e2ee6036844e976f162c2b6829f0b452ed65ae8018976705ac5d8c03303152ebe2c085da975b0c4c138865b0c9b1b8c3264bab89e217425d4c5a70bb52e9e2fb865e974b031c13846778d8e19da5d1c5af0b0e179a5d0c4451725185e2fc8616973f0d9c5014b9d863e0c8429885cb0b4211aa342c6e30d092e6e37186c09733023412c4b9782a611aa33ec6e30cf92e562da82c9059609940eb4b8f971e15925c9c257049e01ba5c8c5210ba12e3e0098015090d2e360bc823903ad2e2e2c28b89818e0fca5c3c2d90ba12e1611b81d4970708d40eb4b818b2e1154349c6c50d8e1a4a5bfc58105ca09ba5bec56b077a0f425bdc00d16f300541ad4b7780720d820b6c16d02d62d9a5bac2c916ce05ac5b9c23703ad2dc60b581fb03a92dbe17982c896db027c05c4b45868a2d125b5c3a5068a0e3a5b4c0b900260632166c5b505a60b325b3c5b505992d96035844896c716bc5b0c2d70ba12d7e03581588d3b16f434e86c70db12d760b6816f0ac92d6e1d2836896b316c45abc3a7071d2d562c3844a96a70ebc0374b51874611225a7c39307652d360438042969715b42c385a2969316bc2d885b510b52d1e0448042968b0e941c44b4388ce17425a0c45d0ba12cfe0ac845f0ba12cf619f8b3496770cf41b54b3988ca0e8c2264b378116010259ac39f07112cce1d0836896631b8c3694b2f84720762596c17103a92cae2b38599091a2ca6361869b8dae1a6a593c6c1164b1b8c370459b8ace15e42cd4b23815603ba590c5670af6166a58fc3c5078e006258ec5ad04ba0b8415941a982e208d40d44b1b884a16ac1e0840a835b065c0d645978ace165a1bac36706e9) (q (ReplayFast.packedGroup 6 0x16d4136891d124631f462b45d58562264426885d512ca258c628893e8bab059c136891d122624844918c7d094601ec63644d18b6a201a265c527038215742a88041053a16cc2d7896b12e2255448c826d179225d445f85b30ab215442d285af0b6216d44b784bd18f6202c4138831105e0abe1578409080e175426884cb1661010629381c1008225da2a4c85301b630943a141c183821522020cc870a4e3234035804098a301ec6288006991b15642a885b10b6a234446d88e511de0ac42698c33097a315c4714c8b932601ec4a24c89919601ec4744c8791a60224020c041190b00340654c8380e62fdc47d4c8180522f6a63ccc79044608844ae4c7998f225aa63ecc7d124531fe25b81a298ef170c2e085b30b6a31da63ec4d3123131ee4ba84a312a931e6113895498ef300c07a809d00de020c046812e9167257449c85b30ab215442d884bd130e128c4594c6f8b6616bc4c7890098c70ebc631497d875e14c2114cc6f045225f2336c0670c161b443364c7584aa01ba639c08d02b1255e01d835c908716cc2d8838e8453087c11489568c3713fc42140078c3618fc3368006801308f40044c638b5e16c463140078272001c269838098c708f46314c098b6616bc604498f874611424c6cc73131a0e4c292898e98e70e641ca8525132531c62d985af18cb0ebc2284c578946214a60dc22d18ad262e1cf838c927325f44c549018b7e14c23b1c9010422078c3b1490983c2064225dc0850429038e071896b044a262a1bec3e308050706484893881c7088c63240098b5e16c425d400784460ac4003800901c60df40e04991983626441cc89948c1318240334763861e0ac43b14c6f98de08a4115895c98df2594113898a98db248c2d985590aa216c42da81c110a618fc25e86d116d6182c48f839b00cd1aee36b86bb0a8931ae01b80b898d3094c19842eb85620baa633c4a10a3d12ee25d851e98cb08ac4ba4c63896e147a630c6b30ca9317e0ef8258980f002c0338c070bd531763478642989705ac62546578272195a62dc09b019531660b5821097e7026c5f94c578b6216d40fb81d88caf0bac06f86570d1e187a617cc2f00cd315601981fd18a705ac0c34c518da2313e3058066989b0cac1554c4b8b6216d40f981da988709e41984c1d82d2307261fc595054d30b62ca82aa98530ac40dd4c15884a0f04206493d8ace24f2609cbcd013a04ba5d3c245062d18de5d3863698030b8c1884bfd8b8616fc2d885b517df0854109822d03b92fb62d885b517b9194e36b8652920712fc0c6454991921524622890297d319cc32c860697cf08c418349378c861a3c30249298d8a197a2a4c549125e0aac2d089368a9321ec49788c90a92249c4948bdf8112011a494c5c3125a06ac49482790662192e04380468a93232449780af0c9615225eec171046a07722a4c5c30a922d345a383308a9302bc2e185c10a9216c42ad803b00660fb409687078fba02c4383494d845e06822ccc599129716f436186d70da918e635b863890f721ec4a685af0b62252c174880296b30034014812f01e52d265f4814c8bf317e433d495f8d26115a4a6c5b1129921ee2d8887b129b16d43d8494b8b621e8243dc5b110f61e8249ec5750b31242e2d985b501ea03c42e185c10026003404e8187040604ba343c6d70d0d21ee43d85a5175e1b9436b86531215192e4818321124a033c48888c9005a192a43dc5b10b5e200a362c6c70d8920d62288817874611aa341c6830d2e1baa33ac6d70ce9203618685b10b6a205c4068b48902f16bc2d8881705c20ba443d48178b5e16c441a82e3102d2036172880c8bb715fc2ed49178b6216d40ed891580262f32485c25d05d20ad2370c6e30dc22e6a484c92b09a624d20c8c24312120a2c0c8895b0356253446c8c2b010e2f7a484c1911212256c0d5894d0c1a2362484c23f0b5e16c425b8905875e147a2f4c219043625520c8c243032217a4482890904f2311446849098322090c2f4823f17cd241611f88f917fa16bc2da8c01122e24fc067890a91f316bc2da827b061523d603f8c2c91e302745e645ef8bde23d447880f911e523d608080fb120517be482892501fe23d20c8c1910bde08fc5fe8045001a00ac016893d17e606ac48480cf122906462f7823f17fa06440068bf312be232c46380370c83033c46241918bde08fc5fe8c410c82086c4af88ed0b420644155830d097e23de2d785b10f1330a428f46418bde08fc5fe85c30b8216cc2d785b5061609ec4a38bcd01e2004c006809d025e061c5ed895e8bdf17b42f78789179a00345a682430bda17bc3c48bcd002a16cc5f5864112fa2fe42df85b111ee134c47c838f073e14c247cc9450266247a3c4c789001a308447c8bf3128d23e6190808702ad1e265a689470c9709ec5f2803e8c8316c43ad45ef8bda086c5fc85b30b6216d432587890ed2257c06e88d31192059c5e681bd0026003400a8095013a19040c58b59118a1afc24d88e50bde237c19b80250015192e2f6864b11f2251c5e68013001a061c4af4947987e2444098891291f316cc2d785b504f62fb418548f7928204c4099892b17d62462325c5ed12fa2fe45f78bfd00da234c26985b30b62231c4728137071e232400a8bcc8bdb090c2f6463d8d9e18f2319c94b11ee23ea2f6c5ed0b7e17c4298460d805a) (ReplayFast.packedGroup 6 0x1b8c35546298dc61a9230cc6590ce5183e34786b48c171acc31445db8da2176a2dec6df0b79180636e85bc8be71b542de45ef8db616f22f5c6d90b79151635e85448bcf1ae42a244318d1a10c2005c5f30015176e2f5800a8bab26344c845a38b5630522a8c5a70bb5139e2d7864e89cb00dc5b644e18b621382271c5af0bcd0b262da82c887d315c41f444df8b621392210c5b30841127e2b7849e87df15c41f743eb8ae20faa1f3c57107cd0fb62b883ec881316c427142cf8b62139a165c5b109bd0b1e2b685a2855f16d416742238b6a0b2a0e0c5b5058d06fe1a28b5a824f022c6154125805e2d32085c4830031038e16b820c81bb049c2e7812480fb11945a840778102016a033c6710765018e231815880832d7c227403f8b9e0cb2011c8d9000e08c42d785b517fd006e3678618801301d40f4801f0095001e00480070b6616d400d80f5001a2d3447288db1806042407b810b17d616cc2d788d5118e309c46088c5043a04ec00e802300961804368860b00fa2ce4474402383be078c48b88d28037001c00d8beb118e232c4788640803723c403185c30b822f6c0204009801208bc5f6800717d616cc2ae85510b6a006c085808d037e300c07a8c770212004c0068391129a068c14b832b04b212dc29781df0086038c46388e91182231409d8077003a037200dc0070036070446d401b800e0704004822f000e239429388ef101a2fb4469839b0446232c09a8c8900ce182c36885eb0b6616d461980f51216238c04a809d119e0ce446281650046002a004c5b30b6a001c00480f5001a02345f5855d0aa20a7400d803f11b5006e2d985b501ea00340468beb18320234195803f11a2231c136801a8013001c5f5855d0aa20a7400481c1968e018e01585c30b8216cc2da8b58808304bc601401b88122042004c0d910f616c42da88e50a4e23bc26988d3045a24540ee400780822fb4003893503820024499839900c60abc4968931125e23240438bed1256088c417803f124e003400d802903c21754479891100ea04ec06e42af97da24c449281351256088c4968079061e2324306892d047a2fb4495892703c212dc47b4063800e01045f685270381001e0318041000e06fc4bc88db010e2fb44b585c30b7e20bc01f894f041a00ac0148c2103c2243415788fe837f06fc46d45d584fe0322031c063000e01046318c2286d705a4175c23d18fd0abe07f86f080c7001c0208bed0a4e038c1578063037f023402340638562239461988e3067223bc269839b011a08bc031825903be06fc321868f0cde0e02157c007011a01045f688d317ee01040038bed11a620bc046822f0b8616fc157804117da001c1958968855f084c12c406386562362003c04117da170c2df85b1000e018c46d898912f225ac631893909a617540458043005600b40148c21041a18cc2f786f480c7170c003833100822fb403188e5128a32043b140638082001c2e1833100c60bac2ea82af00c60ac41b58b368b4b05a40c642af8116170c1988bed12ce25d44a0830f17ee250445f85c30b8216cc2d285af0b6216d409582af11f5175600382eb12011526035845086d716d40158029184217bc38d42eb98c60102031cbed0b6a234c46a88b31195001e003898900822fb44b585271272134c46d808912862fdc41340078a5e001c47280890082149c4ca8bed12e204e4071899319160e5c0338063011208bc305860f0da21acc31f865518520bac62f406397da25c4472816518562542003c52700821c641b585d50a5e018c0448bed01c608bc48e84d3000e1b443588503094215240d1491d932e25222eac08917da320c4a0436b8a5e01045f685270e32022409c80e30baa247448f83ab008612e4008836a923f2644033491d85620224117860b0c1e1b44359863f0caa0bac12c81df037e30a40b28043005a134c4a942eb811204e418682eb04d61c86021800f129917565f6822f12e61c844b785d50e4b12e40d1472181122fb41b98043005e25b238cc13917da038c47788d30736001c368860b00ce14bc6444009875a0022268c2390a3d10262d7871909a1101e204840716611c661718822808301046388c6e855f03ec39087190e520abc39249198b8616fc2d885b5181e0762489c3a30a611d8e4b8897b0b8616fc2da876291670ac41878838907f183c033407d872601f2417c02d1699209e2e185c10b6223fc09580fb0e69132e0168b468083010441788c88083010441788da8083149c2da80410b6208b40ee81d903be306c6258139104e20fc2ea84cb11c920fe04883a100dd20be02085b50b6208b42ea81dc899723bc1cd84ca904f16d402085b1045a07746258c1b03b2077c29381390baa2644265880d81221d0e1d1806e8bab02242a4c00f007d132e46888e9119e2304113801f00ee0376617804e808315642a885b10b6a010429381c1027226244ae896b127230cc26984bd130e22cc25180dd10a501062d985af1792132c29381c10aa215642d885b5097a010446d898912ba261c49c80890946134c2a488b2808315442938559097a132c0e0855d00820a742da82b10baa258448f8995187609b440545d58996149c0e0855d0aa2010414e8c7912ee0e8c2ea470d8e1a0b9438c45d58562175426885510ab212f42d885b50e862594269880d12b60cac41f47438b62))) (q (q (ReplayFast.packedGroup 6 0x339e21b85d0975b13140c64137826e04e45d64ce58abe158c0bd4ce383ba075c670c25f19bf0b4c1644c5d887a0f9a614c02f008919be0088017163e0faa30fc3ad06e1183e035815e8a0701ac03485e50a3d107619f83888703163c27141bb883a03d2002cbc50341000e1c085030c1e19ba000c2b103c6000c06f8001000a06ea001c61f0c3a31743018c290006012a0ddc219037533761a6856499b70d5c01b849e99b3052c66bc9710b35335608980c299a70b6c095893919a3027407a4ccf81960a72611c2d11845333638180b10fb1332e2908ba2999316d416885d0998f0d4c662c47109152d661a98b588cef10ac33b490b8b9a172c095890b02512f5623b871b17aa0b2a661c477038a1382205c4250815330601a8060997f19f41f94cbd885e02c460c44e78b1a139a521c1e9148532ee0bf8490997309a42b24cb798f2115a65ac5790b3115162a2865907a132ce27e85d8996313f416f84e2943b298452b80fb143932ae238848c974b16145d24a9b87861082256c4ad0ac9298e2f7863f091528d62d685f2945b32ac5514a1f943e28b2138c57b04e1287e50f8a6301fe28d2516ca2d153509c613885970bf717ec3664987930e17aa5b4cb6907a132be2e78334995b141c2984a598ace165c361869b0be614ec2464a2d94b204045164a1f81f203ec50f4a3981fe28e2655ca4b01f62aaa654c23502e2068a653c22f193d329629b853f07e1328e0bb81790ac932862b2817916cd327e0b481a2993b302c16d805a993704540ff806099330234195825883ef020c0fb805c992f0b0c0764c958afa1762649c08d00dd32461d6836e991f08b40eb84f10595323611681f3191705ac0ea4c8984620c8c18146e18dc21b02643cb290b2d320e2b3894b92962c8263fc2a1058d06ee0f181ba926f00dc05f41bb809624dc0dd4c7d826e026406f4c7b84620c0a63cc6690c0131de11b806e98eb08ec0d04c7189f20172637c45f023e0572636c03b09360632631c03b0031317e0b281e50375315e23f8c518b221592625c21902ca07840de4c3b814603225d7c3a5175d30de1618237060530ce26a82df036a070245fc307058222fa618c205184f020c02e4c2588c604a2611c2ef04be0702610c13d08ad306e237848c98330ef41e94677877a19da60bc6690dd519de2a883d30cee1b9a60ac4390ba1303e21c83e68187027407640bd8186003405e4bff846e0c225fbc44107152f6e1e183e697ab08e45b84bc987ee2d6a5d7c34506e12de62d985d096eb13dc2e84b6f8ada0d8616d84f90ba10d661ac801106c12db601a833f06b52da632c860096b710d41e183e896b319d434d848b167714fc1e84b3987860fb215bc2e3056d2cc60e582cc932f0b542e8499588ee0b2a4c9c54f0ba1264616f82c8931b1a4c2cb49898cb21b2c2cb49878cee0f4a4bdc237060d25e623d8479003125de1268c7492eb0b4c2e849738a2a01ba4b8c929062525be0a8806e92db072c270496b839607024b4c2f312c9259e129853092cb141c271496382d6075a4b0c5e30591041e0a4810692bb168c344c6890d8a165a4aac3a312a70edc0374951810201ba4a7c00d030d252601a805a928b00dc0c648f7811e23da4a1c08f0e8525062b7818c927f11f41654939887604ba49ac43301de003402d4933814603b2498c41d164524be01a805c82171214085492d880a1122495c3a3089d249e2438564924b10f42e8492386920d1c2b249218652174248fc3a106e12476118808d0646096248ac0130171244619285d0921b1314155490b8062017238dc4f10e3524062788507081122fe183830905aa22fa47fc4250bd514b629685d091f701b41dc48f788ca0572479c03100b522ce0418033116523c618488bf84be2d9a459c20300b921ee284806e851f032c00a8368850f0a3c1438564904f08fc5a9476387560dba38dc47709bd1c6627884de867b0cf437ac3ab06d11b8e1f18b79017d1b7e24d86dd86ba005c0c646db8102055a36cc5290ba1082610482070ba11b5e26281888dab063c368c01706b91b3e2b685d08d8f00cc02d46bf96ba063a107c3ad1675082e014805a823b083c2e6820a80b300cc0408207023a016235ec5e5047e0c2235cc08100b91ade009818e8d6b0214359c3a307711ac6019808500b5139634a84e501721254050856504fa167c15346af80620182355c4f504211aa604781588b7b16f433083128d4f047408f85d086830d0c1a085648d4b00ac021429b811e0ee208cc40508a101de018811900ed0a4e1498557053517f62d385fc8d3f01cc61846978b4e30da34ac03716d11a3e2da8b748d1b00dc0c3468b8b4e2f52340c5a7175d19ee0348c168ce716d45b744d78b52135a26ac5a909a9103e2d5840e881716ac205448f8ad2123a1eac56b07a90f4e2b583d28baf169c2eb42b38b5a0aca206c5ab08190ade2d682b6856b16b415a43d18ad60f422ecc5a70bb117762d385dc892315a4248448b8ad2122a246c569091919c636386a68cd71b1c34046658d8e199230ac6c70c2917ce36b85f28c8b1b5c322462f8d7e18ba304c6cf0c11198e367866a8cc3198c330463b8cc618ea310c6630c4119a634b86948ccf1a5c34546598d2e19ea32ac6970cd1193e35b86ae8c871adc35446418d6e199a31fc6b70d3d179e37185e68c67) (ReplayFast.packedGroup 6 0x626aac2d5172a088c0348d5502be04aa70cc2c90aae386270fc2f3065d3876094812d0102057a45ac5ab0b5222d240ec4251039386e11681d69c330bcc5ca82231c2f08e42714def84be0bf42c78def053938560368448971b07045c685649c270cfc1c54e11915a13b43c24e0f8b5632dc0a5886a986711cc27f8c331929383645584ed0f05382e21e8b7585aa15bc2da8b749bcf053c1984cef81b20b2226bccef0bb1103e177825f199d102e21285a90da61a142f7864f081e102c06c853f0a72135c2fe81b51bcd38265ae81869c0f162c12f8dff85aa37fa45bc5a70b5622da702c0af027a04a2701c25f05fa0b22700c25f05fa07026dcc5ab1b7137fe16481c101ca2e0c6674dfd867e2d5a6fdc0d91b5537e62bb8de89bef13e44ba4df58b2212042b24df384b214c26f8c0830a6137be5c181c09bdb1fbc21287e696e72d9c5b982c89bd71f9421287ec8dff1bfc38087e388521f8a37fc425085a1bfa6f4c5670b31379e16f82229bcb15840e04de3886a0f0c1f38b5b1bc30cfc6efc03906b936be27b8dae91371cdc216889a8d032c943404731912e10b43984ddd8f9210b437e4b9b886a0f0c01d803707d926465cd80d91321369627b8da49bb715b42da825f0b1615924b3c4f7071a2d5c1cf83a912ce36926ecc4f912cd375e27e82430a61375612f82ae9ba713ac6438cc49ba313bc2f9467986a619e234ec69d1989373e0d084bc9b9b0d4c1e84dcb884e1f1a6e4c4271129371e27686009b8b13fc2be85d69b730efc5b446799b7219e41e84dc3884e10ac44648f181de23c41114a19835628626e0c25f18460bbc2c5829f17060a526dfc46f0aee2caa67ec47309fe33f25dfc2df177d36f62c882989b7702340ab4b698ad62da23e1c80509fe1ff218ac3150f8536be6d28dae9b7318fc6624db7885e1bf26dac3b109fa14c26d9c03300c136c6044825899bb0d2c66e4daf9b5e0e2a6d4c4eb1b51369600b80111b4936be036806b1b4d36b6276874e9b570b4412f82ef0591227e44f84ef0f0136a6276877c9b4f09646b84da5869a0cfc6904da386b6127a440cda30e5610b44404da3885610bc3974621829216f218ac4ff0f79041e310866102920b4c16681c101b20b7c08383150092090c1084d71873e35c2478c0ef11e1368627585f29b3f15bc4ba4d9d8b5211c42758d9b8d3a12326ccc4eb1ac9365e58f83e707d20cfc05a801892eb16d44ba4d958afe17f26c9c0c704e1364659087a29ab3006405c8d58931b263422b4d8f85ae1b3a6c6c09d017125c617089709b17004c00a81dd00da0e3a6c4c015002202fa6c3c01301e9361649b8d8381ea04b22c0c58105ca17626c0c08f025535fe4bb85309afb163425e4d7b814603ba6bcc5a113b135de06389c89aeb2c942a84d73802206326b8c3a90a6135be12882148d271a4c2cd46e18dc2165a67ec3670949305e2a88c1719f925c64b88b209adb061424f4d6b8ace15ac3ef4d6980d207746b3c01301d935962d38d638aea16626b0c5750af61e8a6afc7f909d620023d8c5ad0b521ec263cc5a70b52200a1cdc14918f1000e1cd800299a710ec6694001843a0002696c4f51a59013e00f804e97ab17345ea4cc789d6331a638c08518e131261188c92926b10ec49a440f884a103a112c2251891350e0b98d429a2300746884cc389ea330a6aec0a30195355e1728680993b021464e467b810619ea339c2d10ce5265627989949a5712c46954b8d89b22e32596c235165935566aa8d5700b9356e1c6838b0786356619f83ec9aaf003c00881d700da0e2a6aac06900d6075c00b838a9aa70ebc6a8c23900dd353e12f82949a9b0fdc16346898d122c6a6a5c2f7070135260bf84ef1835351e11781a6835f06bc60d86358d3618d26a2c013001a06326a1c277034935060b481a49a7f021402f4d3d875e17942264a9f806e030251cc427085e1cb2518ca3114722a7a45dc43907d106ee2c185790afe22ea055c0ab037534ee03f8826841701fc1054d3982d6062a69bc48100312c9e2ba8b269a6b12d430f4b8382e22e0a699c3a7083e1132698c6ef02fe1c0a697c08d02ae057c12c836188760d82696c1cb041934ae2a9854b0ab2157c5e2822f034534a6023804500d600441b44d27884e0efc1e84b27964e175a686c2e51a0d17de2fb859a8c5b34343164c7998f21162692c41f01dd348e13e82750ac934860c3849e9a3f15c42b683f89a3b0f342b24a31820203e45184d1b888603d268ccb5b08a1345e2aa85630539345646c85d09a270b8c6834d11820234422edc1670bb53446039804c9a1f157c1f646558b2e19541bb404f83d2013a686c6190765342e0dc8b1c8bf317e42cd4d0985aa03ba683c6e11279019e3048066921324244694d0581d2097c1644d03994a1292680c49b1359179e2f386c0953b11c4275848c8cab19543654a3789362512517ca2f153a03fc51b4a2f820203e451749cb8ade2dd2336c5750bad0dfe336837e93570b8c5cd499d86720dfa4cdc99b1356266407d89a89337266c4ce80ff1395266e08080f9133533fe34d867e99fb10ac22b4ceb85aa33aa65dc4ef197533ee1de8bbc99f30b5c129833499ef13ec5b14cf589f61742679c31f0a4e2e8a678c1ab13f9270606789c099df0c44676c6610dd933ae21b80e9025133a617982d10661)) (q (ReplayFast.packedGroup 6 0x3962203c7a31cb20f4c12f86771c5a101a33bc6770ea5101e3d18e5907a6097c2038e868f470f4c12f856301d210dc2108e5904b6355416f8d928d0b0bcc740466785aa03a4342447f88fe34da300c3c10c02365433382df19de10321e9c3d30fe239641e987550f0f15e474246d580761b52341c68307e50f4e3c383d31cb21e8c3dc482b877e200e36186c10d0e2c944c8840c8f7315e42cb86c30d821a1c33e85a31bf638e23d1c78707a639643d184eb084a15a43dc8d650ebd1ee62bc87b88f4739643d187f78aea3a123d1c78707a639643d186971b551e8e3c383d31cb215e43fb87b90f451fde72c85790f0e0f4c3fb87b98f7219ca3fbcd9107822e2a3dcc0d912b91e1e1e984250b5639642b482d50f0e1d6c27786010cce10942d5894b0f42168c6b180d91c06200a3c3c3d31cb21e1c6f784eb0ad21ee427584250ad2383a3dcc4251ac91e1e1e984071cb11a5e06c8e6e8cef1d241e08b8b1641101e27584250b5639c21e9c6771cb20f4c2b8843d0fee1e1c2038e2d0fd61fa42b48d98880f1fa43a982d505e636e40e08799036a2c84361869b0d5a135427e84e30b1a35243f343d38cee1f1c72c840705aa03a4164843707a639fc2a687871cae0b7c34b46779cb215a43dc85d30cee1fdc3a984ef1c5a382a3eaccbf0d8119de3dc85d31cb215a433b875318a213bc70546778ba6396416a80e9086e0b2416f87d50ea2305c70286768fab0b5407482c905be13bc72b86968f731ee420387f71ca21faa3dcc82b1cb21f543fb87b91a1a1e623eac82b0ba6396472387d51b863a1c3a94e4785aa03a45ff482b880e39643fb87531c5a3a1a3fbc0e905aa0b242b883c31cfe1e362f18ca08f0f13a4664467f89d63992203c7d307a71e1c33f84070f0e0f4c3ec842b0fee1e342d48567113e32d23fbc40707a61e1c3ec842b0fee22c47458e8d1c8e20aa746c42b0ace227c4a54e8b916210ac744c56709da32d23fbc2d501d2380c3fb85670b5213b44a5879c880f1e1c1e984070ff1371e6e3866708193a1e27785691c6e252c3cc4b299652166a742c4eb02fe3992723c2d51c8d179e2f38b208f0f1e1c3e44e479c0603a4728478787a6227c3c38e471cb13a0e4a587a09c8f15e47418e370856391a741c42b0f9e16a416a80e91c0639c62b4861c9cb3101c3e84787880e1f7c3c38e711ca2314472c4e819c9e138a738c78705aa03a47018e571cb11e1e27784eb0f0d39662b48e589ccb165c594cb291955391e2b4859897172e2c33e86c09c4714545c98de700dd37062c28e708d0b386473f467f87a61fb230ac2d50026388a203c7c907a6101c3e5440b9cca2dca203c5690d0a37042b683d305aa391c2d38615081610f466484e91c5a17cc33f8e810ad2169c71685f30dca101c6e284c30fcd102e2d385691b820b54628889f0be619fc3e38e39080f169c2b48471080e102a740ce390fd118563428e470afe15a430a856d05aa03a421b8e7f1992158c1e184e905920b7c72b85fc9c8f18543e94bf598760324009826716e51b4e26a8bf50bb91a1672386150895101e21286d30d0a17cc372857f0aa2168c20382df01b2096c16440d1815e03423b7c4ff0edd135623884d49c8f18547238e7e994316d46508b729cff10dc72fc0e91cbd1a762d4869c8cef19dc3af4e478786391a628c42b18a122c62d585a9116139f6043812e9cf708e45d14e3d875e2e8a30ac2d51c7a185473cc3d30f95185630a8e788cbf031c06a46158846109472d87c70f6a1e5472b80e90786111c2108d5b015e355416f814b018e0c4c06886150cbd39e63e783d31cf12a6e21e80e9153539e644f87b50b5215a47344e7786a62da26d4c58718fd227e6d4889e9ce716d45b98b67002639ca73ac92306e139ce00b83cd194536762b48d9c9ccb003c0098e649ce30ef42a24b8d8b6a2e326e3c5a91b8d39be2bc895c87a713141e94e6d819e115a735c5671ac939a60a58cb69ccf0e2c0088e65817e1ae2723c0e9086e0b547234e639706398613c81c09cbf38cc2104bff96ce2ffc1644e5d8026005c1e64e3d9c3203a471e4e478ac60f2c5b9800f1c8d396e17e8e069cb31f743cb85a91295395e21587c496eb01ac22743d396ea0f4a70cc2f31c31394e1848b9496eb10dc5ba4e4d874e0e2a4c4c57913122df2485c0691215382e6b287ea9b730b546dc431782960c5a1e9c7d11c160f4c3e48e2d1c6e35ac6d6861d92961e52005c61d0015392644384ed0eed36e670180e51ca50f4e7058e571ad6372c6d68e3704be180432c86670f8e36b416a83bf1c9a36e41e980d906a202bc724868f16e6127c00785cb0d7136b66d687ce9caf382c3e246b982521ae40964e55801e005c1ad4e5398462e0c2c7840e9ca30bf41c08e4f8a261122628c42510fd11d62b7847518a122de2d488b69c9b0efc2064e4b913213b43bd4e498ac211ec5b94e47817e38c2722c2450621390e71081c0839b05ec0e6806e9c8315d42bd8577106138fe06582929a43005c00884791a4138f61798e299c522e8a71dc3a70719364e6c987949c731e841e08b8a9c6f16ac2d487e89c6b10041f34e33874e113a718c2d51c3938be2b38cb49c5b10943e34e2b9c420b22714c3af0891389e041892e9c4b0b5471080191c4703945b94def85aa380c07282d5019637ba710c26504ce) (ReplayFast.packedGroup 6 0x72421e84011b2d242e0d589e8907701540374835898a203a419c3c11779204e21e8b1f003202d41f4480f89fa1d6a3fbc43b08951fc617182b28fd709a41a047e990760ba440947dd85ca0b8c407409f813e02842b247b984c60a523ccc0f501b91e360cb8b7e8b0b161427a82db0ade16c426285270ba2084421e878799021b823adc7d3164e1f42370c3f90da70aac50346b98b261592347c0550255199e4b7806f00aa334a30ec2ab1c7d0eee23b84f50396138416d856f0a4e25d41088055022e0eea2c2c56f0a8b13d416d85b1081710ec2e843bf80aa08421ddc8270445099616d805504a2084209dcdc9111504261a9869c8017002c1df857107a610ec1dd85b505aa1744084815305de14ac1984109821215e42cb86c10cfa15e43e385850f29042620583d308760b540a983c301d21874084812904ca02dc6cb813b05be15e437087d287770efc2b8800b0a8a0f4c0a9843b05aa16d423583b5076e14b40b0c33105e201ba005c161077e0f4c21d85630cce0fa405b800b07ce096c1ae833f02120eea333c16104be096c00583bf0ae20f4c21d82d50b6a17441dd83d305aa03a422184631216394a1ddc5791c6e15a42cb87cf0d8611c433387c682c30efc00581610f9e1f4c2ba818f9d0a1d3a0b0c3d3151e10ec2bc85970d8219f43e78dd302c20d4405783ed0f2a0eec5c441618af2165c36586170f2a031c069400b877e0f4c21d85450016158c2ab826504be0fa405b8c7f031e0a943a98acc821303a4210400b8fa20f4c0058545077e15c430e86b902a2227c2da843b05aa174408488bb07de05842aa83c518fe2d5c2908bd71c0e0b0c3e786159422285426989f68213130c30e86b905aa18540848e070d1e2d9c61e82df036a2794369817f0eb51b4e3e986d309fe1f3235cc3d3087620d232bc3b508a118761e982d5078603a45b980170a45185616a810917fd15161df83d307ee1f42291c43b17ee108209dc3d301d2118c1e9843b05aa04ac2a28b94804f01a4184400b877e15c41e9843b05aa16d42e8813b0016009c2b1855704ca0fa445384e303ae148c30e8222804f16d41e9843b0ae20b542e8800b19960b2454780270aaa0fa41f38109054a11ac5e78a06804f0f4c21d88a709c61114291894a80170f4c17e8da90016099c15f84430192111435e838d0cad002e17f83d3087615c400583e9004e0b543c6400b80160bf430a80c90f0e36a41e283df16ae1af40b082c30caf0a9454a8b1516262bc426980c7106505861e9843b05aa2dcc00786b880170f4c21d82fd0c2a03243c382ff07ce0fbc2aa83c516ae31fc1528a9516262c2c19b800b004f04244aa846a80170b5407b82ad0d1e2dcc5528acd02c231f404c802700151876084846a839b11ac222896e82770f4c21d83bf05aa0fdc6f782a502760994221861d09ce1d8c2228463071a195c0978c811762073232bc5610ac602dc1f1834f1c41187609d83d308760b541608c25027609941e98557114e075c22183bf07ee37bc15280b7031e200422286bd071a195a09dc3bf07a60fdc21d8def054a0b5430e81c10276118c0978c81176607363a989e082771e1c2b883d305aa11141c684e70ec611840e08b83087637bc5fa83f70b6a174422980b707b20f8c3dc8553069e38940b581cd00e214ac3cc8753150a2adc55f8ac3159604ec10d839300cd1e665648af703562b8230ec78705aa0efc1e9843b1bde187423181290586111435e838d07ee0a940c488010caf195c3a9c17f0f05195e55d8acf09a62b2230ec2d507a610ec17f89550ae216d42e880b707b2187422285e300de328408880450a56024a30ec46307a5102e1e9815305aa0bcc5d08330877f1874205825f077e1fc43f485ab0ea61f7230ec7c50816097c1df87f10b5213ac2b48dcb0c3918060638a9488171f3c3a786570f8a13ac2d4856905aa102c21386010fa5102e1df865708161fdc3f54657877e1e1c54787c50cae1fa42d58753884e1d6c2b484ef1d05195e54787870ad216a42758657084e187232bc7530cae1e62547c58f05fa37fa33cc2e5062116161e08b88877f16141df87d08a8b01a402e43bf8f9e19e43f88c7904b615a423887c50f8e372c1df87d30afe0d4c2a247f184ce158c1e9843b05aa03a421084411ccd19e61e984431c6e1f3c22182d5087616d436784e904be096c23887c51b961fc41df86788fe3372c2b4879906a637021d9cbe9076516162c287f088170b541e9843b01d2102a3f8ca8f01d2227c3e38a8f01d222dc2b482d50fa61fc43e24a8f87a60b5421d840a8d0715fc34185d68fe3109c30045858f0e1fc42c289919126109c44445858f0e396c2dd87c7084e221c3bb881b0b0a0f04063817f07e633fc655495d8b422a3a453c2ff0a2a138a3f8c89f0fe2161c3c187870b0e22d42c68569114e17bc31f8d488fe31fc43e8895d0eb60f0444f86790ea125764ae83c10b56227c73b87dc92bb0f0416a87870ada39cc06c85691b8d252e4b7846a8fe31e1c3e347b9971a138a3d1c2ff1c2e07023c3c44307a519de21e83e8880f16a471743d39cf2101c1e987f08ccf0f0435d43d39cb2101c1e9825f0eaa1e6c32bc57b1d09101e20387ce812f025c32b45e797260cd2203c3d3080e158c3338e5908e216a412f825b0ad215e433b87530e920f042f346778f0e)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c00b84790c560df440789948c5713dc3b88bb3125e137c400423f89ee127c23d847706fa08fa2edc3f9140d0df6129820d06620cde11b81dc847f108c64081db080627dc45b8d6b047e384465a878e847f35ac09182299b5a3592091c8350eb9025e27b84bf05b20c3464080f70ade17442ac88d9119e127c5b68007063e0c8446a88cb1882025c09488c90262048c229814d0c5617d40fb81df00aa08341248827195208a20fbc5b117e22422091c37d11d9025e5bd8bcc804b016416c830d190213dc2b7803318aa025c21d81530816126c46585b111b2234c25f80250222232409882a7126e004c0c381df04a623541988219188217b417a8788812f126c02c82d9190213dc2b780970246174420188ec812f12fc02c82d9190215bc0fb80250b8210dc08f809704a633e419884951a460a9a110c06d047e06f61dc8dd8812f00cc27b818708f606f2012cc5500660b6418684f70ade17442d885b311be236446988c5004a025c0c381df04a6259c46a800711ca086460e8321066e23440948c41179a092404a85db0c8d025e46282d9061a03dc0b488d104421dbc09488c906420a9c46d826b012d1dbe0098bca83ef12fc02c82d909ee15bc2ad855f0ba210dc08f81bd00aa13dc25f855f037a094c1988d3d03ed0a2e1a5838883ef1acc6ec41bd98aa00cc0c3805d1816005c04185310516137c5b9412181960a6202cc1bd00b210f40fb8c8109ee15bc09083ed0ede157c24f412182422b0a3b7c0330ade016421e81f707da156c1e182090a920172335c43d1c6917f658f8e34837b15bc0fb805909ee06f4200843d07ce148e2ad85d084070f0c71a41f18a4e2a3c2e88d71108506f602c843d03ee048420083ee80b301642da84f70ade0b54205878682db16d427b856f05aa102c1e98477093e00cc0c3816d022e174202cc203037a07dc25f84f70ade016424f855908f211dc205811503e2148c4028e11027622dc6b58cb48a4707c46b583151c1a06ec3e089910a4617f202cc1bd0066061c00b80588a470b8c42341f18abe148a02cc203037a12fc64084f70ade00cc0c3847b00b22b0c01985c3030e004c62a83cd03e22d74270857309fa1dbc593866b0f8107c60198c0b030e05f402485c316ba15cc0f840598066302c21d85b3081601641ff846a8cd7175c33587de83e307c43b7c76f0b2e20123b7c6c10cfa1f8467d87fe83e328440f887df0cd61f0c2eb466b8dce1bb433586610ede0b8c2c2476f99f621520f8c93d0ede341c59386c30d820b8c27e86450cfa14c412181f109da214c67d884a8d6b08ec0d14203837a1ad410140978562025a3c9c23f0a3d1ad60198b7500b9080e0fb87930d6a080c27b856f093e157c21b85b31c9a2dfc21047938d6a06f40fb84f708ee127c1128385089d1e3e3c78792906f217417088369003020c5c446b5837a200427b86b49003020c12c806d08991ad640786b50a6118c617183128b0b39143ae428b80ba01ac1c4422588ee13dc4ca84df02d61dca101c1bd03ee13dc69041fd870e26520dec1f7097e320427b856f03be0b6c40085850876102c2d885590b66127c5ab81fd04062a3c472800711a614c446a88ef060a0a2c10c891f09a609ac46888e302ce089431881bc8b0b161423b847b1002015c5fb844a8eb710dc5fa458589ee07dc24f81fd0b0a12fc3ad4bf7886e00645fac3cb01ce252e7268420900313dc0fb84bf08f2127c0fe85850eb51f0e5d482e312951d6e3e987b50eb6186c3b5c7c3100107de27b856f0ed616d416a892503ed2a1627b856f151e265245fc0e51c6107de25f876b0b6a13dc2b782d5081607dc1e98b6d132a14245478437089907de3b583bb00aa16d427b856f05aa102c24d86b3006a2db416a8c8117ea14c412681f7150a045c16688bf04452fd616a8527041a0ebc268476b897e1daa57bc59110332b2c2b247dd8fba20623b5c76b03be00d4613849b0ed6077c3b88c8109ee14c457b8d711c26136c15589f513f207844f04be98d9a19845e3ce4505c61e9a5d9c4f703b61dcc4ca490b921627825d8c299172b029c2b24b8b80d20c1a5c4cb730a6120d63d981b910010c56593861b06291e3e45e81b910b91dae01a8835184e1daa3b9c4df0a1607523b5c83509ee2bdc5d7892f00d20c1c3b88c810a6213f41558b89164e1dcc3c7876b06ce0b8c5824b89973e1e425bfc1150ba12de63618653056e1d923b7c76f164d16662b38e410b312b2e1308aca951f2a3c2e84af7906a1dc427b8af70a611dc601a8c0a8edf1dbc689876709fe1da23b7c76f0ee12bde41a8af7006a01745b9c06900d6147a57bc493106a13dc2b785b1132a137c29285090a16075400b8035125e0d6c040843d0ba2326c21e844f08d611441eb84209217242c4fc4835893620d22c2c58509c12b2e1318018959308f40d14a8f978e001a41ac2db09ee15bc41a8a8f16da0cfc21e8b7916ad2b0e20582ab11b12a3e547843d05b6320427b856f05563452420c43d078610840888b5a903321041748818951f20d401a82db190213dc2b7835b002e1fdc542820d0f0e07742058237000d2a1601185d08fef10dc3fb4a11862a2c9c3e0461b964e341c171861a8f7f0ee42984315862a1efa30dc61b1089252e42c84ff10a920d601a883505b613dc2b785b108ee2654270840b16da) (ReplayFast.packedGroup 6 0x9427b821504aa011c3704837906e21f24fbc38d000d270648484f70ade124c11f8bfd0ba1265e08f84f71b3d253e23d823e928f00640728e2a921313dc1098215093e093423d847703b923e628588350a6123be6e587c491cb276446dc9c11365047e08f87d28b0b0f0c210811307d9047e08f87d0832323540c888c0823f047c08885750b2e1b34330856f09ee1614469c5b505aa102a42ec65b164a2ea242dcd130f4d1fde1d883748b0b1d3c5e387b4862b078418842298b5a16a442d411f8fa612fc08f422589da2112101c50509c1047e08f83d3022208a408f83d302220c520b3c4ed10cd047e23b811f0fee13dc1128203023e04443fb816704531f043d982e30b0a35d432d4203845213dc23b849f023e1fdc42e82d5040508a608887f7023e059c469822917d224f242ec7f7117d08a608887b482cf0d5c1aa82d5150a2174710816701d22d9a112c49f0452080e1018167191a0892469c8bf05aa1db468382e30ec922fe2d889ca90bb074c409867b07c622fa08fc11f0fa108fe27b823e90ab05b4298478795d6290c55d461b9b0e0752114c5b109ee15bc4cb41f783ee2bb452481e5158107de0fb81e103d229120fbca3d03c62af20f8c8d5000e07dc467411f8fa6047c1e984bf0c36044425f811f142104b627b8d711095047e3fb8111023e005c0088da5030e2a1416a8228823f1fdc08884f70ade047c4ca81f105aa2f54114411f8fa62174088847710aa13dc08f82d5025a203c3c3816b09c104b623b84f7093e368c01786e0823f217408f811108ee1fdc01284f70ade07c427088d318a605ac01b812f025a03a40ea806902bd234e0da84f702221fdc2cd8025093e368c01c812d01b203a43da8be916f1217642a84f71ae108b611681d890ab04440b6844e909736941c5416d80da05b241ac22d046613823f9c22d03a91e3e0dc82b28f0f14c427083b900d207523b8c2a916111dbe5668a4d03d22be2346c245036506f6293899482db01ac12c4111804a13dc088843b02a605b2088c2d9004a13dc2b78111087a17442d981bd04a630440038d71089906f62b784f705b210f42e885b30b6205b40a78047118206f446a8191000e35c46d2838e83232fe40c881e311a506f61278c05000e0e9c037416d8ade0b643b885d082230b6401284f70ade05b40888cc90ba216c42d981bd04a6304410880071b1636120dec1bd080620bc476445982d6076a0dec2d9025604bc3b7868c822305b416c802509ee1e1c0a7811108b2094c0c18211037a1e3c0ee41bd80da08e40de478f84a6071441a4459822205b43c3813d086e108c3c784f7044a22dc6b587d308b2383465b87f288b324f4365866908b2203e27e8b26844b0894407811e8f1f1e1c3c7816c822305b43c3882f021e04442ed483580de203e27b85091ae226523c7c403105e0cac5034787886e17040b682d9004a13dc2b787870f1e0614129818319f20844198823703ba11dc153804504fa09d42b2880f0a1214940498c76901f37644ca839f05151f0e034806d0f7d1e6627b84770a4e13823c7c16d0f1224dc0b687890f0e10dc01287988f13004c4a7478785b21e1c1298cf906620bbc153478787a611dc21b816d05b200940b38c5302d600dc06e82c30662149c6998c8e82db0b6401284f70ade05b42e88771029e100c02388ec8ee3304c095467b867e006222cc531076211647258e6a8c8f0cfc110cd71071105b60b684370846009416c86470fa613dc08b8221045204f433d87d112be24f233dce4b1cd61fca323c02509ee0b6408b843702da053c1e9816703a221ec315c9950c4f36942f4c3a7071117565ab8479067e127a0b6c2d902da0cbc16f87d31a0e1f42114c5d5132905b63e9880f09ee009416c8117086e05b41108423132a35ac11487d08bab13dc23b8773047f003c00b8da2844313dc4b38da508ee059c6d18389001e01b40ea416d89ee009416c811707a60a9c6d582ef0662149c699899480b301644de416788ee13dc27084df0a12047e6d28388822f094c10a40599392033c4ed402580b20b6427b856f004a332408f811719f20cd4713816c822f0164012856f09ee332408b81119b560a9a04bc2a719f1009602c82d9190213dc2b78025087a17442d885590b66025c24f803512ce001c088815302ce054c46785b1087a0b6418f88d503ee08341be82370ede23e4094894707c617b40ccc52508d5044602c856f09ee0b64012843d0ba216cc2d8809712ce001c640811106422362088c0590ade13dc16c843d0ba2001c2ac849f006a04440b3ccf90cf60172088c0590ade13dc16c843d0ba232040038559093e0d5446784bf0b620c3418f88d5188207dc0ef8055041a0df41108ca90ede23e4468894706da086c2ea8610812f01642b784f705b2009421e85d10c56054c04b81110cf6191a088cc8100b215bc27b82d9087a17440a988cb08a6315446985b10ab60c3407b831f183a235446885e91882059c11f811117e60a9c4a3826b05ea17b40a686270c46311c30481990722319a323c03319f20172315c0590ade13dc16c8025087a17442d98c8111b2025c18f832111aa232c31588c9026234f42f6462b8ab610f4088823f89360fb204bc56f09ee0b6421e85d10b6616c44b38006804b016416c84f7004a12fc04b84370876047c11f803516da)) (q (ReplayFast.packedGroup 6 0x1742302c433087603ba301c5cb0b9e08422fac43d17d100a601488be893b321c66342b180720f9a101c2e904ba0aca039c47d04050196158806500e50ece0188c0a874310f41f6433d8a0a24fa19cc5c90b8e04a2158c10100e509fe43b883d05d2205210bc23903b905361d0836e81bf037c511413f8022010a07cca2714be03ec53340df94ca03ec52d4073946603e4515406581fe2a62025c17f0ff100763ce817f0e910026186843908a615c40398c29027e00741f188ed140e012c16c85d104fe279406f831f13fa00240f486030c0a182c2fa814d00ca092206fcc29003a0f8c21c804b027a23b42b882d908d6281c19c8330809730a400e83e3042e23b421c813f061a114c2b880df03be2d8427d804b0d2a2792025c073003e012c2ff86030c7a182c0a68065026a04c409989d7013a030c1568c5f1386325c4df40df827a30a400e83e3042e10e4235813f08a615c419e88ed007201cc186852d0672228416880b90186004c04a89d7026205343128bfb01be1fcc4fa82b113fd0cf64fe8073061a114c19e827f13ca0024301860b029a04cc4e4433d807201cc1868cc9018602e44eb8131029a189461c80090f122792178c1a703460a045e2427f8072127436e422796ba251210bcc5b003906de16c812a809b328c0ea401d985204f421c801d08d60bb402c401d836e01cc614813f003a114c18680cf08c20cf410b8d5d019a089c098804c844f274c4e789d5072a09ec13f89d1139a04d41138b48842f01cc22989c7138a0e541d98d10809b05343128c39009906de614813f05e2114c0db862d134d06de4dd833d136e0e54039830d1aba033406589a91b56004c0068015012a04c40a686250c462fec61c860901be06dc025801f1a020d720dbc21703be06dc4d7462d985204fc1788453061a01cc099814d13760cf44db83950c591d4e1d3841c85e330a423089bc85db10e423083e9078e032a09fc13f05da30a407b80fb020226a42308439107d0bb63a9813f05da0bc44aa42ed985203dc07d875301860bb418c89ce9153328c5c242ed887203dc2b8813f185203ec17686d891430c6c296483f92620fa23a9c13f027a1d4c29783328ea704fc08080fb01ee30a421c84610ea60fa449889a88ea704f42b88439027e30a407b80fb05da0ce419882d1018630a407d813f08c2275a1bfc35d002a02e219cc3250a590bb660188c882c30e7c709413f8ae210e4614813d08d60f8c09f85cd020203ec07b804913520bb427d816085db30a409e843908d60f8c2b883f705da04fc080849711421d4c0c489ac827f0404462833d01f603dc0398cc90ba226a40788405083e04fc46d8325063226dc4dd89b9136226d41ca8339043a0dfa176cc29020204f421c846b07c623141eb83f7067a15c466988c3199217441768101118a03dc6ae80f101da110c006801501520d744db89a7198a11d41b388a885db040407d8073009204f41868a5b14ba295c1ca83250632295450f821d026a20fc6308c2505d9230e09e843908d60f8c08081051852230c2bc8cec82c3058407687eb801a1faa15ac25d0569334e08285a70aea334c676c4e91bd1334e6148101027a10e423583e30ae2231459384fd0a6224444d948db91b6357452b416189f6334c1ae801502c1334e006816181de1104125809302c126be0ea89ae998b031c41147eb802a0d7239fc017002a1faa11ac73f02961c8a0b8c171046a068265fc02b017d329e6958ca7093d31462798c5081c713e40714cab847a069a1eac42f01620f5252cc56914b214dc29a8d9a994315dc27f85d69937157c210834d1c992fa658f83e68dd335c428482ca8c9f190c374448d885217ca238c4710c7e193c5f4848c98d30b5c6344c8f807619ea63ec4f9199131be045874298cf021c235417983b207540bc82ca863b0c742e84c55811611843594c5188ee1382623c50709c1310617b82a6984f11f44b64c2584d60a9a60ecced0c6125862ab80e905aa258260bc0e905aa0b22609c4db07152ffe22a83b11bb109be12e826e97fb128c59347d58faa166a5fbc43d170d2fd6215898c97e727a42518a0297d313540be81b504192f6e283899492d70b4c4b54bcb9a1e127a5e3c96d039637924b6c4f512d9080e278820289ab13ac26a4ba98b5e272a5bfc4eb19892de61698d2c809f01d40274b6d810231ba114c5a704512d9e21a8bda826f04c409b4aed805a2ed2128c5691ba1092e128824b00dd02ee01c8b7b017514762c6851d09c52bae1e080db08192b0e1b38b1095832e4c2f385cd0a610d6e01c835a957b138c11c87a3044602a407749738a2625ca547c23319252a1617c806e94930b4470f4a45829210b422b4a43842a084c12581dc947b01546b7499789c22cb425e493984fa159245fc07f00b921f671687c8800301d400045fd85b2054c49c411f873e0ee2088c3c3078e03d2012c997023e0b6c088802509ee15bc45f8909030a0aac2fe840b008a23622fec11f004a0b6c4cb88bf1212060c43e8185087a17f24e0cb57000d22fe08f82db10fa009421e835509ee15bc24d82150ba222fc5ec85b316ae008a4cbc87d087a265a43ec1110556047c16d802509ee15bc43e8a3d138206140228d14947b21f44cb4a11825e04ac04e893690fb047c43e8185008a044421d86e090fb047c21d811105b6) (ReplayFast.packedGroup 6 0x1c22110c5cd00e60cf40fa82209bff01ac0ab4cff99fe12f26fdc5ab0b5a1eaa06dc0db05691a762b4869c9beb19a45224def8296115a566cacd15f206ac572486d8e3631443f0c3a907111ca643687e08183005400880c084833504120470d8e1a1c5e38b872905d21c3a6f3c70901621f7a15ac2e105691c5e17182e10e2d18c60a486309bcb2c9464a4dd58ac2343a6e9c0a9171e03b26e8c4eb11591fb63f6870302921eea6e6c2d705552a3653c8aab019e2a326e5c1dd023935a66b4811c8abb155c2a7855d0ac628826e4c0ed0841028e13180a29b8f10ac6e645d78afe175a51ec58b0199267616c8de68c5b16d431646e989e21ba209cc2d91479002e244800a800304e40004399873226726c5c54b1b1531862d88c608e430224390419198220642071c25301c5311e2788c46837716540dd411789f2045a19ec4f10679370e0428948957b0bfc55e437d89f20df265ac56b1969139601b84e4928f0b544a34a4385ae290a3b9c4f10ee5370627c8bee9b4713dc6d14d97887a365a0f8c5b503e1161621b858491f313c447c411785ae045a6dcc2d11c31367e1308df49aa30b2c26f83ad1aa1366e1688e2a9b3306240c6816b0c0536560408948976b00dc5da4291817202f401c8b668513005406482890522248a6c9c2d505b61fca6c8c035067e0d726c7c31b0ba1362e2a985610ab2309a6c3c0b7016a11fa5e1c23b034d1a4e3498bc29b0b340c10a4d7589f2230a5d2c2e11749078e1b381e29adf14346a54d6d8af22aea4afc95f0b3535ae714844a9acb13e41298d03022d2fd60cb81b087e70ef42bc842b0b2e2fd436186c10cea19f460c80cf07e5358e1b385829aab00942634c01833a05ea5d2c25d174921762bf82e310ba300269bc3f70196026c05388ba972f10ec5cb4cf58ade33d2696c5a119f1305627c8b608bf310bc05885f918312c862b88c14925305142cd89290c612aee6d68de88d7f2e6c35f494585ae2c820b7c16f092a25120f3c1e703d62aea5bbc3e316ed34ae234829a953f1e2454f4d23811a057a690c9d3124534560cb80c704e534460e9817a8dc700e43714d0f852e0a6411d8a0c930f15ac4c34cb385e63292519c4f3146520f6168883c8d7716b412e86ba88db11b429b8cb309c1342617185509a0706240c684f918b11c6608587189a0303a4228410989d60422314c4b71955160e2c1867d0c52340a652c32f065a17ee2fd84e283c7160c65284a8809301240f1878699ff248c1b44cef80d2055a669c3950d3d331e38280b10fb533162838d4a992f021c63b4c8784760c0a631c12b006204a22f5c5eb0a76122a268c4d10f260702630c4f51b1d297616b8a5c98bf02740774c2792460db2612c4350872112a5fdc3a908391a262bc86888317004c006818a842713d40e582d30425028e6d58c2305de028c654829c975716c45d54be98a0a309a43dc50b10f52cae29d8b2a978b34240e04bb1802a004405c4b958b9a0cb25a4c5550ac60a5a5a3cac909c112ae1b384aa9643094c1964837906e283a54cc2d905a203b2547c58b1507357414b4a6b878615d41f683511ba5299627d849e90070f044014a5f88020fa252ec4f90c15296e27a81cb09bd249616a85b50ae2249214ac5610aa60a5252bc2931aba375252ac0bd11c928a654180fb1451289616c8330944700d433d4a1382d2284a4ccc4b51921244e4898998941b2f140d14913941a288c2f8891314490d265d7891f069214a41654a3388ee127a518c4f5042926d61d389b4945f10142a44a1b8bca152250bccdf17060aba506c6f500222d1c50d8a0d0c1a285a510cca303b9287621c83ec9433118c04940a5814a2e5210ec08900dd04d609a821d0c11284e1a08c62941b1d8c25c8a18922730a41b98a2090ef0e9c43b44ad896612b242bc2db00aa04ba427c06f12e6244a41bca0d06e6284a418c5a9109d01960328a1c84ff09fc42b82e11061202e13f82e505c6202a3eec7dd106d20b6590882c94571bbc0588750909f16ac2d6884e847f005c0ba823f06bd235e12a804711ad16962b785a491af094c46b4a2780760d7a46bc56d0556235a50fc56f0ae20d624fac41501e121b6058870a815302a4076484d81161a92412c825109a0b8443643f187820fc24f9c4130ea52216217888493bf2c843288b1c81f328c407c49dd887627224d1c1e503c629aa310c42d0c4110361e0840c81bf28bc06f49a1934227744cf81e1134527760f181e513bd0e6e216839a93af13e4169821093ab10cc210422385a2088a4d0c9a113ba07a44f949d3802e005413449d189f21b3a4e6c23100dd27262d785d0938f0b4c4e381c71c85271e00c80eb1c55271623b80150396099c4b6871b059a0ea40758388938713ec1ab8d6c937f072c1698b791377084c041805a937332a469584e0936f10b42f949b5883e11223aac7ed02fe1d524d8cdd907a526be0e58c228d3b13ac34e49a98ae21f124d3c35911b9236e16289311719231602a8214918715c445fc2db124922860bf8a9c90ef0d2c20d838e907f0a645d880ca907b0bcc19648158aca12f45e288148da3003c368481584760a140d045fb875e2a3a137c2e90af609bc2fd893c8dbb0ebc1d3893e84df065c137462d8b8616fc10681f08c4b172c2e6812a8c47005c00782d51c85182e2b885b3086a))) (q (q (ReplayFast.packedGroup 6 0x15ec2cb86c30d362a7436686610d82193448d800b0eaa2e940a58ba70e95246e21e859505520b6c4c280c7123635d277fc6fb197a1eda750c17f0e9926de590855b11b231141f64601819a1802380c1450e011cbe27689b68e5b16bc6ba47138e5e1cb2387c7130e1d3a3637d8ba50df10d1e1b6834707cd399e2da8e8c965716d475043f18afe0fc211fc535165505a60b4823e8eb700543ad4e23857e399a547c29f151d17ae2b485ea97f30b647114107885a041a1bec2d706f92cae2db8b2a8093090c024413580f204d211fc00f047d26fe27a89be91532fe445449b1893a1f124c2c98513611c4e0a587128e03052c3804ee188521f1a76ac5550d453b4e27c8b2099af0b7c66b438b9da63b541c54b178aca0d041ef835a83c3078426a42ff85fe01ba442c2d5025d16e651c85b910ff10a443f472f884a1cba414c8850e6516e62dc8b168523027414845778af615dc414480b85ae13e477080e284ff202c13f4efd89fe1f3a72bce570f9136de43582e11091222e153832c90bf1ce4217888a8e3f217c217871e903736dc3e24711903610bc3884efb82922e9a77cc25308613bde770820c9deb2ea4012408181020842328ced316b5080e32882029de7021410845398a7214f41e847698b5a16a43b4451998a21c6c28c83889dcf32a47734ccf8b1e333a778c24b02aa0b5c1984eef806600dc097416782ce1d3a776c3010a2a0e025c3c43b170d30ce12f8c329dd7154c2b085590abe15bc62d8d0e9dd301a44a44ee7834608bc106431986321742772c429111d06460c88006968f32a45a34ee3828a08d2770c6c704213b7e035815c9dbb163c7008b8319c504de2da81369db710cc2e84ed9801a017276bc94318d121462d6885096932d245064ed5874e3b4a0bcc17908113b4e1e184351da3372404e84209d9f01ac2264d6585ae3592766c87d1cd53b2e2b885b3078615920c8c023032100ae01583ec85f70bec0374a8384be2a0a764c25f1a9e2a0e5418a169d8f003402b8e0c9d8b311446c42b185620fa2761c89f0be53b062e5846a9d7f2e642354b818aea10945c046bf87861afa75ec3af1a953aee212895e99c7097c17e829d1aba032c157801319c53ae66ae829c9baf0bf46824bc785be341a35fc5710b661afa428c5a910a119e61698bc68b0316046eb867888e313ac2384eb7870e0b2a340c2e90d013ad60a98a24927f038449f4d5b9ab63932665c57108720fdc5a5852106320c9c0ccc199174514865a585af0d9e1b642908b9d19953ace65181da9af735ec14e48158a0e13c440a4eb18b0e3abe27c850712ca169411b8d7c91b70bcc168858f11b6352a74ec50709e225942ab85531d3a0b2246dc8db184512ee25d84c697ef15c45fb4e8d9aea15c421e82d51d1906e60dc84d49d5b10045584eab85be33620e6c955039920564b288150b4918ce34c863309a9387658f83e89be338541814c31825e00d46184223829e11246a980e9044534fe19185fa99ff1cfc13489269883289461dcc410669199e17c866696532ca43e74b8d806a0d724d8cc3b1c391a8e2af856319fd1a3e221858f1b56028c077463b89ce131a218c2f3133a10c44b0897309c510c6179899d12e61a14224855307461ba44d843b3926203bc1338b8c839b10ec0e643398106017a0d6c17f1a920914351863b03590b36283896d0396158448089b505990ad60e585a4826f10ec16a83611756002a07ecd3f1be2017a070c1bf0979026616c84370a0e13c45d585470a96111c4b282cb150a107c12b814f06721a3c0db83b30a61006e12e82b505c209c409b8313013203f4070801b086114e65b485391bd13aa60da8c469d37077410b823709c5265e23e89969afb11144aa8d7e902b08dc2d781791ca222a236ec083025516964808e9b188d12ee273850d0b1a16bc278847d067a01cc36e8b451ca20e2463b8d7d132e205400882550b4a172425d85309b9f13c423e833d0dba2d141c480171b9d3a9e16b833493270b4c4c94ea586ae336c1f64ea380c233040198a329d430b546734e9f88ee311a74ec9b505953a6e24185e89d3313d42e84e97858603c2697c3231a5d029605280ca9d2b10e41ff4987877a261a749c4a3162930d616c8c349d230b5c67a46bb877a1aea747c52b12213a365d583d29d1713d42704e8788722722741c43317552ce621a8b389a0b0b546824e7f8ade13ec5a1431585c20c5458e4e7987fe281a567cacf158d39de5638ab7159f128c567468f829e1a3a4c9c5b509ea264c5984e738aca0b140264cb385a232ca738c2cb09be08e40264e67846e1572732c37b1635396e6548d4e9cb310f41f7400181f60002729c43308720f3251dc1e11475240e016804300d2327c0b489029ca3106c1d3828a8e3b1c7407a4e4785a6070271cc43907dd38d62d9856507970f2c1e480189c63033c55a4e2d89c6114258bc72b0e6e28e465a4393872a0e5c1c98b169c57296c1d4896c9c530edc2984e278802378a609c4f5090a07242704bc585a6072c355471d978a0aba38bc3a918251c3638687170e3938961798e1f85a2070270cc17f0ebd385e2988e1381161aca707c4650a61268e4d1891292732b2c49c4e0d81ba04bc21b80f49c17072c62840c38156030c4fa83e890870e9c5e680151085381e277874e9ab72ec46ad4e0585b6) (ReplayFast.packedGroup 6 0x39c62d885630aae3884738838900da01ac0268f089cc3165400d8f4514660d5c23b85b10ade3c7c7308b1f0d713c7e2ca801b1e8a28cc15184770b6215bc78f8f409e8b006c5198cc109e611dc1078bcb0b2a0a8c62385070f1a110c30582dd057a2b962008ae49e87177c4ca4f41860a2c2440387d29e3f0f5c35c48f3901223cc03481dc9af735ec66f4a4394863ba677481dc9cc32f2c6884e498b26347259ecca91cc11de65ec8b8917ad03f602f8b7301f91cae3958f1f1c92349c3bc49979c2238ba3ccc4f308ee30a472a8b470e220ffc4f7437786ee21923c6c99509e61dc4298816d08391d1e3a3837786ce0dda3b8c525167a26523b2c3ff0ee1089611287648e3f13c44cb47118fe61e62326c93d1cd61b0441487110e3e19343c64f3f98a226540ea806d08393c6e2d88f1a9b0301546c04f1b89e611dc78d4f3d8a4a20da79dce2900dd1f562bc87d49e7325e471a4f2d8a4e3cb279acf350ac93cde62d829c9e6b05ec58f4f338d62180a798c41312013cbe2af849f07ae0ffa161c0dd0586138a4fdc447172527b64f681ab13f53cb6292809312e53cae283858d127f11f449f4ae582b62b945588a4d162a2c4455280fb094608d2794c5071d6d145e23b84f30b1a145c49f46338c662a72793c4f90bca35f2493cb5d124d3c966a38a248e7b13e439e4cad89e232b2449c5af19463a6a28ec2f90a391cee27c8069049a08dc77b44298e6e10a444943c1877a0f0439d4f2393de05c40fb4175834a05c40ba8c46812302441dc470f8a0e11dc62889950e1e0e1403483b911f11c3e645894f03a904060ad8a4d15ca2a0455881010e1e065c11a4f2191d20cc278fce4909da349c4484f1d9c2a322a78dcd1d093d321e21c8c8689070c0c4b2435d8abe120c1ae83ec8a37137c165851b19153c662c7829781960a5a78bc519067e1c6a78acb2f17e2138a789c40300b13c462008b5a881313842048483071128e64df803104251cae6f48a390e5529a64d18a689e1f1d4c1654d1d86823472786c5df0bd20b2a785c8ad0e6a24a44224c5798ae0b22784c87b09c13c1e00c83870e313ade0858eb70031321e2a4881090e711bc25342e18a2e163464384e284e3097417082708e8313bc3bd472790e61c9c0a587409e0b2dcc714476d89de1db277fc10b1d951c9e439872696d311dc0bd8b689dcb217c77f871e841f2ebc10782ca9377147c2984839975e3b9400b89ba9023055c2354807900e0ba41728838900f201c1718810869f15542a9834e99cf16cc67349bb89061dca441c4db03b5209644184ef0eed20264dd820c8fd320943f482e305ca2022439c147028a21ca77fc2e50e213b6e2d98eda911b10a4216888c8b1316242004ee586e2187c5d7806d02f11dce278877305953b8600a8435070e3722746c4f7093d39f608e821509ea28826d0c5b30b6227da5f5c49b098d232600b87f2918f04c409988c917d6231a6bcc52d08d534561f180ba9a1705540494cf19bfa001c6088be50d8d2cce59984bc932f14144cb4c7589ee11ec24f4c579aba0a4a5fac1bf192226525e5c1710c5231425d2c43916c12da6519867b0e352bde127831f03ae387a4a6c94d18ea0cc24f7c9f119e227924f5c15512e526161ac88368d532d0c354491b85f2213a474c06902b1238e4f789eb06e627b246fc8e911be0dcc47145ef940617bc502463f86e61a722f7c373140104262b481088a7f15ac2f7863f06a6122c29f8b68918b35e44ed488f8b6610dc67a487f8af2223c43f8cfd08521ce2447cee50e651f8e2dd8713136e1f8a43fc895103f33f4447481d90d61ebe67e88648e5721fc39547ab9dc21bf23d2c6f108521de23b3c3c301aa0cfc210447f98ae11fc57b474d903a207a2f5c5970d861b1434d85ea8e7b25dc462806e8b7316ec2dc472f8aae085c71184e28c03173c2e68bca89530d9c39e42a999022f6410a42738b521cba081c5a90ace368206ac3c31295034e1708e4480371f3c00d879481a3011c6408c451cf9006e254801b01a2034c2bd85970d9a1984364863901aa05145d3874e81ab1bbc1228bf5097e1c12069c0d10e9a13b437d857b0b2e1b2c30b85a9018e034c06a81031c5d03464c28595055203442ca83ff0c01034613984f70ade15ec2cb86c10c9a10e44ba80d11d1909ce2bd85970d82193436186751dfe13dc2b7857b087225d43d2825d018e09cc25f891a8953165400d89850ade13dc46987ab097e15ec2cb86c10c9a1b2432186390d86194c68a84a9048a342c5fa87ae895312a45d28766895311cc0cb836709513c0e6a38cab0a6134562bd85970d8219343d287bd04ba34523d5c43b0f5526162ca840113093c0605b80b512f13ab66a381a719561f0a6e0cdc11902281a742c43d1de9246e0cb87bc8f570b6c77a401b80361f2a32fcc2911b1006e3da891b003613ac2d4881b1c5d006e2bd85970d861a6c54e85711d0a114c21c801b1bee34c4068c1450af6165c36586170cbd006e2bd85970d861a6c5bf85a909d60f3c1a886cd0cc21b2c30b86c10c9a194c7468e2f0852006c3d58b39018e05140684e858b2a0aa40ad87011d5926de2168e2e923715ec48d89b0930b16541548600923715ec2cb86c30d362dfc1a887b50d8219342ca82a9123626140058ba51d0a1d2a4c2c43d05b613e44db491b8f6a)) (q (ReplayFast.packedGroup 6 0x395423b84f30ade2d1c387810119911c3e38889ee820302b42ca8101087e034c2798477146639545a38c29080636ac20c89950a4e27ba056c70f1466034c05684f30b6215bc5c38ba51d4611dc21c85b10ba21d1c293852f06520b2c1d38ac08e8f1ba41ba846502aa21ec298437586660bd403783b7050730a404940ad81a63314519870f185213cc2b785b1087217441938911170e2e947518cc906a212fc0dd85970d921904056877101e211ac2988d1509fa2c9c140c99b0e8d02b606984770e1e16c4519835706aa2b2c61484f30ade10e44888b87174a33241e18ecb05020a0c1ba80130ee627bc68a841f01590dd606984770e1e28cc1ab835515963b2c14083c30b6212fc279856f087224445c38cc91b922da426d8531076206ec2cb86c90c820d441ba87cc8fef0b5c10a87ef9b2a0cd2387c4f30b6215bc5c380d30e1e1e6e23b8a330b6215bc08b8d95006a33e46348da304ea09f41a0479985ee163c652470f929e034c51985950e1e0b4451984bf0f311c3e5bd84f30ade11dc5d58edb0d4e1c4432387728d4f18146d5458185b23a12069c0d30f2914e670a81d8880f1654012410189ee15bc51981e3004a04ec595870e81a70404069801b05b2165474284f70202034c00d856f0b2a253c2038117004a16bc3538538880f034c2ca810100360b641628e571b5a09ca162c4f70ade277401240d38b2a101c15184f30b6215ec08082c51aea24942cb86cd0cc21d3c3da80d30f4d0b162ca8477020200942838a3309e60b2c19f82c51b45101e080859503c70b6423b8a3309e615bc0128ce70a0e3c3a0b0c59503c504060b087c50f2a15ec2cb86c30cea058440d810114660d445be4101880e12fc0b0894f034a04042ca8dad04a6045c10581e28a730df41798c68880f058440d857b0b2e1b0c33a840714660d4429c440782c2206c13942a585be31a2139c4070f9d07ae044821482c305840808595022e038c1298c8102e2078e153890a82c31d3c3ca816103c6166c361810104e607ac080856f09d236b425f85b114662f2c3e68bd9032e27c44f483e11221078e3cd857b0b2e1b2436084bf0c8619f43f7819703c507ae3a7816103d604042cd86c30f9209ce6ee85670dfa28d41398e6b0f4e1f3c3e9826f85a20bcc74e41eb8b361b2432081011b5a2f2c751874f1b5a28cc25f84f70ade1f343ca819704de33241f08ab903d62902137c4bf0f9a1e9c13787d3146632b41a887f682c310e4080856f02c20b5c27d8cf51db6156c2d885590baa3a94532800710120aa45f282371292008c48c416182c22f7c25f81610202165427b856f08720a9c46c89210a5e11ac066876311ca1b8c2f74161897e05840808595054e195463a81a5121505862c0810109ee15bc21c8cc90b2a0a9c32a8cc110da0a946d6888d02c219443d58e6b1e461d7a446c4f70a6218a4485486d88861e341da83b7150a01f4199458182021654153865509ee1604485478d8a621d964f58f2c8b0332ac2c042a582023a8c2ca82a7097e28cc61484390ade13cc66485b10eca1e343f985250ee2119462883c30b260a923f9c53108d61fa60aa887a8f1b28cc3b284390ade13cc66484770b623cbc2c9878d0a4a11a41528c508f1b16c447c804d1a163c223b2ccad08861dc232acc29008e31140438601066919365d8838a8a2f13ec2b78cc905ae36540aa832114ca24d42b082c885c338dc44685f2854b328c45487f3066504062ca801b02020b8451983c1060a0d446b082a50b2e1b0c33a87651dca2df43f442a585c20a942ca801b020228cc1e084f308ee0a8c25f820f0c9a0f8c28b8f108c9b0c145848b110b330d9c13f4517803616c42798b210b2a2f2c1518a33020230a428b8c5103ea160623085308a2f149c48544b399022f6408e42a585c2006c51981010782165423b85b10ade0a9472a8b7b04d23c6c72484b30ea62652152c01b14660d54436801b08ee04044e182e10392145c2258b1f0b2a22ec1528c45140d145e2ca840100360404519859509e616c41528b21179630a4254c1f512150f462e78214878326fc01a821285c3006c1708a331caa13cc5bd83d10b2a110c79482a307810f4600d8a330036141c1e8833f13290b86080801b08ee270c4df84a905c2145a254c01b020211dc4e189bf0952160421a8a3309e615bc2ca820f05462f2c623850708862eac0ff89b515c9160621a83c308ee3d0c21080a91d9512a600d8a3306aa0f4628385e91329040625f8100857b14bc41a8ebe8277141c3c641018276165400d8a33054639844a78b7b09e60af40808eb7078300bc2ed4101803628cc2ca8e61054602ec0808e410b2e1b3433086c1164a13cc29287d30f6a16043ca42bd8276165400d8a33054639844a78b7b0ade3a0c21982dd057a0b160178e78857b3c1c33d83cb057a108212dc5270f1904ee00d8a330b2a0a8c73080bb02022dec23b856f058a39c412d864d02761662162c01b08ee39844a78a330f1a142420e87730e36149c2ca82a30176040472085970d8619d45bd8cc117960d442b785bb1ce20b144858bd7010e019432a84a907820f42738c5b11c9104066608bcb0a0e1e3422183f90201398600d84f314660d541ab8e711cc2388478fc2dd0c1539c600d8a3306ae0d5427984770ade39c473045998b32225673585ab1129) (ReplayFast.packedGroup 6 0x341c2ee84fd05be07441498955018a026c29889e907ea2e645fe80650de516062d387e31cd5079e0698477067228cc1aa83570376165c360867d09e600242ca83850a2e173c022858100260f1c5a3862f0c9203ac2108e3301d63a8c23b84f30b72314478481e70a4e14940498463149918be00480d308ee0ce4519835506ae06ec2cb83850b2a145c279858100262d1c1e380450b9e1b0433e8ea3041e192407584210bba1c5c2dc8ae48bbb2c946288a5709fa0b7c2ee862e8b73004c5a385cf03a20ae438b8955052614c4062809b0b720af2324ca330012096c48545b988c60fd403283670e651606069833908ee28cc1aa8357159606ec2cb86c90c86006468881d30326314427e84ab0f99145e2d88a3306ae13cc59084cd8802011450343a189be2fec6284385801230b21bec58f05a60bf472d8e0086730ce43e24375888616e219cc59b0d8219f41de8bbd0f990ca61e08a3286371f2452286fc856f0b8c15b868b099a1f3a114c0bd0b521c1c48741f19ca20b2a0f1c06d060d076e283838083b327b44f1412d8abe3c041d040bb8abe15646ea40ad8ca22d6c5b3833f071500f663285308013034c004812d00790026203800880eb10f400680b71b05002625f803d04a600f4069812d015a00f405d800900ea095c023859502cb1004503407589ee15bc18f83250c16259c45b80070ba2108c55d8575132d002605d803d015a0024194832300e9002605d8439007a095c02384f7067215bc0b28d8f0ab223044658009093d0596069803d017610e405681d90ade13dc66481650a2e076421c856f09ee3324127876712660a4c6b381a283b30c7c1928074817700f412980ba82cb0cbc2e6849f194e0a5205dc595017600f412b80470a5e0ffc07ec763106d02ee05d80fd007a034c056812d045222046b640bb817600f40468329015a15bc27b8edb17ae37f40118b3e817705945bd8e55017603f401e80d304ae093c5eb81a303b20c6c71f41d989ee0d4419c80ad01a615bc1978edb05ee03cc41881e3070905965bd80bb06a203f401e832518520ce405680d30ade13dc76d80f31062078c1c2812d8a4e352a07ec03d015a034c611894f1c3500f625f803c80a70984600403f8b222e0c0ec8b2f1d6601b4351403d8b2a00f42c0803d015a034c01f84fb05ae083410a805305ee352c75e833104722542029c05301fa13ec16b82150d4e0df40078c7500b6370c5c440fd89f60b5c10a856f174a3b6c2ac8a650a922522029c4fb0ade16d45d284fb05ae0854029855314ca370c5c48948807f00f405680d30b2a076c0b280fd05ee3af401f8d5b0e1e0bdc19989eb1a9503f607e84f708e903f6069803d03b613dc056812d0caa07c45908f0501fa0dd42b784391992145a300ce8d1dd618021bac4f70ade10e4664864d0ca21804031844106e911d6227892b12f9076e069803d015a15bc2ca84f7025a076c23a86491d7a1c3e38784488c9302b427b81db0ade034c23a872b025a00f42ca80fd0e1e1922395c1d9165e1f0a387c4010ca11a9e4748b5f053626ea324c401037607dc35344758b6a0b441778dab0662236c35488e916be26ea0edc4f701a600f42b785950872076c2d78eed1d0e0bdc2c78d4b064e14942358f2f05e2192461484748c933a341f685611e6d11d6660878c83b7165427b803d087215bc056812d1e0a011c0f8831908ea3cbc0ed86488d4f08a43d28aba8c9306ec2cb86c1164a13dc782804701fa118429884fd0cda2684317cd630f21076e01e80ad09ee15bc21c8cc903b60764009806d01da212c4ea85179b5a06ec11487ab1bd111d605684f7007a01d4193856f0872332423583b510960926328845080eb13dc590860b00c31754003403d807a034c2ca84f7004a3bb417b899d109d00f601e80ad01a6018427d82d7041a01d410a415985de0cda03ac15905de014c2a98a651b2a31a2030c59501a601840b2803d07f2253c03a8eed05ee163c0d181818f7238fa0b2c2d105de0cb2030c03d015a034c030825f05a20bbc6118dab167a357414e85531d1a395479081d682b3253c1be88e903b901d6056894f03b613dc03a4101979e1de2030c4f70b2a00f40698403015a0c344a781db00ea018477688f5034627ba03ac0ad061a03f4030c0bd091207dc515891314de29d453b801f02ca086403a82490c9218bc0c040539846071c27d80a305a20bbc12f856f1dce35ec79c805302b231a201ec5950d4e13dc28b80ad01a615bc24f85590aa611ec23a803d05ae08345b08217066e0cc42338530807b02b428b856f01a6127c2a9847b08ea076c05e803d001a01840228100807b145c06980ad093e158423d803d1dda0bdc0d18cce807b02f424f847908f603f47828047007a006223ac0a308e9145e2ca85170d4f0b64162451789ee395405680d30d4e0b5c10687f7022e290c28b82ef06611a9e0698cc10d4e352c61487648d4f330405d84f716f6395405680d31e0a2f5c27b856f0202076c23ac6a7199104062ca83ff02010e164cd870a83c715d449e86c30cea1caa080c1f7145626f2056c0ad01a63314225847709e6040429382cb070a2e4a080c595146604041aa80d306ae2b2c2d883c308ea078c23b80ad09e630a42008f110172004c5a389ee8203034c2ca810103c61e6a080c4bf146630a42ca80ad0806))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1431d40a3820a002418d83f3073a028c662889f1ade37743d884711bf21d62051cd6f0b1e0b4412f8cb301462cf420743f3873a04146ee831b07ea381c1f9847182fe29621f9c7490af60fca1fac2f305a23a743e78579031d0e762bc81050636381c1ce83f308861eaa1f9cde914b216b40bf874a873b16541ce8104874315dc4588de8873b0bcc273868f17420a9c41e4377888201ba19dc9bf078228e4006801116720b9c2b080ef16610b9e52d8e2b0711041608287d284b715c412d4105820a0c6c173857506ee0e743e7833b13610e7608282e706ee16c46ba87c507e61f221c2c66d1b6a2e021bbc253178e3ad219dc93d0d920b5c27c825314ba11c427e853107621f245c087c685cf0b9c37e86930f910b9e16b84f904a6038c08b820b05ce2c845f688d5119e06ac46842e7927a1b0c33a86fd197a1f1212dc5b109ea2e92082c7d306ee0c6c3a7810504b610f416c833a84b724f436185a705cd041618d83770e9e15c449e86c30d3610e408282d904b50cee2b8893d0d861a6c12dc8a104b5041618d83770e9e24f436586170d861a6c2d3833b0dfa05fc65d825106a21eac59c80af188a035c082899e86ef0ddc18d437d927a1b0c72b85a704a10dde3a7893d0d860ade277817f056d0cee66086af00be2ce42a44339837e1c7a18dc0090f950bb621e8baa85cf377412842e1887a0f0c72f42c98a562fda162c00f12990ade34d849105030d4c3e2425b97561f3a0f7c2d9111507362ca84c6825b004c07740d393a6337205dc2d919cd025616d888e801312fc0f780d3017616bc0e680950012165409682db1aea253c20182ab06fa3702107cb651aa504b627b8095041e096c096849e84b7083c2ca800905560d5c02281cd02c9083e0e681ef012a0f4c72b8dad0f6238ba0f7c0d3041e02ea0e6c0950176034c2ca800903de0b14140835506ae163c77685af0ade073456583d705c107be06980bb012a07b62ca8eed07fe07320b3c25f1d720b2205dc407012b059c12d83390b2a025405d8401078610d45ad80ad16ce0ac40f680b8812b034c0048339012a096c27b856f0b2a110c7438281056e0b74155835506ae111477684f700de25dc56582e71c520f1c50d8f1882cf166c365866909d2096c06980950b1e16bc19c80090ade165477682ed08020404276816705560df405685d51626133c578855d03ba32a423d883e82cf059c0f786f085db025419c84e901a600242b785951d0e0a041ab835518520aac50383d705cf163c2d7856f15960b862498564856f3bb42c782fd19c60aac541425b81a60254107c58f0b5e0ce42b78a3308ee0d5c1aa8acb0aca3b2c58f8f1703a6072440a4031806223ca05dce370ace166c71780bb0d8507be5228e4a82031b2c334889910ce291439a40b38d9619a444e886b148a1ce204ac7d30376165c36686610d9619a43648643012a0024080820f0202096c23d85530ac202cc069833909ee16541698ee703de08945e38d7a83df02cc080809503760ce41ab81ee8203096c2ac833909ee0024069859502022c84140c2ab0c01096e0598009012a06ec2cb86cd0cc21b2c33486c90c860ce427b849f138604040f7820f841e0c6c3d7420f90ce1cd444c8631108907be19c83550b4e165c360867d0d92190c27b80d304be0b4c40481c7003207b43f181ef1006207a0f6c43504b5040619c8351012a02cc004856f087237dc0dd85970d92190c32083771e1633f43e640b381a6002404a81bb0b2e1b3433086c90c860ce42ca81ed020202cc10782e10b0208962008b66841f165c360867d0d92190c361865306ae25e4173820f086a326c12d80d9056e0892059c5530ade165421c82811936357405942818376165c360867d0d92190c10782811cd5083e10781ee8203002404a81bb0b2e1b2432181ed0d9a198408082e105cf377473542e19c96083c3c08efb0e69040619c84f7093e0d5c00480950376165c36486430d8219f42ca843902020aac46c8b2105ba36b4735828107861d9c12d8d5d017222ec23188e4850321fc0f7425b81d61d9a107c4ed19fa1dfa0f7c8a5106622420f6c1bb103a219a05dc2e10e2502ce15580ba812b0ce451983570012165404a82ab0999025619c8a3306ae0254022859500120aac23b84f3041e02cc5cf87fe81670ce45198357008a165400482ab09e616c459080b303cf203c62840b3995212a204ac009067228cc04a8c2d0166096c0b18b2d1852242a0b1c47709e60e82059c4f31e3d025619c8a3306ae16541c28045016602540b240b3801211dc51984f304b6191c26f8ca91215025619c8a3306ae011475184ab012a074c628852713410256255833914660d5c022859501a600241c2851703ce11dc1aa81bb0b2e1b243208ea309e600645a380eb012a02cc293852510f628643b740b394660d442798c5103a20ae44aa82930a62026c5cc8280812b03ac22080950b2e1b0433e86c30c8a13cc1e78b271a0e13f411582df18a20a4c0da81d1018a026c176806f07ea1f545ad853100e20e7419d8463048601940f681ef003e16e41738609180e184c0b180b314e116e61b387228957034c0048339070a11dc519835506ae2b2c0dd85970d92190c3af85b91a22074c0c98c5109fa12ac3bf45b9808a11dc2798019168e03ac0dd85970d8219f475184f3164e) (q (ReplayFast.packedGroup 6 0x5a40d1464f8b16353220dc56f0b1e141c4b28e9f132a0bf445483a7083611222bfc57f1b8a193c67e44d9965e13644418bb28c930f0c2d98571173638221d2c3a51aa119160a587ba8b4b0f0c21a84f308ee3b2c2d28ea51595190e1ab83d706aa20622b5c56b0fb1026e2c8809a8c8331cc196463b85ae1e62317c58b0ada2d2414946179226268c0f48a728c27004c1308f188c03097c1778a8f1b550566108821502d605622f5cebd0891179e2af8563107d15ee4a882108a7b097c4b54431891614f421886a084cb163c132454b876a25f204dcdbd0136048225dc25f08fd0ce619c833c886319646e3442f838e188a207c5b11d310e1602b807484cb0bf46a7425b976a071600b8d728133096c4a3409781b6165424481c501460a94129809703de10c417c809904ca1634263426589f2094c427826502d63a6a04cc099097507160e280a302fa1f4c49e86c306ef1a6c19dca9d0f9d071624480db05661654051833b038a131a19dcd450b620b64129843b02a60d84777854b1282359437480171826072402a850b0e320ddc1c442b389120a960c480a284bb1be421787a884b7074c7214251854e251206dc48901b5080e60d8de50d3107c60e58106838b13c4039833d0a0a06240e581c503e635c46ec829b18d2184c18540db81b607c42f540db83e21ed400d87950af6035c2cb86c30ca6036c03981b5163a1e9c5f4818881b71e542bd85970d861a6c06b817d0f9a0cec2378e07091e1b0c32986c10f2a0d4c3e289a9087237dc3d380db080a1a042f341f183e237743ca857b01ae05f411f85970d861a6c3298251153a1d3c3e7820309ea01cc19e850504a62fa40da8d711bb21e9c12e829b054a0aca101c1f11bba035c0be823f0f2a15ec2cb86c304a21d3c16b869b153a1f3c3608b250ca61f34237848f04a6080c3e98cad0d622f1435587a7036a071412e82b305be3b5a101c4f504a61f241a983850f8a29743e341f18406035c12d86c303e2206c5ac87c484b7165449e87d3012e0622101c7950af6035c0be859509d6381c3e7825b0f9a01cc5f48097036a1e9c3e982030b2d096e5e0846f09d61f3c703825b0f8a1b0c34d8353091d0cee06b817d1b7e1f32188c3ed006e1adc05c41f18312096c16b825314ba13e4590855b19e21a5450e414581ae05f452c41399bba37a206bc00901ae1f2a080c55f03e100c60188bee81af04040a280d70622377473587d30b1e0bf44b282728203035c05184eb020204e40a285bb0146035c19d86fd0eda1d040a4895e828b035c0a287a71bba16b4717414581ae028c2758145020304042cd41458c02028c06b862f0621035e09c84390ae2002406b81450c2e18ec3e787d30b52103a31dcdf7113d185e0a280d70c76185a0a2c0d7062205140ed87d2828b035c0a286178f4e1f4c2d6840f88860dd63d58e2e828b190418840d78272028c1ba863b1cd61bf43da893d0d96185c3d587cf081e02bc0a280d686eb04e405186fd0c020cec3da874f127a1b343308145174d04e609c83750dfa1f3c3e485a909d626da1bac37502720c44051862f8dfa1ed43e987c90b1e052466b896486eb04e44408311014624f473586cd09de1984317893d0d9a198437e87b50f9218c43d341398b2a190c09c837510bd04e609c87c50f9e16a42758cb48c8704e440d8e6b0c7713ac3e7413990360c4431d864504be190c10989bf166225ac5bc8139001a110407746458c821f143d385ad19691906277874f0a421f4a31dc311014639ac49e84ef0d9a1984300862f84be1ed43a7896b177e2de2300c0a30dfa1ed449487a683b70bf40ed45218a0e3bb42904311862218bc051801b103637743d587950af6165c36086cd0cc2180422187d28c031a0417287a71c8a0cec3a743118c5e028c00d863b0f2a15ec2cb86c30d9a1984320864316f2090c29386010621190e3a78e0708e1190632980a301b6110c2f5463b8fa618bc49e86c1164a355c3ca462f81461ed2309c4f100e605c47954609836a1fc2300c2df0cf117ae3da87950f921bf42bd85970a6f37d436545358ace17ac29b853514c5179e3e984430f8d036e3da87950dfa1e9c06d87c68bbb0d4c4c445b98eee10bc3784333972a383c199437f87d20ac41bf83e68b4b0f0c770458182ee1cba2aec4350ecd035621a80d482c330140b044818b5e2fda029c48100a5148627c8d7c8a2f300c6e944cf884e20aa111c3af044513362b6852089570e9c6ad44a98a0a373a248c9171ce5103e21a8a6a87eb144c5fc43f384a6202a1d0c30d1dc50e7617b8cce8637236c6d5418f85b63b1a0b0c2311a5d04e604189cc820b334409740a3820a028c18d8105014616540b084f904a604e448d81ee82c304140b080a30a260b642ca83a112e505860b0800901460e741e9818f1062227c43e8e2e831f041400480a302c20e740c782d90b2a111c54283a19726053c1538334831f16540f784e709c615cc4fd83a1031e1f3a1d0c89f1bd60e821cec16100120414051859501320e7417984ba873b13c404c82d903de138c74e85531e1a23242d24161820a028c0b0831b85ee352c75e8bf882c30414051859502a60b6422282a70bcd028e0518105022e058417b8ebd1dda254463441618146094c08b820b01c605c40b04097863627ac04b431b84a613e46ec8e29076a) (ReplayFast.packedGroup 6 0x14940938679069500862628945004a17bc105834d0fba2c0c5518adb160e2c145258af31556008410d8cd2870b126c047882f0bdd0d460b18495093609a417384c5004a12fc5d784f718561b1c1a88bd1166a2d5c1c4806d07523c2462980370bde14c464c899b11c61c540cb874486a3058c615849b097e2ebc2628351054617bc61588d904d2131401286c709ee15bc2978525073e0ee44c58bc518a2330c5b88b4086a309a4262802509ee259c1f9825305ae31a42d884db1ae214c473f829a82c709a4262802509ee00242ea8a33083a01ac5eb894902c60f0408b82a306971f744ff416389ee17545198269098a009420e806b17ae058c03685b10ade0d2c26c800f0026253c06482a701720d441f08a0686a3242c12c892111c90d2e27b85d5146609a4262841d00d62f5c19f82e706960d5c1538e78869701ac0368d9b1b4d0b9e2628025097e13dc2b7834b0baa11dc519841d067e058c03682e71646164c248434b892a0d2c17380151a490d3616984f71c16072c293821085cf2d5c17380f086971e24077400195f22c245788a4d1562000455242af9c420aba134c2691d3e0d2c24d84770a0e0bb44b28587074e163c2ab856f069a32b41a882a3070a1c5c14d826f18d2322a1c2c5af08ba110c60a8bd10bd10d4665689650b0e0d442308a0686a3112411285da869b07cc646878917a215042f48d25088619cc1a6434b84d211dc28382ed12ca161c74f858f074e13dc2b7849f001210744f9841f08860d2c5c9834d854605921a5c9650b0e139c2c781a9195a1c5c14d83b9010a242c15181a903de31a466481d51caa0d2c1f189ee8697266c38442ed89ee0a5c24f8bcf17b214c214bc127099614c2134c4e70b5e13dc2b78e4d002e005419f834d0696127c26283a71c76212c20f8413088637dc5d4820916c625dc1348eed193e1872134c4e70b5e350413480c900360a8c2b288211c0a177c2988127053628b44f489d904da28a211ac23d096e0bc20cfcc45151a3214022419d825e04ac04e8cbe81371d540a580759d421eea029c2350742051c438403f80ea08842c8803e806b00ec01a8bee807f122401f80530ece028a029c0530b2a0aac04d82db09f210f42b883611bee3b6c46c83850089026e03a803f06a206742d9809a833b166c361869b16fe1b2c334887d10ce37bc44c409b8ae2014c27c88be807f014c16d84f9007e10f42b8852307d9014e029817f0e9d014e03a8489113e2ca201fc075087a12242ca80b5033a170c16d82d505b2046c0c482ab05da31144f08595055631142448ea1007e1d540a589d8807f3a841108489031215c401f8053188a1654155809b052e158c1f381810442067c39283c588c217ba04dcc45044215c416f8a0707b217dc12183c50aca12c404d43c5891206241108285121506760ce82ed80ea08842ca848905da0aac1e283e3140d0f1605b804485db02dc25e85110a1e0bb20cec075044210f4244859508160f9c2ad819d014635d40c4419d887a0f9c1e2855b016e15c415585e7033a204a205c0b700ea088425d859509120f6425e82ab1d8a15c46cf8c45031a10f436c840b033e1c942f7440b8ae216541558ec5188a19ac205852b121512f605b80a3031207140c68d871bb2067459944bb8ae201d411080b7016a0f6425d84890b2a144428782ed097912ee2da84ba897b0aac28684bd1716316c25b8292897b143c288806e85db028c0c4883b1ac9088604b801a80eb01d42b881cf85aa0bb203ac0750b6235d42c8833880eb025c23e8505067a01cc27885b10ae212242ca8171097a0a8c2eb8075016e0f8c0228221039e328c0df858912aa17ba110c0b7008a13c4282807302e2175c15185b109120634304866a80eb13c4282807302e2175c04b859509120a8c19e843d07da1fac3688d91067e323c33d802f0c5610740368075039605b4485407580e601d411081d48c570cf428285b100e605c427885d7087a0fb43f586d10cf600bc6478595054605c471386099642364c48545d78aaa24fa25ec43d1bc62d1425e855505620f9c3688d9689b3136479f45418c12175c36b85410a0e14146aa45418c12175c36b816b0c5610dc0c480251dea364c65685410d6518ae30485d70c560622304c6d702d606242b784f7004a12544698bd11766110c2f445d787a611622a0c069191615040748b508a8301a464582d512c6021404785250256037421b80371a7226545e88b3488db2cc42b08a5a88571504304846c877b10ac1de85d70d061b9437586750cd239b460c47718356280c5ec8af48ecf1b44636476580d20c0a3a3c58f08a11d0672e8b5c8e67183c14d472f89f207aa395c1711a8e0472391ccdd071107ae64081eb008d1c7e02387198116319a38bc06911f507a65278ad303d22bf2389c23117451c3e5e18cab17451bce0cb80c714a104fe1b7836d00d604fa35bc36d16211abe200815b0e4e2ac2355c263171d1a9e2c782f70301179e2aa85e68a3f136c28f46a394fe29ec1b98a7c8057010c5eb802a8d2725ec5f382108d1f05341b78c9110a91a2e35a8ac917451a064a882148cdf13ec65481a3194e01a477b41c199521ad40e046418c820cba23dc4fb08f6060c24f466d8abe270c58f4655976219ba040c0811ded190e2c785af0ade124c321465182da11420b4c4f7194e))) (q (q (ReplayFast.packedGroup 6 0x2c34434830f160a31dc57784d3032e1e82000c4bf047606a40d2800f002605cc64e871d00010e1627e833389ee195c298431d86ce283a15ec4fd09ee14c432b823d9dda25520ecc5b312ce0642019c46508c600cc24d882f097e03f2019c4c5006506fe2be84d6837b090c010856f08a205b46fb83990afe2012030c479093d00ce0198c4d00c103fe4d289cf01fe26ca030c033011a011c0de4033806606fc01084f70ade0c841938edb08be01844e541bf89ee383c0198155008e06fc11e890a837f00cc01084bf120a27ac2d784f70ade14c41998467063900ce27b8e0f097e00cc289851512de055c1558087037b118c5034033804213dc0128f0502ad00860de81d9004200cc5cd84c5005a00dc00683ff01960162019c465037d008623b81bd03b200ec2628021097e00b400886e906de0e244ca852500661fa407d403388ee06f40ec801100421ba41c489950a4a00b40198384837f13dc23b81bd03b213140168021097e1ba41b785310fd206fa0ecc1bd08ee13dc24f802f098a008425f80090ffa003c5a386e906de07620dec045098a06f474a81bd098a008425f84770dd20dbc2b78bab08c2118c15e841d05ae06fa20ec02109ee131465680250a623a8c1c2c09310f50af615e84c5004212fc00487fd08ee1ba41b78b9e85e313141ff42bd898a008425f80090ffa11dc27b849f037a118447c86e906de16c42b783ff07ae0bc40ecc36703b106fe24d80fa837b06f422f81bd098a008427b84650fe61b4a0dec021097e06f4235852518a232a41db84770dd213dc0378cc3037e126c4f741bf88ee314c24f41bd837a131436941bd8866173c01084770dd20cc40de850708a106f623b86e909ee31447148c76804300840de83a7172500860de81bf08ee13dc01084c5097e149c4dc82bd0012127c3fe82ab009e0d9c3b88ace857b149c628838518a500860de802109ee131423b852712da05b420e8433057a394475283fe8043003c0de856f0b12149c3888c5103ea008474184450839162623b84f7093e0e143884021897e1314006800f037a11dc27b88350ade288c1ab81690a4e1c4462881f51d061a4c30e8020883b11dc27b8389083a36941c2849e8af705b4374456b8a4a0e5a2a7cc1f0f0114de70c87fa8a471d540a48074851b0a3450642ff89f203a421b8df71c06153c46b8447182e0bfc35e8d810a61136e0588796897b04ac6318c70833b32040ce401988ee296c0c18185138a0e1c00c44ad89fa18ca20fc5370b35102e0cb804e873322f443c885d10b10e5e5f98a0883d718340f5439585fa059a1c7c25309f20b5c17b8ebd0b1e3bb46628c69081615ea10fc437097900160d3858d000908666638a8084170ebc2f28792826b1194359413384160d840144131883e349400a85e8814310e41ac404f809e27a2038c0bd017202841f3404f808e007e00f899915ce148c5718397003e01c40358369002a00444f48b4d011201fc0658aa915b228fc544804f043e04cc617401f8a462b8c03889e915be022403f8087072a0dcc56c8a3f15522b740278c39003e2b9c10f8131189d007e0448ad90a462b8c1ca8087155201fc51f804f0bfe04d456d86070c32198c038801f15c20e642028d3d08a62d3a00fc08915b2021c554807f147e04d456d895912b60cfc10c8ad7003e15aa10cc4db1c4621dc2568502803f007c31e806b0432312c34f84c91542107c1c7404f809e15ae3068ab68a47022c4f44131826204cc5508d5d151114462c3830309c5143e5e8878907991366329878e897b03a44c944bb854e1902258cc771aa638b2248c8c71195113616d8baa88332eac4fb85d088173bb475e8e9b1e2a05ac6348951022d043e1e98c69021e31f2201c15308760b6408b8eef1ac90f0624d8358874315a42b543518c2e29a214ac00f1229074e202844a83a30f4c0e0c1d3184607446d584f10382136c6628d3317263cea0e9c3a703830bbc14a81c10a1221ec5c9899c83830b4461181d304be0cf40e082ef074213c4165855306a10a561688c2303a6097c19e81c105de0f042a9835105290f061688c23135e0ea40c484f103a20bbc30082cb0a120f043058b9300de0cc404380bd0146012c6f389ac878333142a485091846074403743a9998a13c461181d103a6097c4d78dab05de0b4430085b108ee272c01283a9067a0b2c0e085090a4e0cc403787e9010e0f042268435080627ba1e0cbd1030e1e2401b803b0c3e03bc59c84031e790ea62d882d1139636ac20c89af0c4d0e8617782d104be315a025c04b0eb9008e00880170b6a16c42d783a10752001c011830517ca0cdc31681c517a2170c2e084c51dea0fca1d4c5b30b62004400a801716d619ec4c588de874316bc2da804300d62f8c6d0439f838e0f4a194c3bb06510e3660e8d0886a30b441a6c25f167a059a173c2fd09c5058e1db809281f70aac2f74021898a12fc5d78163093600845e88b35071201ac61582a70bdd008626282a70042058c24d826905ce131401284bf175e251400d835118561b1c1a689ff0e1a17bc50389a5073e34ac4ec80fb139d0e1629381f318a10d460108945003616c42628269004a12fc2b7806900d60e2400a834b13a6164c66e434b85a6072c478402182c6126c13482e7097e2ebc262835100d60e241c68da504aa0a9c4a283850042) (ReplayFast.packedGroup 6 0xc8419581710baa1c3c2038a0b05d3268417444338c1a20da1a8c8370866173c2e580bd176e192c023804517be07ac034800f066215240d382f3170a185c37983510ec1185e26d8cc7032e031c54544cd81fe0c9c26646099aee0072303c56d0b5e161c613460189860692088cc81187a044409545ff976e03340a985fd19020162062c0c7018a00744f28aa70d4a033c2fd422d97e208b451245fb8312294c53780c7003917a65698ad106e62b5207dc0fb0311175e02c832b13dd17560d48d431786387a26dc4db0ded0ba63a4874b05d21d7a233c49908cd170e1938b3e8b2730a462283ee8b1311f425a8b45059515365e18f248a07320461582148a0334d448f8dd888d308540168d9888cb0b5c4e842418ada305422f8cf8824b2f0c6a3832c81ff03fc16380c7147a2a5207fcbb70f2903ee640802d1ac902b65db84c304a6045c1208c8113dd023662485fa807b17342e188c305ae056c231803d0b9a170c46182d719de056c2b8808d015a38e445d85550ac60f1c07d8c87024a032c50980ff1e4e345a07fc2d70542281a07dc2d711ed02b601e85cd0b86230c16b815b00021a52046c5cd0b86230c16980ac807b17342e188c305a60b5c28180ff007a02346dd815b07ee37fc677811d03ba003c00b8b4d06d203ea046c03d01fe140c2e685c311860b5c677815b05a6173c4088071011a003c6e5403d81fe140c2e685c311860b5c677815b0b9e11a4038800f05a600f207fc5cd0b86230c16b815b08ca0b5c2e685c31186049428182d31bfe33bc280815b01ae173c07f8dcd07ee2044046811d17ba27ba07fca0707ee0f8c07f8e048a0717342e188c305ae1b6a280c06f12a202346b444d380020622107c58f05a60bf4700820f09c512764b9806f09c608c429844798be2023c02c423384661c4a233c4f9031106ce122814b036618dc5d3407180e20fba22cc2811999027e1928d78807300e45d880b91bbe124c04f442b9dda31fa075cd6f01d5107613783d2873315341cc44079a821caa1ffc57909390ece2218eb0826b023c09a40f1876603c21aec47706b90f6616c8e0c876b163c671422382a6088a1ccc55b1da90e4e16d873c870b09dc59e436b89e220e2011c5b10b66008c4e0433385c610aa187cd4501dd0b9e24d8949022d0a46306872e848335040d480e2847b0f841ac422f853e18ea0ecce9f0a8200220dec56f19ed06ee731816682e706e4658878e8033006419441698b4227e20a0cbc907ee0a42091ce65059503ae16b87990b1e0bdc1a6838e81ab1cfc6ef40a79bb60bf412f8d17014e333a03dc1c1012d017e1698c328003131400087d0807b14bc6e54021898a0092000c0010886101c2b784f700023b6c219802105ae37dc22187b50f4e344c3e940218042000422184bf00be00f42d485670376165c36186c1164a01ec2f984ed1c22153c593407b90be3284414405f801200045cd83c30042017c50e8bb10c9a02e407580d480bf126c004403d80421f3a00fc4bf06d6253c5644001897e1d8c262807b09ee0004632805f05ce1ff400f845b06ce2c6200fc00118ca00f44c78dd9097e13dc02f82e7098a06f43fe4001897e131401e802109ee11144bb80010a6225cc2ef85e51de2007c15586131592060200fc01b054632ac00f87fd0067065c4104001807a11144bb84c50b5e12fc019802109ee15bc230845d047a25545a08c1500362084151800108161ff201ec4c5007a1f4202fcc65131e14c201ec03d097e050402f8ba10245050625f803d0846008403d801b164e050445b81bb1c2237a20a0c009007a10ec6d9845d0b8200cc2b784451dda163c037878917a2394c57680931e5a0b9a01ec4f7028205a4328803d131e05a60108141003612fc004859509ee111411e8eed00de327c0b4850305ce14c20b4c7890c39050625f80090066008427b856f1992116402f85af088a2e845c38db302820edc3068092828325cc542806f1a96090202fc4bf001216540108549004a017c61581d9061e319419941238066008427b85cf08ba0cc4105853080f7107427e817305ce0e1426284f707b212fc3fe80211c7600cc3b18399088a25dc1da846b00f6128c0278ca71e0608bc321816880f713f427b84bf0ffa00cc010856f08a62c3c556839310d201ec469822d02462bba03dc07b11561cdc280814100cd0ed625f87630ffa10e422d83ff009e128c588439989fa12fc3b1841d02e60b9c1da8385098a1ff40108e3b06ce19441cc845b16210e6612189cb05a607d45778b0d09a60e6220ec38512190ffe117816887b314bc0b94385898a008427e817305ce2e841c243b5804216bc2628385897e1daa173c0211c76002417388b309960642173c00909ee15bc17382010ba22d0424d845b0012132c4bb83ab106d0b9e00484cb11660084019856f070a05b400d8747097e14bc24d878917a20db422882e701ea20dc22d89cb05ba03745da83d907990e1625f830f80122f441b684cb0a5e126c187800917a20db422d8836861f002424d852f0ade13dc26589110bdd05ce27e802109ee15bc2988e29097e0ed422e8173199223f474882bd00121164199823d150a09044aa42bd898a1f420b9c4fd09ee14c422e8461076a12fc2628e29004238ec019856f057a0a8c00d87fd070a27240a689550002013c2518af5155a)) (q (ReplayFast.packedGroup 6 0x5ae5ed8da506b605aa0ecc541153e05ae1788bdb1d3e11dc00081d904de0864746816b170a09a210cc001098a0bc40ec826f1d3e12fc5f58219195a253c38842198e2e39540ea41d98002106c28384c505463a7c25f81a9009e2f6c5d781d9058a1ff20ecc1d91d3e12fc000841b03522f6c5d785070b2a0a8c0278b11162a128c10c44718c1a30a424f44658b361b0c2b388950be511460c480d6864f0c9c29f4431875e1794227437786ee10be361859a880f111425843f580020b4c5d48271041d0fc623d8a33066d0f662d085ee8783168438f85cf03d509061bd824087533204234439f944239740ee437d985223921bdc5a100090d8e1fd8351800a31fa1a6c5a1141d0cbe2d0804e865b0a7c17b81e4864f0d4c29d85b708610c961fb8004862f00146d442e981d60e3a0e8c2e903a20c6a0f2c5870c261a2c0c0416982d227f2024c7870092079455f431595320bba17ac4f3132a104c2e842ef8b1e161c1538033806627ec1964125888e324a019c32d174216342c78587024a013c17a832f027a00cc17742f5865e04f42c6858f024a0bbc02781970f921d344af42ef8b0e16343fe87c91d761f9a174cd4b05ee3af42c782d11846070412f87a31aa63bc476e42c98002357a05bc2ab016d0ae62b78bab1d3e2f6c15c8268816f02f40ad8727016d0b167498b10821f1b1c35884bf100103ae000856f1b560ea4177810f09ee097c16885b504a631a45af86a90a6212fc07584d084e31054701424980021f22115c58b0699087e07b874f01b6078421e8571089a08820f0c7c51cae17720dcc7a70e9e087c3e341399cde04e458d414581b60b5421e857117560882063c0c704e104e606c837b08d9000e49e86c10cfa2c9c683822b07e21a244198363000503de09c80f70fa504e609c80a303be12240c441398f6a15d42cb86c1164a04e44d587a6827315d42d384ef027213bc0a280f705c23b320a2c0f706fa1f4a07bc7c909de166c36186cd0d36194c3568661028a078472b80f7007e399c3d387cd18360c543ca858f062e336416f838112ca13f40dc40f781ee1ed20f0c4ef08e105162778ddd028906e63e781e1067503de04b8d4b09fa0bdc07b8cc50f9e166c36186ad09aa06e40da8c2307ea1be207bc24902fa03dc06b424989de296421687c8845b0bd403741f984a613e448d41c989f2094c0408cf88343316410a41478ffa0506205882081f7005c27a8485039203ea088c5cb1012172c7748bee81ff33e413a8c6881f713843f084de817f1f2438081470df502de6f38a60816b09e450340ad885e0f4a04fcccd02fe28aa011cc430669001626184c5015a008c04f8c8101f6045c0028bb7019a01146228bdf0c9600342fd8ce907b2331a056cbb7013e03346408d29098a3114306864b022e0d9c2fd8e31152d008e04f802316ea011a04fc4c5000a0d640028bb7013e03340568d45126e04d402c40ad976e03fc011809f019a1c5c0d380ad13de0cac12b86090169027e5db80cd013e06240e28501106d027e5db80ad0c122792002c02301fe02fc5b38005064235aa002c4c3000a0b6421e856d1756027c00280bf18ba396405b85f5176e15346728023073e027c00280bf18ba396405b82d90bea2edc2a68ce50ab62fdc21e8111045a07e44f740bf800a30a405f849711da2fda05fcbb7017e1b4430040bf9852027c00288ed059227ba04fc005087a027c05f849b07cd02fe04f80050ab612645fb409f800a06243b38c5d0ab635d201dc03b0dbd02763aa81471a6100160118bb70ada02742e084350896385405f809f0e1e12e400281a107b6003c5a880c5808a20da05fc023013a10d407f8b65089633cc07f8c2b0ada172c2e085c30b9e2edc066833109ca016204fc09d004610d45b2809f008e27ba05ac0c5150d027e011809d086a03fc679844a813b03fc2b6809d0ab63a3c011809d078638542258bb7013e2f840d080b5052a0fba04fc023013a0f0c2258b65078e156c05f8465013d02fe05a89ef0d4a0fba05acbb7185227bc38784c10a3a1b440d0409f831231ac24d83ee813b03fc0418bb707ce0ac41f480b9013a15746308789013e164c1bf8bcb13dd027e2b68325175502761f483e7004615b45aa844b0b5e00e2041c931056236341f44023810610e404e8023028224c462f83e88047027407f80830872164c5db809f06420cac19380230d9e02d426084f3095602fc23389ee817f1c3c0d38d43142e01b412440b5810610e45db80ff013e0cac04e85930ada0dfc1e180b5099a062422889ef00da130c0d340b58642008c60a409f810610e4235809d010610e40008ccb06fe0f0c4c7409d810610e42b682d902a62e5c04e84bd017627744c7409d85b215b404184390bfe02d45e686d9172d020e041843b02a62edc07f82d901a22e5c2b685ff11da2e1c04f84bd013a24dc05f82c513dd020e5db80cd09862edc0418d29017a26f46bb84da810702f45db8083198e294c063879e810703fc04185f111da02f42b68059064e2d0c23380ff017a020c2f880590642282c1958351176e175c0b885d50e1e101c174435181fe17c405e8bb70d62021402d800f034a175a041cbb706a2320441b8c811caa25240d28083078227ba1a8c0bd176e0d4472a81a501fe30a41e085d686a303fc05e8bb708660d4438f846b0bae) (ReplayFast.packedGroup 6 0x1c9c434838d0afe211c19488aa8063131400487370002016c262800910d200c40a487c88063131400482df00620c4c32d8b250aa222ba018c0b701d60bf401880610b1e2f6c2d2875280c300c424980eb05fa163c2d780b70ade03ec03083e307be2c5c44982750966281a030c5cf006202dc075806106ae190c70e4061897e131400487fd1c0a0d9c018849301d60bf427d80b700c20db402d80010026098432180ed01be12cc05a817a81bf32a40ff81f501be27bc76f8c9681f70d5c2d784fb0ade2ea4088880907b6328a018c0eb05fa13ec05b8001098a11ec5198e8d0abe10041f383eb0b9e00c205bc001098a002402d80b681d7131402d82a309f6000425f8ead0012131425f8146816702cc2cd405b800213ec2b782d704a605940e4810f098a12fc010811f0a62016c075822d083210fc17384010caa140407d40eb89f6094c08f8531098a00044cc80eb01f70b5c0f5816a81d712fc0b284fb04a6047c2988b7308ee000401081c90ade0b5c5d5843f138603ec33685b100d2016c087849b06aa045c56589510aca31a413e8cf880b713ec129811f0a62043c075816500420b5c03585091dee085c007805b0341047e08780eb02ca008412982d7000213ec292821108f61c5c08f806b1ae23bdc4ca81dc823f000414d8cf90a4a043c0e4825305ae000427d856f05360ee46348085182209f413a81590e462652087c4c50432043c2628251041637640fe8165000208e40e5899517c6047a11cc1fd0392059401084fb0ade0b5c2e8820b1bb2086424a821108f612fc26280011c4610fc33686b88433082c6ec821102ca008400081c905ae13ec2b7849f0ab21744612843e84230594010849b1b86045a105c4c5054e13ec129816503fa12fc10582390a4a00840e482d7128a33e474b830b057e11b42688b73075a0b9c2f7882f1902045a105c2391ae2147a0fec0010392059412982d709f6038c10880211d9e1b1a0e4c09509f615bc16b85b30ba20ae439d816504a607f4071860303920fcc13481850306125425f88010796006438d830b070e24e20fec1fd097e082c0fe829705ae025452e84c519f20ae439d800101d608642848c970bb50a5e04a84fb05ae0ae452e800106420a7414f827b03d602f4789420b82ca0ae404a82d70e76082c00c830a83fb0aec67c82c51bb2025427d856f05ae16cc2e882b90e76059423b801903fa26541858297082e061449c42c585ae297426282bb19f2025415c873b043203ac15342bb85ae16cc2b78dd909f6025435442b9812a31a40b2800100810a7626282a682cb000426281d905ae0a9c14881648437086c3084297822e370c1f8426984a63ccc0714219866e30344a7410f84a613ec2d885af0b66259c0128007021e30420fbc7cf0eb213b42ca827300021f2472b842d0e0a031401241e98e5a03120ecc2e9003d061e2d588fe81330b5404c401f898a07a4776858f09ee12fc1348231003e327c3c4839d00d6076200fc0c5097e09a40fb858f0ec616bc2b7818705ee352c29288370926029400f829c830f13dc118806b030d07de640813b0b1e086478a84f70462022414b849503ee00243c1429789ee11c2134c4f70ac211c425f876304d2126c2c78f3d140e09d4271426989ee158c2d7856f097e163c7768a0d046201ac0c3825713dd08c6776806f109e3af40b642198002163c09d856f07a60c6c17e83810a2607620f4c001018a0ff20ecc4f7000207641dc849c83b3031400084c507f2061c30686d2830f01a40628001098a0fe409d894f0012075c3708029043a07dc3c1406186aa0182062c1d9098a05dc05c84f7000212fc34781e9043219245a88531030e003c20080c4830f061c016816a843313dc05c81e9098a0004004849f0abe19ac15586ae83d304ec05c8daf098a0764000821903d23304497884116c907a625f84f70d1e2fac00487fd0eba0d9c0f44219898a000420041d9898a05dc05c813b09ee00042938daf02da138c2248231086a0f0c305842105760b7466a83030cd6190c33b4177827602e42c685530b1e161c2ef84f70d1e0a8c00d82ed04d102e605c8357027600042d7856f097e13142498beb02ee15542b183c30d0a385429c8f350bd6069a0bbc4c50172124c614835506ae16bc2b781d907c205dc2c7881883b300042628a5f0172131427b84810b5e15bc1f18c290072163c0bbc2a7140d02e627b8481027615bc05c843507862ce46648ed11b4a0e2a05cc0b90002393a0b5c4011e7902e600084f705723a342b784c502ee07642aa84810f1202e40b541d98f120a5c6a58e150b5e138c10c80c916ca213c6c783dd03b10ae60bb84c50002385425f84f70b5e15bc2af85610aa6086461384e316ca010c4278009063e09a65cf87fc843316bc704417782ee131424a80090fa105de6a5800d09ee00047468cdb052e05dc06481d916a214c20ecc323063e23920bbc00109ee336c26284e30aaa05ae20083ea8277000423b8e9f02d604ec13781771d1a314c6458b9b1c2905de23b8507000204ec13782ed198a13dc0b58bdb1d3e16bc2b7835704d22e1400981770192076432385e31dfd0766191831f1b1e0f94472413b82d600040ec841b02763a7c5ed8269046e10d415c830283b305ac5ed8da51d3e11dc746857b18a62e6c1c4416b9d3e11dc0b581d91d19)))) (q (q (q (ReplayFast.packedGroup 6 0x259408b8483046e01cc2bb85970d9619a463d8cad0762395c088411781e602ec08f88a705aa045c21b80e9088e01bc0918cad128602140954123886e049436e4117817603cc4538013020a078408f80a901e6259416f8e57095215dc2cb86cb0cd21f2422a83b1195a090c2fb8862817702ec087c59b0d9619a40828e57021e0ec4088c4550f91043e00980f312ca0b7c08b8cac817702ec00c810e8177043c00984f91dda03cc088839300d602ec42782df022f090c2fb87b48223004c08782db020a044427c8eed0b361b2c3348e5701e616bc60687c9022e235c6a281c519ce1d041e6818d176a30840c7411789f20b6c1df884e82230b6c17f820e821f159c0828e570b361b0c1e9801f1d861da407b8850820b041407981ed088a10ec2218013023e141c4b284f1081230dc25881510eca38a416a86dc820b035c26981050a42000406b817d0b361b0c34d833b0f95041622180f31d5e047a079c5470aa6163c082810f01e60444075854501b6004c00087bb0f3a1eb475489de82230414000810f09e2154c62381b5020a03cc009844311de163c2a38117022237ec0918e0719061e52091c7bb0f3a277c3d6411781b61f2a087c5870b1e047c08b81050886043c4c887f902121f3a08fc0130035045e0008104821f0414000810e82230b544ee410f8b0e1f7c3ec858f0026006c08284430a8e036c21d844d104a23bc1408534820b03cc0f081050b1e004c00d85730aa61f2462380a9036a1f943ce87bb0b2e277c36587ad0cd225845228702820b163c009801b0152163c009801b0ae6165c3618687112e13c42a98507024503ae2a9855701d503ee0198a4881e7161c3e840eb92d617844b640a9803204ea031c5630152274c4a5403385e60b44019844302a6055403184e3157a2d4a031c03302a6037c0098443012a0b240aa85550aae19cc0318de7002622d421489871111018e2218c5f00c622ea019c2f305a20254019858f1a963b240b384b7070900ce06f82f305a203ac11184e3006607ba075c2f305a212ea06fc58701be00142d08cb281bf13142618005012a1d8c09a864b07b2161c002856d0b5e1b441ac87eb07ae0cb467f40b5896e352a04ac0950b1a34fc28e80b4816f128c02740498f0e012451d8a46812b02dc04a84c6816f161c4b485071a962e8c17c8c89016b250c656409580b604ea009c0b500b6004a030c5ab0919004e05a8001016a00240098061012a3c745e8851910621bfc6b64013816a076405a8009092a02d4004801309321202009c061016a002404a8789002615bc2d787410a1e32e204ac013196602d42b781d1187d004e05a8001016a04ec0308e150aae02541798db91c4a075c0098314812b15cc2cb86c3016a05dc72b858f0b1a018441880951c5d02d615280b5016e01845a84033865600ca05dc3af09c502d605a80bb029e037a05dc0bb00d6037e4b98dd881830b6408281b68177092c05a8595018102de05a82d900c2054c1528445049633a43338330816b073405a84e705e6143428e858d00c2035c25482a5181a0b5c27c82531bb23bcc0fc40b59ade0732030c061017602dc52e80b50bbe1afc06b40b588861f240308d4b012e02ec221873100c2352c04b85790b2e1b2c33480b513f611541d88cad0a62214467640b78886395c05b85790f9226342cb813d0d9631a433485e517fd030616c8c4081770b642ca89fb0176053c61d899c817727ec2238595150a01bc77681ee816f018415240b585e60b442ca82ef016a138c15381c11846097c1ca81bb038e0baa05ac2ef194902562bc85670f9e07dc27684730e921d2c35d875080c315bc0048061093202ea030c061088616541fe81c90182018404a80b70b9600242218413092a146c05a40c1812a018405e856f0b2a0c6c1538a80812b018422181c9012902e637e80b10f8902de2218061037a02dc04ac13b0452025205bc061037a110c09d80b5817a243c72b8d6c812b395c5158e890e0d018621a81bd01710066000805b057a166c3e486c10cfa006425f87cd004200c639687b5083e1bf2010ccfb0f8900660308031093612540c18185097e000427d856f0032008412f8e351c66025413e89c71c8e0d3c0f9814d016726642984095800200c400a84fb097e025424d8763089e0e8c2f74095824e132c5c48c2a80431314018801500b6006c25f87fd0936060c01082d30cde0a8c0a040198002112a00ac05b002a0eec00c8e0b138a0ad4285834a802b00542d88031000213ec2b780611d3e2f6c28381f31ae232b41dc82f516c9018601084c500c2016c12487090f821ecc40281490719018602d802104921e9c2cd86cd0cc21b0459287b500c218c43e940619a121c2a00ac4bf0062131424d8495000207ec5fa8e8b0a4a005411283f908650056018849503f63a2c29284fd1d3e12fc5fa82010dd20b4c5ea82db0b9e060c262805b093606140008389051600546ac82db05a60054079820707f2030441b882f01f2381459380b28063131425f800101d600c416d8e85004a02544a783f90b5e163c77683f50ec62d440d1806113de149c1c0856f106e281c2498b7b04ea3472030c4fb05523204484403180021f24262800901d600c4030838109fa000444d84bf0ffa016c1b385830d221c9c22b4061898a002440284bf098a00243fe805b0002) (ReplayFast.packedGroup 6 0x278c25181ae805300a404980b900760f6401483f70dea3624222828f0076118c2d088e48077111401d8233043900ee0148c810172116c231809307ee00ec22185a10c1a34a40388047008a31140248069001e1a8c06e81d7146603c206ecc81033a037416a861a80e300a42d08029190202e4231809307ee00ec0228c450d460034515807101b903c604f8104817300a41fb803c81271184014407d8926052201ec4c506b100a618b803b01722e8c2938029185200f407e811f01e21174660809300f9047e07e80b917462d2c01480050076161c2d7845f023e09dc25b8ac9044a0594654800f12620abc16e8222823f02e45d18527005230a401e89ee81fb02e45d18029185200f421d80f10a4e054403ec9ef174638f425b807c81e3066405ccb4b04f20c040148c29007a00ec2628955014224744f7407d8d16066c037402980522d2c00282a11dda130c222876312a620da014cd290c96001401d85870b5e00a459b884d01163204006807101ba14a43a18155114e0b72038c4430c0a346c44280ee805311ac2e7843b088601c4222803b00523b042c3849d188a022407c8e290bca03c2038c03b00e2131469840718bd200f636b803b8b5e00f401d807108ba05da038c03d017213146a280cb038a110c01d807d08ba047c2c385af12ae35140e28071006e38e41e680fd024d01c60c6821903d601c2093cc0f041900ee01d803d024e071437a412789821d8a01dc11f007a02e401d8836823f00f405c84430b0e16bc417802d024e11ac21c8219175902e601e860d08c202e207ec2db142102e605c8763098200f405c8445023d02e61fb84c506b20f6201ec03d088a25da01ec58702ce047401e8443080d00f60b381dd01721c641db84f90172059c01e811d04d203f205cc4630172059c0b140b987ee01a40b381dd023a110c2c385af017206ac11a40b988860114008816703ba192c6228857001a03bc1fb83cd00d2161c2d785cd03fa33a470182a1017204ea106c0bd00b1059e12585cb0b9e08340b38445050d059e12585cb0b9e10e4106825b098600145a580691e4e32a422185870b5e0a840b38235876608d2143c06f18ee39ea134c4450886161c2d78837096a162425784b917460e64711814884b7116c125425180221bd41ec424b849632041fb84c506b2130c3b1846107b1092e2d781eb088a0014125808500de00142c3842a84971b6c23541dd8b960f4201ec11d1852110c2c384450962024c22f81411852110c2c38445023a12c4049844508be110c2c384b100d216bc1d981dd046a1b4401e8cf4849305946ef40a1814211aa0f4c1e9004908e668287c6816702cc2a240d38166034a11ac0b3073d08a60598d2081ab02cc06a4039816600e2099c0b30265089e059828c844b02cc11a422381662e4210cc0b30e81085e05985e6842702cc355421181662832107c0b31829082e059825a841302cc20742078166224a101c0b3124d0806059881483ff02cc61341fd816639f20fcc0b31db507de0598ce683df02cc23f41ed81660c62078c0b301e105860598160814b02cc0524137816604da0f5c0b306c10786059828683b302cc28b41d181660a220e7c0b31a1d07360598d8e839302cc5d541c78166089a0e0c0b311510136059804c837b02cc63e41bb8166234a0dbc0b31ce906ae0598974834302cc488418581662d820c1c0b3124505ee059852c82ef02cc104416b81661b620b2c0b3068105660598b6282ab02cc5a0414f816617420a4c0b30ac904460078011090d031e64085ee812f02cc088821f01b6025c09b87a7018e1e5204bc0970f69044604b87bb0f3a031c3d680b3012e052408881cf0035052605d87fb0f3a025c3dd80bb02921b045928d56829324f44164147878610d406b86d50621025e04b87ca81cb03941094141816637da09ec9bd19020114325871f01f2003430240b5853e1a9c05a832c827726cc6948c290be21a8a095c17f0d19017e275805e824b228c54e88ac822f045c06b82fd09ce3bb40ed8c9f0769045e06b801b0176062408b82cc822309ac06d87bb022202ec228826b0036035c08b82cd01b61fb44b887ac822f141c27a85b108863b4c10081fb0a961022088cd0d04d6036c3fd40b38166044404580470165044608881170b8a14c2088c13b025602cc08b85c70ade17242b685710b8a1834640819d042a379c09281108277192c059412b825602cc09d8087022e15bc2e4856d0b8a140c15282aa827702cc2e385c90ae218340ce80d6825714940958999130104ae4c1856f0ae20dcc1ac897e816723ac2b8856d0166238450f88dd06e604ac47340b3822e171468f8461016504ae23083f8824b15c405e4123811e31da08fc1c506d1045e293856f0ada131c2a385c511ae047c49f8116823f14bc25c8bdf0ade15c447388e106e6269a08bc1170ade15b42b887770f061df41ff8780822f15bc0ef818917be23342b781df0ada012c2b880bb0a6e24f436182b70f9504460258906821f16ec64a820309ae1b9c0d5867110e5042e2d08ac481cb015402b853d04be0bec5988e2b01ca042a082c0bd158a11645364103865e2ba205dc10f0f9e041405d859b0d86395c08140bb821e02ec079c11f0032007a05dc59b0d9619a408280bb00261f243818a450f7502ee00981050176078408f80a901e6)) (q (ReplayFast.packedGroup 6 0x13c428389650126311c1658287046e104c728876502b20132049c0210b0e2594223855f01260a1c0e0876504aa025400285a11d4d024e010858712ca13c401485af1e62025c65680930d6605643b24097839a31ea049c021098a06242c38f3112ca024c28384f1005216bc6568e170d661d940f6890a812705d403fc4c3004100a6014802080f70f1c10940738f9e13e400c8531095a000a02fc4f91b09016e11682a680af01fc234405581ce1f1a001c0030ff1012e0018726807f000c3fe40318006012a012c0031bcd008600187d08037163c17e84e704be16bc1698cdf003205044988271042603ba00ac3c30f8d00262da825f0291000e00185950012009400d4009807e165400484c6801705c40d28bc30c45000e00580030f95002605480308007000c00a8030800711440048031007e02a42cd86c10cfa1f4c00180210f99000e00087c90062132400180311736314c0f3403f807e12fc04b403f80be097c2c880310672015425f80310b6213d40398505067a07ac01f80c701ad015602f826104be00c423e805500e6075438b88f880ab12fc02f803100f601cc02d833d0a0a13d42cd86c90c72164405180570412024c0c980bb018e02cc02a40c7838a07cc59a8530817710dc0ad405780620cf4282805f0b2211f413b80e080ab00c4039805b067a017c131826101ae28c402a805714462b2c1a283830772031a051c0310b361b2431c85910126064c05180b3848606c2051c05f006212fc2c8807b0016024c13b807300b6082427a83a90f9219144ec4093867a141423e80e080f70cf428284f504a637646b8829b01fd017e018859108fa16c40a48e510679016e0fd82db01ad00fe0f581f903f6035a018c01b006200646d640318b2a00c401f801b00b6017c2cd86c30ace31e42f9405f83d2395a02dc03f1bba09ca01fc001003500c6079801b80161f2a009cb390f8d002e005801b002600c401f80db01ae166c0be86c30d362a7402d886b0146219a02dc093001600c416985b5007e036c06b817d0b361b0c34d8a9d1da6297403d8dab0f8e1a5c44c403f8126002c0188013003613e40dd803f00b621ac4328b2705c213fc02f40318036024c005803100b61ed202fc8610007000c3e3405b80b635d2018c0930016006c3da8a5d0f4e1f1c2cd86c30d0e1bf43d58aea8027006c00987b48037024c186801b0166017c00d80310126002c396857901b6035c290817d0cfe2112059c00b09121cb408b401b8062006c049800b109213e42da82d31642024c244800b113a087c12f85790b2e1b0c343869b0d8a1b3405987c705c2035c39c817d020e072c09240b38016159c09c8dd1030d00c600d830d0126002c05987d300621f22059c093001602cc2d6801b0f9e1f4c27584430e5a0dd2059c01b00be024c00587d30a421cb406d405f8036024c005859b0d9619a43e987c9148a1cb437e401b927a1b045928d090f4e024c00585b505a63b4c0598d070126002c186801b017624f436586690d822c9436186ad0d0e1a6c16f8ce101b2039454e805f02fa035c01f80e90f8e37b420640e59132168c3e38a4515361cd205dc00b0ba6341c16f8d3319c102ce049800b028a028e5e3853c8127002c0498221043e02cc06d409381ca166c361869b012605f454e80bb001603dc05187d281ef02cc3e740a38b361b0c051809302fa1a6c54e80e50f6a002c27c86c1164a194c3e780f70f4e0ccc140848e81ef002c27c848905a6097c59881f9061d039605187b501761f4c04987c501ca024c0be859b0d861a6c54e800b09f21b3407b825f0f921f3c0f886fc81ef166c36686610f921e9c31886fc81cb05f442d800b05b6166c361869b153a077c156825f0f9e133c0dc4093812602ec3e380fd01ca1f4c3d380a31a261ed2072c4eb0016035c16d859b0176097c07288ad099e221a049c00b01ae0b6c04940a380160b5c2cd86c30cea1a6c051817d06ee07242118281091e2cec3e2400b8566002a030c55b042d002e0938105001603dc05d803f00c2163c2cd86c10cfa10bc35686530f9a1d3c3e781730a862ef2005c00b0f4d03de08f80f70e9d047e030800b020a110c2c78200820b002c3da87a70fa60b8c08240618912025a005c00b043e03dc03087c91cae109421687c70de2375c1704061801603dc3bd80610eda052c4af40618016087c2cd86c301ee159c73585f314b216ac0be87c701ae375c682878b1d561dd2005c06105aa10ec0e4800a80c3122408b811f00c212240a340618f8e04ec2cd86c30ace1bbc70380608277047c2778489028e1eac232411f827613bc06b817d0b361b0c11f8567023d04ee06b817d047e12242dc813b0bf21bc209dc8251c5d049e2448450823f206c2f94105927a1b343308e450e9d040e13588071b6d03f605d88ef08c90306624868080f30d9c3b1810280b701e42df82d904a60854640805a80f3016c2e085b30b6a20bc64080c080b7236402d8c09000d016e2e085b30b6a0c84060831f092201e2011c05b004501e646a8055104e17b2011c2d90876008c068840306f603f2011c43b05b2034420180fd00aa054c0ef830d054e094c75a8023045a0e4410788cb118e23544688079043503f621d8c3511b208140c240f199d61f1a06ec2d9039102e6179803318d1024e27c81f680e316844f7403b93ce) (ReplayFast.packedGroup 6 0xa426283cf1cae0c9c3e5400b80420064014800b0f6a3be4117802a8017002c05a87b4801713140c48587003201fc014802b001610741e98e67114e01d428383590ec6012c3de4019809a006c00f801900fe00a401f84c7054603143b183f915850136026801b00fe1314387879d0fea065c03c404d8036007c00c807f0f6a1f343ca81ad0e9d012e73b85a1006631bc2f4403393c216844f2401f803600ac00c80290b5e09bc1798db9003e00cc67485270a56068427184150aae04b457b401f803603ec015401b803201fc00f801b016a131a00dc04d0b5e015c1118019003e01fc16e84c704be0bf402b85250036006400f8eed0b1e01fc01485af0ec6012c2d08265142e24c4108405780361f3c2d7802900fe163c00c801f00360e0417e8d4b00b2227c16f806f0b5201cc03a8d3100ae148c29983130eae1eb426c865c80e716a40c4815b0fda24ec2de886f0b521fb465b406f8b5216bc014807f0b1e006400f801b07020bf46a58059113e0b7c2b480571b39016672b86ff00f6024202bc75500ea1884698404d8b96006400f8eed0b1e01fc01485af0ec601340c484c70b42015c6a5806f00b2111c2088359042201cc040852f1c26242a040c53101120f62039c02904b21efa02cc02900b101be2e58029086a01665b2823080af0064026807f003e131c2d085e503c9013603f87630036006400f8029009a1494025c189098e00140ad804b185223d40228c450bd2003c00681111a620bac05380ed01f1012e0c4804b13b5013621185cb0036006400f8eed0052352c026843516a22d946f9404d8742015c02687ce80af02f40ad87ed199a299a026c5a909d604243db8e690fad012e04e89e480370064776858f09e2141c0ed8cc502f20b740e484130401006603f85af09f2006c025814f009a053427c801b0a0e015c03785af0096053c0268101005225945a881db00320164768807309ba0a140a44073803601bc0ed805700b213e42d7804b029e00640fd804d005225945a88e130a5e3b4426e814904ea242a02cc4f90b5e012c0a7801b00ae2594037804d074600a414d8e130a0e01641658e510292078413a88e480b313e42d7804b029e006400d806f009a00a402b8b5107460a6c77687431c26076c03f855f0ac213746e48421001a24cc1ae821100520a6478985a108f1006600d806f09f216bc025814f009a00a402b89651dda1d0c04283a30536384c2978507003201fc623811d1202327c098816f13360164263404d8a0e13e46568d7f03ea0e9c480404b803601bc0ed805713ea173c77689650a0e006427c807f005216bc0258447009a022c2088d7f1c2e0a6c042814d1462327c2638d450416266c02cc705072e168413d80588097006c0378cc51dda141c27c807f00522d94224884f02ba0eac4dc8073007e012c1558ab3016e2ab2039c01b00de3bb427c802916ca213c662815d17be02fc462406f803600a4166802a80af163c075802a8037006c2c380208037006c01588a702820b4c00c84f90052025c21f8447017201cc04084e30a4e10540378cdf00ae099c06482a114a9020600d802b028200a404b843f088e229c169801909f201fc010806f12ee015c3b183590152111c4bb88a700de0504169801909f201fc2d7808513ae085420882bf038a080a039c01b005605040148097087e111c03f88a705a6006427c808d010201cc01080c10246325c0e28a270ec60f644c2407389f2006c01582d3028200a404b843f088e023404081b50172229c00c807f09c614945a98b6d00ae08540be81c5144e01cc1b88094812f006c01582d309f200a43058685005213e400d802b05a6182c04b8b5100fe1d8c0a08019017609540598047014502ee00d8097005213e401582d30c162d44298801902820ea403f8763012a02ce11e8c7e812f006404b401b8032006c04bc07f098d006e3e7801b00fe1d8c014838f02b600643e480bf012e0d9c2d487bd0fea1c142b484eb085a18fc1cd4097955a168455a409380521f22048c435078612ac6e4408b888e3bb4037404d888e25da015c04d005600842c380291be23a02026c021019a00ac014804d0891018e5bb837c809b00142d0807f0ec613140358047074617bc5bb80df11c900ae010858706a200842238093174600ac5c98c7a8057022c03f80210b42018c0498ba30b0e01340488763088e131401485af078610d421081d90eb6025c3b286b302be127401585ef0b9a03544978e0c812f0b6406f83348127008402680910b0e111c262807f0b5e145404583c3086a108403781d90a4a149c1118585021a045414140918b0e16bc0698e4c811700a41fd40638042161c03f85af012e018c114891e80c7025c014806309f2024c0108447098a1acc1ac80910e2e022c042860302b214441fd8f3c812f018c010858700fe16bc05980bb012d018e02680210b0e131403f872d078610d40ec8c9b00c63b2a05dc2290c3d025e01084c506b202cc04b860d012902ce27c80211bb214c41268510815302542984097804213141ac8093012e3204051c3d9106d025e0718021023a09342938510812701340108587098a01fc10385811d360f241e18607001e024c5d1835f0a4a011404ac3d91e79024e02680210b0e00a478a8e9b0386024c21885108127001406f8d2c809b00842c384470b5e))) (q (q (ReplayFast.packedGroup 6 0x1a4035802707260dc4015801d158e0dcc562402d80ae3204016818909960b6c68140138002004c0218047007e01ac496404380fe006c00980010102010c14a8bb107c606941b685ef007615ac029404380020204472402b809e006c015826d01720dcc548401380020fec00d400180fe010c009801b00de00040148a5513fe009c0454013803601bc000801309b6331c2058c810352240c3908049023a28aa009c01b00de000405e8013003601bc00080bd008629e4014802701162392021c01b00de000405e8029008626cc009801a80871ca426d82e5012a02c404c402b96060dcc5824001887600a4015864b008e034401382d50002067a015c02b008606ec00d806f092e0d62021c02b003601cc02085ef0086118c01480f107560462039c02b0a5206ea015c01b08c200ac03f802901222f4c50180d713fd00ae00d80410056236405182290de9010e00d806f1b12010c37a802a80871b8c00d402f93fe0e5c059401b80fe015c039809f0086006c29289990c5201045888a0706e62c2c5eb802f010e063456640438a5e0104503808917b2010c585801106e61ada00dca07162a02bc64085f10a6213e4233876f09e2006a049c25f0125021e0078045010d019600b800f00c9023e02d8592810f01ac00b807f06e2015c043808f00d6002c2274001800202ec411408f876e028441b4087802e01ac1b48057011e021c368883681b7126c0e340d980fe00c2000c0010205026e000809a81af00042cc40538002014a010c169004103561a6802081a708ac01040cf8002078a064c3c1004102fe00080be818f193c01040c58c5e0082060c0011a4502ee00088068173257401040b796de008205acd37004102ce000827e80eb000403a40af96960082056c00102d9009e00080268157000430740a980022eea053c59f0041028e2ce8020813f162c010409d800221d204cc0010f6d025e00087b4812b000437d409380020c1a048c001060902360008308811700040ab40818002056a03dc5a1004101ce163802080df0fdc0104065813202b202fc35306f1009602d8015004a01c202ace3300b10106502864b188a011453f800d019601ca01dc8c5004100c602d8bd3068d007e0008dff0231006600082a0802730a462a8047008a29ec53f806b00220dcc1b88a7c800b0dc42f74001804200142d080210026006405e800507f6000400f8a7b136634a462a8a7d06e629fa00fc0210026006405e800507f6000461489b280330084009800507f60b640a9843b01a2006461a80650d9e05ec00f85ef0dc630c200fc01307561bd41478d8911c900661bd80208027008400285a10026006400f8cc10042007c002801307c2006416b803b0d9e08143f7401f803e00c201dc65f0025007e010800500260f8463082d7098a13e4129805f037a007a018c0210026001461484c500160f8c00c8325008200ea009c0210062004a00dc54f0f09004e010801b00260c9402a401b804200142d084c300322ec41b685ef064a14a4297801a8033008400285a100de2fdc2948021000a10f416c80d10b42130c00c80798ec617ba037c43d05b2019200cc021087a0b6400280190d9e1684032c0d111b1006601085bf000a0f5c2d084c30a5600c42338b950032242a02ec36d0bdd00f601e802080b710e402a803480af131401040558016074a028c0331ae900fe6228c29002500ee0c480631aba019469889e0806300142d083250c9631140238c2917be01ac65783ed125a0052015ca0106e6280a012cddf07cd008e40b8118800701ac1d24001804600ac001807900020094002809f0312333401283590502042a011c0330b5e000c03c8023145e011a011c025000a168446c4003815e054c21d82d90252008c2fe807b1d6a02040b5843b00020b6405785fd02a604a403d83351d6a01540188051104e2e74001813700de015c02d403180aa0b6405785fd0046054c21d812900ba01ac01d802300020624018403b80163402018c2d9015e17f40118153087604a403d83351d6a020402e806b01ba000444f8133001602ac5f1829f04fa09d4001803103de00fc0db8b7300750156057815308760b6409485fd0046002c0068055145e0172040c0010b7e2f3448b8843001a062c3168c0b1a7614c203dc15308760b6409480230bfa095c03d8ed9179901ee127815308760b64094880d172e2e4c02b82570002008c2fe8133125e0174006806f026e09440014079864a0082039ca93019e2aba038c015006a0fa2037c40501e9016621087c680af11043e3404d81d21f1a025c4370f8d00d621a87c6806716cc3e3402b8482008200fc00f0069006600c8bc28037002c23a40198476089a005c01f1dda00ac637800b061a008400c801f1dda00ac6d8801b098a32b444f402b8032007c7768021098a0624005830d005200ac0258cad00662e643aa814b1189012e00c801b09d200ac283801f1dda008403f8587098a06242d7852f02020844038890a805700646d6801a8033008400c872d098a0d6416d807f00520a44015876307f620da015c0190e5a00842d78b6f05b6161c262800b061a00a4292852f0d661ccc04281dd0c06017c6a289370586063a00fc021005600a400c85871cce0d8a00dc0290f92006c00c801f0e5a1f1200fc021098a1f2c3a7800b02fe06ca00dc0210126) (ReplayFast.packedGroup 5 0x5e00782d5124a003412f801300b600442da83ef025e059424b8b8c802b003c003892505aa003400f801300fe007400c846702c227ba003c08b003e001c05f803a800f0034005801300b6008c0418015002e0162001c0290026004400785b500d6046400a8c0f000e000c01c8085124a0134312401f8026023a007c00b001e007c1d18118803f00340078033006a00540098071002e0164061811302d5005e01a801500260ac41f38033013e0cfc565807d0049003e0078027003e004c00b8070803f00b4006802b003e10f4325807f0026005c01883e90abe0f1c0658119019e0ebc1d38a0b1a2e32a4167802f0c2a214c171809c805f0d9c0008b18805b0034015864b00fe003c3e4806f002e00c405a81191176033c1d783a70abe345c65482cf005a0c7445c402d80de1852015c00f004f000c3e4400f802600ac0068027005a016c2c988ed013e114c00a807107ce036c01d83a700b23354061800f00a2026c4f2402d88a6113a015c45303a5009e22980ab089d005e03f8031188a001c0044003887201bc2354001801a000c77e801309fa015c2788027031200044f280170e9605fc3d6401789fa13c401380130942097c18e84f10b6200441a481830a6202b41b840018006015c0c48efd00261284156836b00020b8c03a836715a50006250836b09fa13c401380130002282c251801713e1000e27e8efd09ea009c00984a1063a0dbc6c58002804f17c45ef853080030354000401d81a6000200dc0c9000100661c28000802f09e4000401380f60002008c09f0019001e02b8006801f125c0a7400787be016c1bf811b1bbe0d0c6f080770da230f403f80070322003c295814e800f00040538d430d6a001c0a4400f8da230f451b89ee801b00640004009800201ec41b40018016006c008807f001a002400083c4801301fc00688d906de0db46c5800f03a20022000c0110002031c01e400f800201fc00688d9013e0dbc00781fe8013000404f80130012033c00b401180fe004200bc0a50525004e0308000801f097c000806d019e0312006c001013e011c0228069001e00340d180cb0242024c149401180360fec000809f03a62ee40198015006a08440c080a900aa0b046ae81ce800303340004005809602da000c07f0002004c0088057000a005c0c481c509f2255c00e80270bde187c29840278016000438b891f0a4a02340178065128e00dc09a88e4803b015c4ab852f00b9005e000801100ae001400d890b002e030403140178002004402b8005121614bc03c4005834e06940368717002e1b440024011802600b402b800b003631540208c29008a003c00881a5008e)) (q (ReplayFast.packedGroup 3 0x1d443ed80071a910026002800d00fe025c1a980090eb211bc2be8001001e381c245400f812e1a643508b250cb2176469383d505be0b8c37782390e95002665d80078c6a04aa002c07f0f9a000c0068097000a001c16f82e30f8a0d4c34e87cf0a7a1e9a003c0030afa11bc0008097192a1b9c33884a506ca129c0ca86ed0cc219940df8313048e052c0a1806700be1f12002c0010afa025c00282e3021d0016001842302821ea412e842700660012001c009000e002c007800316e9003e0098009000e01ac0058d188013004c06c4007803e003c0038925002a005c008852900110046007800d04be00442da84970491) (ReplayFast.packedGroup 2 0x4002805700fe1fd2000c0130006025c0008245000e1f2400280570eae13e400d88ed03d61c0c66680bd0279000600387c90052128400280570ff600040048b0100421494614813f15fe2bec1b98afc8013149c5ef8a14800f000c00280570fb2002c3fd80010779001600587d3000601fc04b80050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27208 : (runProg 6 (evenMask 217) (s27208,get4 s27208 0) p27208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h79 h84 h90 h100 h102 h107 h111 h116 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4788 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u36 := (R (R (R (R (R Z5352 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have good : Claims4 f s27208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5413 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,(R (R Z6840 u4 4) u28 28),Z1113,Z1113⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3373⟩,⟨⟨(R u71 Z362 71),(R (R Z5710 u38 38) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1376,(R (R Z7133 u28 28) u44 44),Z1376,Z1376⟩,(R u121 Z2548 121),Z3719⟩,⟨⟨Z663,Z6080,Z663,Z663⟩,⟨Z1597,(R Z7729 u44 44),Z1597,Z1597⟩,Z2838,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z889 u26 26),(R Z6542 u28 28),(R Z889 u26 26),(R Z889 u26 26)⟩,(R (R Z1894 u5 5) u38 38),(R u57 Z3031 57),(R (R Z5264 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5462 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z6893,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2346,Z3458⟩,⟨⟨(R u65 Z422 65),(R (R Z5741 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7322 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2613,Z3782⟩,⟨⟨Z695,Z6216,Z695,Z695⟩,Z1638,(R u120 (R u116 Z2905 116) 120),Z4983⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6719 u4 4),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u71 Z2010 71),(R u116 Z3117 116),(R (R Z5323 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z5519,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1177,(R Z6967 u44 44),Z1177,Z1177⟩,(R u111 Z2429 111),Z3521⟩,⟨⟨(R Z491 u90 90),(R Z5956 u4 4),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1485,(R Z7518 u44 44),Z1485,Z1485⟩,(R u116 Z2694 116),Z3858⟩,⟨⟨Z761,Z6304,Z761,Z761⟩,(R u65 Z1694 65),(R u57 Z2946 57),Z5040⟩,⟨⟨(R Z1049 u5 5),(R (R Z6754 u4 4) u28 28),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u57 (R u43 Z2095 43) 57),(R u126 Z3198 126),(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5601 u38 38) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 Z1276 121),(R Z7072 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u111 Z2485 111),Z3619⟩,⟨⟨(R Z621 u5 5),(R Z6002 u4 4),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1554,(R Z7591 u28 28),Z1554,Z1554⟩,Z2767,Z3880⟩,⟨⟨Z811,Z6428,Z811,Z811⟩,(R (R Z1764 u100 100) u102 102),(R u121 Z2962 121),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨Z1077,(R (R Z6796 u4 4) u28 28),Z1077,Z1077⟩,Z2173,Z3255,(R (R Z5381 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5421,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R (R Z6847 u4 4) u28 28),Z1121,Z1121⟩,Z2313,Z3382⟩,⟨⟨(R u71 Z366 71),(R (R Z5715 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R Z7217 u28 28),Z1381,Z1381⟩,Z2560,Z3737⟩,⟨⟨Z679,Z6116,Z679,Z679⟩,⟨(R Z1604 u79 79),(R (R Z7737 u28 28) u44 44),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u120 Z2854 120),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6580,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z1919 u69 69) u102 102),(R u121 Z3046 121),Z5288⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5494,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),(R Z6907 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2358 62),Z3472⟩,⟨⟨(R u65 Z430 65),(R (R Z5746 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7413 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2637 u52 52),Z3789⟩,⟨⟨Z701,Z6244,Z701,Z701⟩,Z1646,(R u120 (R u116 Z2916 116) 120),Z4990⟩,⟨⟨(R Z969 u67 67),(R Z6732 u4 4),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u71 Z2019 71),(R u62 (R u57 Z3129 57) 62),(R (R Z5330 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5541 u38 38) u102 102),Z247,Z247⟩,⟨(R Z1206 u56 56),(R Z6988 u44 44),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u111 (R (R Z2449 u79 79) u107 107) 111),Z3547⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5968 u4 4),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1496,(R Z7525 u28 28),Z1496,Z1496⟩,Z2719,Z3862⟩,⟨⟨Z774,Z6348,Z774,Z774⟩,(R u65 Z1701 65),(R u121 Z2950 121),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z1056,(R (R Z6760 u4 4) u44 44),Z1056,Z1056⟩,(R u121 Z2126 121),(R u126 Z3206 126),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5606 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1282 u90 90),Z7083,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2498,Z3658⟩,⟨⟨Z635,(R Z6012 u4 4),Z635,Z635⟩,⟨Z1566,(R Z7614 u44 44),Z1566,Z1566⟩,Z2772,Z3884⟩,⟨⟨(R u65 Z840 65),(R Z6456 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u62 (R u57 Z2970 57) 62),Z5231⟩,⟨⟨Z1088,(R (R Z6808 u4 4) u28 28),Z1088,Z1088⟩,Z2185,Z3318,(R (R Z5393 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5432 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,(R (R Z6870 u4 4) u44 44),Z1126,Z1126⟩,(R u111 Z2322 111),Z3388⟩,⟨⟨(R u71 Z370 71),(R (R Z5728 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1387,(R Z7250 u28 28),Z1387,Z1387⟩,(R Z2586 u52 52),Z3758⟩,⟨⟨Z683,Z6172,Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7750 u28 28) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 Z2858 120),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6652,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1977,(R u121 Z3059 121),Z5306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5502,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R Z6928 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2370 u38 38),Z3500⟩,⟨⟨(R u12 Z453 12),Z5824,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,(R (R Z7449 u28 28) u44 44),Z1461,Z1461⟩,(R u116 Z2643 116),Z3820⟩,⟨⟨(R u7 Z707 7),Z6260,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1656 u128 128),(R (R u120 Z2928 120) u128 128),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R Z6737 u4 4),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,Z2030,(R u126 (R u121 Z3155 121) 126),(R (R Z5336 u26 26) u90 90)⟩⟩,⟨⟨⟨Z284,Z5573,Z284,Z284⟩,⟨Z1222,Z7040,Z1222,Z1222⟩,(R u111 (R (R Z2453 u79 79) u107 107) 111),Z3589⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5980 u4 4),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1530 126),(R Z7542 u44 44),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2731,Z3868⟩,⟨⟨Z799,Z6380,Z799,Z799⟩,Z1712,(R u121 Z2954 121),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z1064,(R Z6770 u4 4),Z1064,Z1064⟩,(R Z2157 u44 44),(R (R u126 Z3210 126) u128 128),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z334,Z5633,Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z7097 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2512 57),Z3689⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6032,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1581,(R (R Z7648 u28 28) u44 44),Z1581,Z1581⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),Z6472,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1817 u67 67) u107 107),(R u126 (R u121 Z2997 121) 126),Z5243⟩,⟨⟨(R Z1102 u30 30),(R (R Z6814 u4 4) u44 44),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R (R u43 Z2210 43) u44 44) u47 47),Z3322,(R (R Z5399 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5441,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),Z6888,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2330,Z3441⟩,⟨⟨(R u1 Z398 1),(R (R Z5734 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z7297 u28 28),Z1391,Z1391⟩,(R u116 Z2599 116),Z3775⟩,⟨⟨Z689,Z6188,Z689,Z689⟩,⟨Z1633,(R Z7829 u44 44),Z1633,Z1633⟩,Z2865,Z4966⟩,⟨⟨(R Z943 u3 3),(R Z6713 u4 4),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u7 Z1990 7),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5319 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5510 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z6942 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2386 126),Z3512⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5865,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1475,(R Z7497 u44 44),Z1475,Z1475⟩,(R u116 Z2649 116),Z3833⟩,⟨⟨(R u7 Z719 7),Z6292,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u1 Z1672 1),(R u57 Z2940 57),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨Z1032,(R Z6742 u4 4),Z1032,Z1032⟩,(R (R Z2078 u100 100) u102 102),(R u62 Z3182 62),(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5582,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1229 u84 84),Z7059,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2480 u44 44) u64 64),Z3613⟩,⟨⟨Z599,(R (R Z5992 u4 4) u28 28),Z599,Z599⟩,⟨(R u126 Z1542 126),(R Z7578 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2758,Z3876⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z6410 u28 28),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,(R (R Z1759 u100 100) u102 102),(R u121 Z2958 121),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R Z1073 u69 69),(R (R Z6783 u4 4) u28 28),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2166,(R Z3233 u64 64),(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5648,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,(R Z7128 u28 28),Z1372,Z1372⟩,(R u121 Z2541 121),Z3712⟩,⟨⟨Z653,Z6052,Z653,Z653⟩,⟨Z1588,(R (R Z7693 u28 28) u44 44),Z1588,Z1588⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6500,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),(R u57 (R u43 Z3021 43) 57),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨Z1106,(R (R Z6829 u4 4) u28 28),Z1106,Z1106⟩,(R (R Z2289 u100 100) u107 107),Z3337,(R (R Z5406 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5414 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R (R Z6841 u4 4) u28 28),Z1114,Z1114⟩,(R (R Z2294 u76 76) u100 100),Z3376⟩,⟨⟨(R u71 Z363 71),(R (R Z5711 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,(R Z7178 u28 28),Z1377,Z1377⟩,(R u121 Z2550 121),Z3722⟩,⟨⟨Z665,Z6108,Z665,Z665⟩,⟨(R Z1600 u79 79),(R Z7733 u28 28),(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R Z2848 u56 56),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z897,(R Z6550 u28 28),Z897,Z897⟩,Z1909,(R u57 (R u43 Z3032 43) 57),(R (R Z5266 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5463 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),Z6894,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2348,Z3469⟩,⟨⟨(R u65 Z424 65),(R (R Z5742 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7353 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2632,Z3783⟩,⟨⟨Z696,Z6232,Z696,Z696⟩,Z1640,(R u120 Z2907 120),Z4986⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6720 u4 4),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u111 (R u71 Z2012 71) 111),(R Z3120 u128 128),(R (R Z5326 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z5537 u38 38) u102 102),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1182,(R Z6972 u28 28),Z1182,Z1182⟩,(R u111 Z2430 111),Z3524⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5959 u4 4),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1487,(R Z7522 u28 28),Z1487,Z1487⟩,(R u120 (R u116 Z2697 116) 120),Z3859⟩,⟨⟨(R u12 Z764 12),Z6316,(R u12 Z764 12),(R u12 Z764 12)⟩,(R u65 Z1695 65),(R u57 Z2947 57),Z5047⟩,⟨⟨Z1050,(R Z6755 u4 4),Z1050,Z1050⟩,(R u121 Z2115 121),(R u126 Z3199 126),(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5602 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z7073,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u111 Z2487 111),Z3620⟩,⟨⟨(R Z625 u5 5),(R Z6004 u4 4),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1557,(R Z7592 u28 28),Z1557,Z1557⟩,Z2769,Z3881⟩,⟨⟨(R u1 Z814 1),Z6432,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u43 (R u36 Z1767 36) 43),(R u121 Z2963 121),Z5222⟩,⟨⟨Z1079,(R Z6799 u4 4),Z1079,Z1079⟩,Z2177,(R u111 Z3256 111),(R (R Z5390 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5426,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1123,(R (R Z6852 u4 4) u44 44),Z1123,Z1123⟩,(R Z2316 u47 47),Z3384⟩,⟨⟨(R u71 Z367 71),(R (R Z5716 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R Z7223 u44 44),Z1384,Z1384⟩,(R Z2581 u52 52),Z3739⟩,⟨⟨Z680,Z6120,Z680,Z680⟩,⟨(R Z1605 u79 79),(R (R Z7744 u28 28) u44 44),(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R u120 Z2855 120),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z6600,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1920 u69 69) u102 102),(R u121 Z3048 121),Z5297⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),(R Z6922 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2360 62),Z3473⟩,⟨⟨(R u65 Z431 65),(R (R Z5748 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7444 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2638 u52 52),Z3801⟩,⟨⟨Z702,Z6248,Z702,Z702⟩,Z1649,(R u120 (R u116 Z2917 116) 120),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u20 Z971 20),(R Z6733 u4 4),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u111 (R u71 Z2021 71) 111),(R u62 (R u57 Z3130 57) 62),(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5547,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1210,(R Z6992 u28 28),Z1210,Z1210⟩,(R u111 (R (R Z2450 u79 79) u107 107) 111),Z3550⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z5972 u4 4),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1497,(R Z7526 u28 28),Z1497,Z1497⟩,Z2722,Z3863⟩,⟨⟨(R u12 Z777 12),Z6356,(R u12 Z777 12),(R u12 Z777 12)⟩,(R u65 Z1703 65),(R u121 Z2951 121),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z1058,(R Z6764 u4 4),Z1058,Z1058⟩,(R u121 Z2128 121),(R u126 Z3207 126),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5607 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z7084,Z1341,Z1341⟩,(R Z2506 u128 128),Z3661⟩,⟨⟨Z644,(R (R Z6014 u4 4) u44 44),Z644,Z644⟩,⟨Z1574,(R Z7633 u28 28),Z1574,Z1574⟩,(R u62 Z2777 62),Z3885⟩,⟨⟨(R u65 Z843 65),Z6460,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1814 u67 67) u100 100),(R u62 (R u57 Z2971 57) 62),Z5233⟩,⟨⟨Z1095,(R Z6810 u4 4),Z1095,Z1095⟩,Z2186,Z3319,(R (R Z5396 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R (R Z6874 u4 4) u44 44),Z1127,Z1127⟩,(R u111 Z2323 111),Z3412⟩,⟨⟨Z386,(R (R Z5730 u38 38) u102 102),Z386,Z386⟩,⟨Z1388,(R Z7252 u28 28),Z1388,Z1388⟩,(R u116 Z2589 116),Z3760⟩,⟨⟨Z684,Z6176,Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7755 u28 28) u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 Z2859 120),Z4959⟩,⟨⟨Z917,Z6656,Z917,Z917⟩,(R u7 Z1981 7),(R Z3069 u107 107),Z5312⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5504,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R Z6936 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2377 126),Z3501⟩,⟨⟨(R Z465 u26 26),Z5828,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1469 u30 30),(R Z7452 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u116 Z2644 116),Z3823⟩,⟨⟨(R u7 Z710 7),Z6268,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1657 u128 128),(R u57 Z2937 57),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R Z6738 u4 4) u28 28),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,(R (R Z2054 u38 38) u56 56),(R u126 (R u121 Z3156 121) 126),(R (R Z5338 u26 26) u90 90)⟩⟩,⟨⟨⟨Z285,Z5577,Z285,Z285⟩,⟨(R u120 Z1223 120),(R Z7049 u44 44),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2454,Z3591⟩,⟨⟨(R (R (R u12 (R Z570 u4 4) 12) u28 28) u44 44),(R Z5984 u4 4),(R (R (R u12 (R Z570 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z570 u4 4) 12) u28 28) u44 44)⟩,⟨(R u126 Z1535 126),(R Z7548 u44 44),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2735,Z3873⟩,⟨⟨Z800,Z6400,Z800,Z800⟩,(R u36 Z1726 36),(R u121 Z2955 121),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z1067,(R Z6772 u4 4),Z1067,Z1067⟩,(R Z2159 u44 44),Z3211,(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5636,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),Z7107,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2518 57),Z3696⟩,⟨⟨(R Z650 u69 69),Z6040,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1583,(R Z7688 u28 28),Z1583,Z1583⟩,(R u126 Z2803 126),Z4932⟩,⟨⟨(R u65 Z851 65),Z6476,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u36 Z1819 36),Z3018,Z5245⟩,⟨⟨Z1103,(R Z6818 u4 4),Z1103,Z1103⟩,(R (R (R u43 Z2212 43) u44 44) u47 47),Z3323,(R (R Z5401 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5454 u38 38) u102 102),Z35,Z35⟩,⟨(R u7 Z1135 7),Z6890,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u111 Z2332 111),Z3443⟩,⟨⟨(R u65 Z415 65),(R (R Z5736 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z7298,Z1392,Z1392⟩,(R u116 Z2602 116),Z3776⟩,⟨⟨Z690,(R Z6196 u28 28),Z690,Z690⟩,Z1634,Z2866,(R (R Z4968 u38 38) u102 102)⟩,⟨⟨Z954,(R Z6715 u4 4),Z954,Z954⟩,(R u7 Z1993 7),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5511,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z6949 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2390 126),Z3515⟩,⟨⟨(R Z488 u76 76),Z5868,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1476,(R Z7502 u28 28),Z1476,Z1476⟩,Z2658,Z3835⟩,⟨⟨(R u7 Z722 7),Z6293,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u1 Z1674 1),(R u57 Z2942 57),Z5013⟩,⟨⟨(R Z1044 u5 5),(R Z6743 u4 4),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2083,(R u62 Z3191 62),(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5583,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1235,Z7061,Z1235,Z1235⟩,(R u111 Z2481 111),Z3614⟩,⟨⟨Z609,(R Z5996 u4 4),Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z7588 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2761,Z3877⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z6412 u28 28),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,(R (R Z1760 u100 100) u102 102),(R u121 Z2959 121),(R (R Z5204 u26 26) u90 90)⟩,⟨⟨(R Z1074 u69 69),(R (R Z6789 u4 4) u44 44),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2167,(R (R Z3234 u47 47) u64 64),(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5649,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,(R Z7129 u28 28),Z1373,Z1373⟩,(R u121 Z2542 121),Z3713⟩,⟨⟨Z654,Z6056,Z654,Z654⟩,⟨Z1590,(R Z7708 u44 44),Z1590,Z1590⟩,(R u126 Z2816 126),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z859,Z6512,Z859,Z859⟩,Z1871,(R u57 Z3022 57),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨Z1107,(R Z6832 u4 4),Z1107,Z1107⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3339,(R (R Z5407 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5417 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R (R Z6843 u4 4) u28 28),Z1118,Z1118⟩,Z2295,Z3378⟩,⟨⟨(R u71 Z364 71),(R (R Z5712 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,(R Z7205 u28 28),Z1378,Z1378⟩,(R u121 Z2551 121),Z3733⟩,⟨⟨Z667,Z6112,Z667,Z667⟩,⟨(R Z1602 u79 79),(R Z7734 u28 28),(R Z1602 u79 79),(R Z1602 u79 79)⟩,(R u120 Z2852 120),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z909,(R Z6568 u28 28),Z909,Z909⟩,Z1911,(R u57 (R u43 Z3034 43) 57),(R (R Z5267 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5472,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),Z6896,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2351 62),Z3470⟩,⟨⟨(R u65 Z427 65),(R (R Z5743 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z7358 u28 28) u44 44),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R Z2634 u52 52),Z3784⟩,⟨⟨Z699,Z6236,Z699,Z699⟩,Z1643,(R u120 (R u116 Z2910 116) 120),Z4987⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z6721 u4 4) u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u71 Z2016 71),Z3124,(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R Z5538 u38 38) u102 102),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1193 20),(R Z6978 u44 44),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u111 Z2435 111),Z3528⟩,⟨⟨Z493,(R Z5960 u4 4),Z493,Z493⟩,⟨Z1490,(R Z7523 u28 28),Z1490,Z1490⟩,(R u120 (R u116 Z2703 116) 120),Z3860⟩,⟨⟨(R u12 Z770 12),Z6328,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u65 Z1698 65),(R u57 Z2948 57),Z5049⟩,⟨⟨Z1053,(R Z6757 u4 4),Z1053,Z1053⟩,(R u121 Z2117 121),(R u126 Z3204 126),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5603 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),Z7075,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u111 Z2489 111),Z3654⟩,⟨⟨Z631,(R Z6008 u4 4),Z631,Z631⟩,⟨Z1560,(R (R Z7593 u28 28) u44 44),Z1560,Z1560⟩,Z2770,Z3882⟩,⟨⟨(R u1 Z817 1),Z6448,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z1771 36),(R u121 Z2964 121),(R (R Z5224 u38 38) u102 102)⟩,⟨⟨Z1082,(R (R Z6802 u4 4) u44 44),Z1082,Z1082⟩,Z2180,(R u111 Z3257 111),(R (R Z5391 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R (R Z6859 u4 4) u44 44),Z1124,Z1124⟩,(R Z2318 u47 47),Z3385⟩,⟨⟨(R u71 Z368 71),(R (R Z5725 u38 38) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1385,(R Z7248 u28 28),Z1385,Z1385⟩,(R Z2582 u52 52),Z3742⟩,⟨⟨Z681,Z6136,Z681,Z681⟩,⟨Z1606,(R Z7748 u28 28),Z1606,Z1606⟩,(R u120 Z2856 120),Z4952⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6632,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z1921 u69 69) u102 102),(R u121 Z3055 121),Z5299⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),Z6923,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2364 62),Z3475⟩,⟨⟨Z436,(R (R Z5749 u38 38) u102 102),Z436,Z436⟩,⟨Z1447,(R Z7446 u28 28),Z1447,Z1447⟩,(R u116 Z2640 116),Z3803⟩,⟨⟨Z703,Z6252,Z703,Z703⟩,(R Z1654 u128 128),(R u120 Z2920 120),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z6734 u4 4),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R u71 Z2022 71),(R u62 (R u57 Z3131 57) 62),(R (R Z5334 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z5550,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u120 Z1212 120),(R (R Z6997 u28 28) u44 44),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u111 (R Z2451 u79 79) 111),Z3572⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5974 u4 4),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1498,(R (R Z7527 u28 28) u44 44),Z1498,Z1498⟩,Z2723,Z3864⟩,⟨⟨Z782,(R Z6364 u28 28),Z782,Z782⟩,(R u65 Z1704 65),(R u121 Z2952 121),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z1060,(R Z6766 u4 4),Z1060,Z1060⟩,(R Z2131 u107 107),(R u126 Z3208 126),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5616,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z7085 u28 28),Z1358,Z1358⟩,Z2507,Z3663⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z6016 u4 4) u44 44),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1578,(R Z7639 u44 44),Z1578,Z1578⟩,(R u62 Z2781 62),Z3886⟩,⟨⟨(R u65 Z845 65),Z6464,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u126 (R u121 Z2992 121) 126),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R Z1098 u30 30),(R Z6811 u4 4),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2187,Z3320,(R (R Z5397 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5438,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R (R Z6880 u4 4) u44 44),Z1128,Z1128⟩,(R u111 Z2325 111),Z3434⟩,⟨⟨Z387,(R (R Z5731 u38 38) u102 102),Z387,Z387⟩,⟨Z1389,(R (R Z7253 u28 28) u44 44),Z1389,Z1389⟩,(R u116 Z2590 116),Z3762⟩,⟨⟨Z686,Z6180,Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z7765 u28 28) u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u120 Z2860 120),Z4964⟩,⟨⟨(R u20 Z924 20),Z6672,(R u20 Z924 20),(R u20 Z924 20)⟩,(R u7 Z1984 7),Z3071,(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z6937,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2380 126),Z3509⟩,⟨⟨Z473,Z5833,Z473,Z473⟩,⟨(R Z1470 u30 30),(R Z7470 u44 44),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2645 116),Z3824⟩,⟨⟨(R u7 Z713 7),Z6272,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1658 u128 128),(R u57 Z2938 57),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨Z1023,(R Z6739 u4 4),Z1023,Z1023⟩,(R u120 Z2064 120),(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z287,Z5579,Z287,Z287⟩,⟨(R u120 Z1224 120),Z7057,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R (R Z2475 u44 44) u47 47) u64 64),Z3610⟩,⟨⟨(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44),(R Z5988 u4 4),(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44)⟩,⟨(R u126 Z1536 126),(R Z7557 u44 44),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2741,Z3874⟩,⟨⟨Z804,Z6404,Z804,Z804⟩,Z1746,(R u121 Z2956 121),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z1070 u69 69),(R Z6774 u4 4),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2162 u44 44),Z3229,(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5643,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,(R Z7114 u44 44),Z1368,Z1368⟩,(R u121 Z2535 121),Z3708⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6044,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1584,(R Z7690 u28 28),Z1584,Z1584⟩,(R u126 Z2807 126),Z4933⟩,⟨⟨(R u65 Z853 65),Z6492,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z3019 57),Z5246⟩,⟨⟨Z1104,(R (R Z6819 u4 4) u28 28),Z1104,Z1104⟩,(R (R (R u43 Z2214 43) u44 44) u47 47),Z3326,(R (R Z5403 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5456 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R Z6891 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u111 Z2334 111),Z3446⟩,⟨⟨(R u65 Z418 65),(R (R Z5737 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z7300,Z1393,Z1393⟩,Z2605,Z3778⟩,⟨⟨Z692,Z6208,Z692,Z692⟩,Z1635,Z2869,Z4978⟩,⟨⟨Z958,(R Z6716 u4 4),Z958,Z958⟩,(R u7 Z1996 7),(R u116 Z3105 116),(R (R Z5321 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,Z5516,Z87,Z87⟩,⟨(R u71 Z1174 71),(R Z6955 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2393 126),Z3517⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5871,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1481,(R Z7508 u44 44),Z1481,Z1481⟩,Z2665,Z3840⟩,⟨⟨Z758,Z6296,Z758,Z758⟩,(R u65 Z1689 65),(R u57 Z2943 57),Z5016⟩,⟨⟨(R Z1046 u5 5),(R (R Z6744 u4 4) u44 44),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u57 (R u43 Z2086 43) 57),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5586,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u57 Z1248 57),Z7063,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u111 Z2482 111),Z3615⟩,⟨⟨Z615,(R Z5998 u4 4),Z615,Z615⟩,⟨(R Z1547 u90 90),(R Z7589 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2764,Z3878⟩,⟨⟨(R Z808 u79 79),Z6416,(R Z808 u79 79),(R Z808 u79 79)⟩,(R (R Z1761 u100 100) u102 102),(R u121 Z2960 121),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R Z1075 u69 69),(R Z6794 u4 4),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2169,(R (R Z3235 u47 47) u64 64),(R (R Z5378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5652,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1374,(R Z7130 u28 28),Z1374,Z1374⟩,(R u121 Z2544 121),Z3716⟩,⟨⟨Z656,(R Z6064 u28 28),Z656,Z656⟩,⟨Z1592,(R Z7714 u44 44),Z1592,Z1592⟩,Z2825,(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z864,Z6532,Z864,Z864⟩,Z1888,(R u57 Z3029 57),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z1108,(R (R Z6835 u4 4) u44 44),Z1108,Z1108⟩,(R (R Z2291 u76 76) u107 107),Z3341,(R (R Z5410 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5420 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R (R (R Z6844 u4 4) u28 28) u44 44),Z1119,Z1119⟩,Z2304,Z3380⟩,⟨⟨(R u71 Z365 71),(R (R Z5713 u38 38) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1379,(R Z7211 u44 44),Z1379,Z1379⟩,Z2556,Z3735⟩,⟨⟨(R Z676 u30 30),Z6114,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1603 u79 79),(R Z7736 u28 28),(R Z1603 u79 79),(R Z1603 u79 79)⟩,(R u120 Z2853 120),(R (R Z4948 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6576,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1914,(R u121 Z3045 121),Z5273⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5483,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),(R Z6897 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2354 62),Z3471⟩,⟨⟨(R u65 Z428 65),(R (R Z5745 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7407 u44 44),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2635 u52 52),Z3787⟩,⟨⟨Z700,Z6240,Z700,Z700⟩,Z1644,(R u120 (R u116 Z2911 116) 120),Z4989⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6731 u4 4),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u111 (R u71 Z2018 71) 111),(R u62 (R u57 Z3125 57) 62),(R (R (R (R Z5329 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R Z5540 u38 38) u102 102),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1199 20),(R Z6982 u28 28),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u111 Z2441 111),Z3546⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z5964 u4 4),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1495,(R Z7524 u28 28),Z1495,Z1495⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3861⟩,⟨⟨(R u12 Z771 12),Z6332,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u65 Z1700 65),(R u121 Z2949 121),Z5050⟩,⟨⟨Z1054,(R Z6759 u4 4),Z1054,Z1054⟩,(R u121 Z2119 121),(R u126 Z3205 126),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5604 u38 38) u102 102),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 Z1280 121),(R Z7078 u44 44),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2495,Z3656⟩,⟨⟨Z632,(R Z6010 u4 4),Z632,Z632⟩,⟨Z1563,(R Z7596 u28 28),Z1563,Z1563⟩,Z2771,Z3883⟩,⟨⟨(R u1 Z823 1),Z6452,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u43 (R u36 Z1773 36) 43),(R u62 (R u57 Z2966 57) 62),Z5230⟩,⟨⟨Z1086,(R Z6805 u4 4),Z1086,Z1086⟩,Z2183,(R Z3259 u128 128),(R (R Z5392 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5429,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z6865 u4 4) u44 44),Z1125,Z1125⟩,(R Z2319 u47 47),Z3386⟩,⟨⟨(R u71 Z369 71),(R (R Z5727 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,(R Z7249 u28 28),Z1386,Z1386⟩,(R Z2584 u52 52),Z3756⟩,⟨⟨Z682,(R Z6155 u44 44),Z682,Z682⟩,⟨Z1614,(R Z7749 u28 28),Z1614,Z1614⟩,(R u120 Z2857 120),Z4953⟩,⟨⟨(R Z915 u90 90),Z6636,(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z1923 u69 69),(R u121 Z3057 121),Z5305⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5499,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),Z6925,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2367 62),Z3491⟩,⟨⟨Z440,(R (R Z5752 u38 38) u102 102),Z440,Z440⟩,⟨Z1459,(R Z7448 u28 28),Z1459,Z1459⟩,(R u116 Z2642 116),Z3806⟩,⟨⟨Z704,(R Z6256 u28 28),Z704,Z704⟩,(R Z1655 u128 128),(R u120 (R u116 Z2923 116) 120),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z6736 u4 4),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,(R u111 (R u71 Z2023 71) 111),(R u126 (R u121 Z3151 121) 126),(R (R Z5335 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5562,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u120 Z1217 120),(R Z7018 u44 44),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u111 (R (R Z2452 u79 79) u107 107) 111),Z3579⟩,⟨⟨(R u12 Z547 12),(R Z5976 u4 4),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1499,(R Z7530 u28 28),Z1499,Z1499⟩,Z2729,Z3866⟩,⟨⟨Z798,Z6368,Z798,Z798⟩,Z1706,(R u121 Z2953 121),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1062,(R (R Z6769 u4 4) u28 28),Z1062,Z1062⟩,Z2136,(R u126 Z3209 126),(R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z5632,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R Z1363 u28 28),(R Z7091 u44 44),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2509 57),Z3668⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z6028 u4 4),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1580,(R Z7645 u28 28),Z1580,Z1580⟩,(R u62 Z2790 62),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),Z6468,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u126 (R u121 Z2996 121) 126),Z5242⟩,⟨⟨(R Z1100 u30 30),(R Z6813 u4 4),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2188,Z3321,(R (R Z5398 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z6887,Z1129,Z1129⟩,Z2326,Z3437⟩,⟨⟨(R u1 Z392 1),(R (R Z5732 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R Z7274 u44 44),Z1390,Z1390⟩,(R u116 Z2598 116),Z3763⟩,⟨⟨Z687,Z6184,Z687,Z687⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7822,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2862,Z4965⟩,⟨⟨(R u20 Z926 20),Z6688,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u7 Z1987 7),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z6939,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2384 126),Z3510⟩,⟨⟨Z484,Z5834,Z484,Z484⟩,⟨(R Z1471 u30 30),(R Z7491 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u116 Z2646 116),Z3830⟩,⟨⟨(R u7 Z716 7),(R Z6280 u44 44),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1666 1),(R u57 Z2939 57),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨Z1025,(R Z6741 u4 4),Z1025,Z1025⟩,(R u120 Z2076 120),(R u62 Z3181 62),(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,Z5580,Z290,Z290⟩,⟨(R u120 Z1228 120),(R Z7058 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R (R Z2477 u44 44) u47 47) u64 64),Z3611⟩,⟨⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R (R Z5990 u4 4) u28 28),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R Z7568 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2744,Z3875⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z6408,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,Z1758,(R u121 Z2957 121),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z1072 u69 69),(R (R Z6775 u4 4) u44 44),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2164,(R (R Z3232 u47 47) u64 64),(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5646,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R Z7124 u44 44),Z1369,Z1369⟩,(R u121 Z2538 121),Z3710⟩,⟨⟨Z652,Z6048,Z652,Z652⟩,⟨Z1586,(R Z7691 u28 28),Z1586,Z1586⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6496 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),(R u57 Z3020 57),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨Z1105,(R (R Z6825 u4 4) u44 44),Z1105,Z1105⟩,Z2280,Z3333,(R (R Z5404 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5457 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z6892,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u111 Z2336 111),Z3447⟩,⟨⟨(R u65 Z421 65),(R (R Z5739 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,(R Z7303 u44 44),Z1427,Z1427⟩,Z2611,Z3780⟩,⟨⟨Z693,Z6212,Z693,Z693⟩,Z1637,Z2877,(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z961,(R Z6717 u4 4),Z961,Z961⟩,(R u71 Z2007 71),(R u116 Z3106 116),(R (R Z5322 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5517,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z6961 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2396 u102 102),Z3519⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5906,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1484,(R Z7512 u28 28),Z1484,Z1484⟩,(R u120 (R u116 Z2693 116) 120),Z3854⟩,⟨⟨(R u12 Z759 12),Z6300,(R u12 Z759 12),(R u12 Z759 12)⟩,(R u65 Z1692 65),(R u57 Z2945 57),Z5037⟩,⟨⟨(R Z1047 u5 5),(R Z6752 u4 4),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u57 Z2089 57),(R u126 Z3197 126),(R (R Z5348 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5598 u38 38) u102 102),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u121 Z1274 121),(R Z7064 u44 44),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u111 Z2484 111),Z3616⟩,⟨⟨(R Z620 u5 5),(R Z6000 u4 4),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1553,(R Z7590 u28 28),Z1553,Z1553⟩,Z2766,Z3879⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z6424,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,(R Z1763 u102 102),(R u121 Z2961 121),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z1076,(R Z6795 u4 4),Z1076,Z1076⟩,Z2171,(R u111 Z3254 111),(R (R Z5380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z5709 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R Z7132 u28 28),Z1375,Z1375⟩,(R u121 Z2547 121),Z3718⟩,⟨⟨Z657,Z6068,Z657,Z657⟩,⟨Z1594,(R Z7723 u44 44),Z1594,Z1594⟩,Z2836,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z6538 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z1893 u5 5) u38 38),(R u57 (R u43 Z3030 43) 57),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨Z1110,(R (R Z6839 u4 4) u28 28),Z1110,Z1110⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3372,(R (R Z5411 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27208 ok27208)
