import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s14088 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 104464342564890) (lf 286725) (lf 286725)) (lf 5436465227) (lf 3277079) (lf 126456320278586)) (node (lf 50031738740763) (lf 761947) (lf 3408249) (lf 137997836189704)) (node (lf 7449600047) (lf 9076870067985174806694) (lf 14227767303) (lf 138001461280830)) (node (lf 55530505183301) (lf 1859795) (lf 9150539918246993887276) (lf 138004682096728))) (node (node (node (lf 4899151881) (lf 828759099599880230) (lf 4899151881) (lf 4899151881)) (lf 15101206729) (lf 3522869) (lf 125357748158536)) (node (lf 15033704600) (lf 12913153249393756454942) (lf 12482723847) (lf 134699302060040)) (node (lf 1499191) (lf 1941613) (lf 128658296356966) (lf 1130534359494672422)) (node (lf 12027736546106338197510) (lf 1693419988264484952) (lf 8043681236124437119030) (lf 7674737322161552801800))) (node (node (node (lf 1220629) (lf 12348883032) (lf 1220629) (lf 1220629)) (lf 1098995421161226388) (lf 3162439) (lf 8265123246295321624660)) (node (lf 3288653861) (lf 1013431976714698912) (lf 119858981978166) (lf 137998641610772)) (node (lf 16644513974) (lf 15906480301) (lf 8043699234030272217112) (lf 138001461477438)) (node (lf 44535120437257) (lf 2105595) (lf 8634031089679745056822) (lf 10738139148))) (node (node (node (lf 1253401) (lf 114356189331536) (lf 1253401) (lf 1253401)) (lf 66526963769417) (lf 3318163) (lf 9150612001129799385178)) (node (lf 59926672416781) (lf 13134568224772871192612) (lf 126457259802696) (lf 16845635610)) (node (lf 4228341807) (lf 1007667) (lf 7527109346167288709164) (lf 134703328591940)) (node (lf 58829979623499) (lf 2105569) (lf 8486403096093294919738) (lf 87970863054868)))) (node (node (node (node (lf 9518817198302440767492) (lf 108858631045146) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 5302214727) (lf 3375389) (lf 8265060189303468556360)) (node (lf 156136825372684) (lf 6241820749) (lf 3506553) (lf 137997836435464)) (node (lf 1450156) (lf 8121032807) (lf 126458467762266) (lf 138003608764510)) (node (lf 117111747322053) (lf 2040053) (lf 8634085127377715462188) (lf 74773770108936))) (node (node (node (lf 1638537) (lf 6980042794) (lf 1638537) (lf 1638537)) (lf 12470404363979179180050) (lf 3359035) (lf 8412670172889455689804)) (node (lf 6778298403) (lf 1843297) (lf 128653061865496) (lf 16844537868)) (node (lf 11437512780695877238806) (lf 7315693645) (lf 2031736) (lf 138001997414442)) (node (lf 44535120453701) (lf 140754200477940) (lf 9150485880549023481910) (lf 936823496263729160))) (node (node (node (lf 696341) (lf 7674737355146901635140) (lf 696341) (lf 696341)) (lf 135254830104774) (lf 3342663) (lf 9150593983432754987092)) (node (lf 7046750217) (lf 1859683) (lf 109963645616186) (lf 134700107366420)) (node (lf 16644513944) (lf 17248936113) (lf 8634031073187070640152) (lf 16443179096)) (node (lf 57730333810761) (lf 2105589) (lf 119858981978166) (lf 12348882956))) (node (node (lf 88520954929301) (lf 1794139) (lf 3391845) (lf 136354072559706)) (node (lf 103365905588388) (lf 1099008066820260004) (lf 119860458373196) (lf 16845832218)) (node (lf 12819316918) (lf 13651140118577370775602) (lf 102266124582956) (lf 1130525565549002822)) (node (lf 44535388921869) (lf 3514795) (lf 8633995063081749282874) (lf 882786895791685652)))) (node (node (node (node (lf 2483134469) (lf 12349341770) (lf 2483134469) (lf 2483134469)) (lf 53331750395977) (lf 3522845) (lf 8265096218100487585864)) (node (lf 4228112411) (lf 14832853205) (lf 3375485) (lf 1130507969201946632)) (node (lf 417811) (lf 7047258185) (lf 125359358771296) (lf 1130500274633703462)) (node (lf 1026937276964864197) (lf 8121147447) (lf 9150611975841031946284) (lf 882806691161735176))) (node (node (node (lf 9961593105864873607174) (lf 107764488159300) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 51133264076821) (lf 3350935) (lf 116561923440716)) (node (lf 1409189) (lf 1585320401323098192) (lf 119858310889516) (lf 138000520839180)) (node (lf 105015642742935) (lf 15906726117) (lf 94568200896536) (lf 138003608223786)) (node (lf 48933703852103) (lf 1007707) (lf 8265060179407863906358) (lf 936830091722391564))) (node (node (node (lf 14228324501) (lf 107759119564868) (lf 14228324501) (lf 14228324501)) (lf 135254830006422) (lf 3342673) (lf 9150611997831264501844)) (node (lf 10994520702001000833058) (lf 15504023779) (lf 125356808634426) (lf 1130494776001740822)) (node (lf 11585104749883086422042) (lf 1153052362329948336) (lf 9150593950447406153752) (lf 138001460576318)) (node (lf 114912455614661) (lf 2007261) (lf 9150593966940080570422) (lf 6980042764))) (node (node (lf 101715631349911) (lf 104576584816600607743361050) (lf 3539301) (lf 136354475212896)) (node (lf 129754989961380) (lf 61029942616135) (lf 136353133035596) (lf 16845045786)) (node (lf 2621502) (lf 2007219) (lf 7822338316140471222316) (lf 138002668585034)) (node (lf 100344827939109294114947140) (lf 3326221) (lf 116560715481146) (lf 936830091722833940)))) (node (node (node (node (lf 188423) (lf 828753601907441700) (lf 188423) (lf 188423)) (lf 12396644407632502259728) (lf 3391797) (lf 9150593976835685220424)) (node (lf 1319064) (lf 14832804045) (lf 3473789) (lf 137997836697608)) (node (lf 20669939748) (lf 59930564976683) (lf 126459138850916) (lf 1130517866820010022)) (node (lf 1630279) (lf 16712130743) (lf 136350985551916) (lf 7305793433487435923464))) (node (node (node (lf 5435957257) (lf 1071965575314260038) (lf 5435957257) (lf 5435957257)) (lf 12544200349672429617172) (lf 3506497) (lf 123158993305676)) (node (lf 6912663591) (lf 123710025113761) (lf 136350985551916) (lf 138002668584972)) (node (lf 9076626847213796245654) (lf 1941709) (lf 7822320290746845429784) (lf 138000521052208)) (node (lf 48933166964745) (lf 2056379) (lf 8043735279319965663286) (lf 10737762316))) (node (node (node (lf 10256632912558071889926) (lf 108858631192646) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 53332287332377) (lf 3490133) (lf 136353669906516)) (node (lf 26941055131661) (lf 59930430971973) (lf 1523770) (lf 137998776221718)) (node (lf 12685107373) (lf 974931) (lf 136349643374616) (lf 138001460822078)) (node (lf 110514207752328) (lf 1810621) (lf 8634112154473037873206) (lf 87970862678036))) (node (node (lf 101715094446217) (lf 1810525) (lf 3359091) (lf 128658162139236)) (node (lf 4228243499) (lf 108203214755541699262988326) (lf 125358553464916) (lf 137999850668070)) (node (lf 5033746499) (lf 2023603) (lf 8633995055385167888428) (lf 138004682096714)) (node (lf 129756332400836) (lf 3260687) (lf 119859250413626) (lf 82470351618070))))) (node (node (node (node (node (lf 286739) (lf 10738024474) (lf 286739) (lf 286739)) (lf 5436465223) (lf 3326231) (lf 128655343566906)) (node (lf 10404369013426501148690) (lf 6510321749) (lf 3424633) (lf 137997836304392)) (node (lf 1450033) (lf 66527500755045) (lf 1736788) (lf 138001998151750)) (node (lf 55531042054213) (lf 1859763) (lf 116559775957036) (lf 138003608305758))) (node (node (node (lf 79791760533807327459983364) (lf 101166210678822) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 123159329734856) (lf 3359031) (lf 9150620998433449492552)) (node (lf 2886000675) (lf 1576312102422429726) (lf 109961363914776) (lf 1130534357481406472)) (node (lf 34638307581975) (lf 7315742821) (lf 1884262) (lf 138000520839210)) (node (lf 15503794375) (lf 206716307161192) (lf 8265042165009354391606) (lf 891787498916200456))) (node (node (node (lf 172051) (lf 122058139566174) (lf 172051) (lf 172051)) (lf 9003002017000365523092) (lf 3211591) (lf 119860995244116)) (node (lf 7046750245) (lf 1153045214564941984) (lf 125356540198966) (lf 134700913033236)) (node (lf 136351858475160) (lf 16040943847) (lf 8412634115505134338072) (lf 134703329247300)) (node (lf 57730333745221) (lf 2056429) (lf 9150539923744552026166) (lf 107764488110092))) (node (node (lf 48929945346069) (lf 53332287234073) (lf 3440993) (lf 125358956118106)) (node (lf 59926403915789) (lf 13134568226422339960868) (lf 128656283091016) (lf 137999849668634)) (node (lf 4228341791) (lf 811091) (lf 8043618180232095678508) (lf 138001997447238)) (node (lf 58829979639883) (lf 3252619) (lf 7822338323837052616762) (lf 1071944682177413140)))) (node (node (node (node (lf 872488965) (lf 114356189265946) (lf 872488965) (lf 872488965)) (lf 6375989323) (lf 3391773) (lf 8633995070778330677320)) (node (lf 1279072873453092876) (lf 761941) (lf 3539321) (lf 1130500272620437512)) (node (lf 1466419) (lf 7047274569) (lf 128657491050586) (lf 16845635688)) (node (lf 125907840344261) (lf 2007269) (lf 123156845821996) (lf 666607518621007880))) (node (node (node (lf 13423018121) (lf 101166881767472) (lf 13423018121) (lf 13423018121)) (lf 1745107) (lf 3391803) (lf 8486457149184428113996)) (node (lf 368677) (lf 53332690018385) (lf 837764092583575559) (lf 16845635596)) (node (lf 101717107957927) (lf 7315693613) (lf 7527046284777389129752) (lf 16844931114)) (node (lf 48933166964805) (lf 136905708437688) (lf 109963377180726) (lf 74773770731528))) (node (node (node (lf 1245333) (lf 891820484265033796) (lf 1245333) (lf 1245333)) (lf 122059885166742) (lf 3490125) (lf 123159530176596)) (node (lf 7046832165) (lf 6913040483) (lf 112162668904506) (lf 137998642249748)) (node (lf 1531963) (lf 16040730801) (lf 9150539907251877609496) (lf 138003608961118)) (node (lf 48933703852041) (lf 2105565) (lf 8412724203990356328502) (lf 108858631045132))) (node (node (lf 84122774184073) (lf 52232909840411) (lf 3424613) (lf 125359358771296)) (node (lf 1062952877965025444) (lf 9003074083391570215076) (lf 125358016593996) (lf 138001460477978)) (node (lf 1564858) (lf 2023669) (lf 7527172396562072010796) (lf 134703462809670)) (node (lf 42336231399437) (lf 3178761) (lf 112162668904506) (lf 7674728321559367811092)))) (node (node (node (node (lf 4630618117) (lf 114361558630480) (lf 4630618117) (lf 4630618117)) (lf 101553310987325458780586000) (lf 3195179) (lf 9150539933640156676168)) (node (lf 6375596059) (lf 14832853197) (lf 3391869) (lf 1103489669972656136)) (node (lf 3959873587) (lf 8121032777) (lf 126458870415456) (lf 1130507971215212582)) (node (lf 116561924391109) (lf 7986798647) (lf 125355869110316) (lf 891813890416492552))) (node (node (node (lf 1140957193) (lf 936856486981271620) (lf 1140957193) (lf 1140957193)) (lf 12544200349672429731908) (lf 3375425) (lf 119860458373196)) (node (lf 15302230181) (lf 123710025212113) (lf 125355869110316) (lf 138001460477964)) (node (lf 7010591510958326464662) (lf 15906726093) (lf 8633895965198249279512) (lf 16845176874)) (node (lf 57729796874311) (lf 1007675) (lf 8412634131997808754742) (lf 81370839941132))) (node (node (node (lf 1237015) (lf 108858631077958) (lf 1237015) (lf 1237015)) (lf 1108007568218308758) (lf 3342675) (lf 125358553464916)) (node (lf 10994736881380318609451) (lf 15772459235) (lf 126456320278586) (lf 137998775959574)) (node (lf 137451705696443) (lf 140753327751344) (lf 123155503644696) (lf 1130517868430622782)) (node (lf 110514274869385) (lf 2007229) (lf 123157516910646) (lf 675621314945531924))) (node (node (lf 101715094462601) (lf 1126021967399051474) (lf 3457383) (lf 9150621013826612281444)) (node (lf 1062952877965025444) (lf 61029942616103) (lf 1671244) (lf 138003608223770)) (node (lf 2621488) (lf 2056439) (lf 8265060173910305767468) (lf 16845045834)) (node (lf 100344827939107644646129676) (lf 3162383) (lf 8265123232001670463546) (lf 81370840383508)))) (node (node (node (node (lf 319495) (lf 828759099465662500) (lf 319495) (lf 319495)) (lf 123709085556937) (lf 3424565) (lf 123158724870216)) (node (lf 15033704600) (lf 1826911) (lf 3506557) (lf 1130517864806744072)) (node (lf 20669939732) (lf 61030076604459) (lf 128658162139236) (lf 137999850078246)) (node (lf 12027628456416746422278) (lf 2023655) (lf 102266795671606) (lf 7674728314962298044424))) (node (node (node (lf 5436219409) (lf 114361557975114) (lf 5436219409) (lf 5436219409)) (lf 121510330671253) (lf 3522881) (lf 8634103159368411021388)) (node (lf 1491111) (lf 123709890896033) (lf 102266795671606) (lf 16845045772)) (node (lf 9076653869361651826838) (lf 1941677) (lf 8265042148516679974936) (lf 1130517867491098672)) (node (lf 57729259986953) (lf 1007725) (lf 8265096208204882935862) (lf 12349341708))) (node (node (node (lf 10256632915856606773254) (lf 114356189265994) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 66526426865737) (lf 3539285) (lf 8486511200076538052698)) (node (lf 24741897609229) (lf 13134568226422340206660) (lf 112163608428616) (lf 1130517865746268182)) (node (lf 12685099180) (lf 974899) (lf 7527091331768779194412) (lf 1130534361105285182)) (node (lf 114362699792520) (lf 9445858999802391134396) (lf 126456051843126) (lf 101165808386068))) (node (node (lf 101715631349897) (lf 6510321755) (lf 3391859) (lf 136354743648356)) (node (lf 7449468971) (lf 131407143297191) (lf 126458065109076) (lf 16845635626)) (node (lf 5570617411) (lf 2056419) (lf 9150503889449974857772) (lf 1130525566220091472)) (node (lf 129757137731789) (lf 3293455) (lf 123157785346106) (lf 101165136936982))))) (node (node (node (node (node (lf 548883) (lf 10738139162) (lf 548883) (lf 548883)) (lf 6376005711) (lf 3490073) (lf 136351925076026)) (node (lf 1812111373) (lf 6510321741) (lf 3449251) (lf 137999447818248)) (node (lf 401453) (lf 7047274597) (lf 123159932829786) (lf 16845635658)) (node (lf 55531042086981) (lf 1728691) (lf 8634058105779951190060) (lf 1130534363252768862))) (node (node (node (lf 1245321) (lf 1071957877524906022) (lf 1245321) (lf 1245321)) (lf 1728595) (lf 3408183) (lf 136352864600136)) (node (lf 1351717) (lf 15101321435) (lf 116558433779736) (lf 81372115009548)) (node (lf 11437512784544503578662) (lf 7315742797) (lf 136355146301546) (lf 16845832234)) (node (lf 15436677319) (lf 206716307161176) (lf 8412616117599299239990) (lf 74773770616840))) (node (node (node (lf 204821) (lf 130854232637544) (lf 204821) (lf 204821)) (lf 1098999269653250196) (lf 3227975) (lf 8412724220483030745172)) (node (lf 3288653833) (lf 1153045214564843680) (lf 128655075131446) (lf 134702523645972)) (node (lf 136351858475160) (lf 16040935654) (lf 8265096191712208519192) (lf 134703463465030)) (node (lf 48933166948361) (lf 2056413) (lf 116560447045686) (lf 12348637196))) (node (node (lf 48929945346057) (lf 66526963769369) (lf 3490145) (lf 8634112174264247173210)) (node (lf 103915728511141) (lf 125909316706469) (lf 1638472) (lf 16844668954)) (node (lf 11732412989545260630046) (lf 811059) (lf 8412553061706957799468) (lf 1103496271203270726)) (node (lf 58829979607107) (lf 3260675) (lf 8043699252721969889338) (lf 828752501322055700)))) (node (node (node (node (lf 1409359877) (lf 6980042778) (lf 1409359877) (lf 1409359877)) (lf 7449731147) (lf 3440925) (lf 9150503904843137646664)) (node (lf 156136825323532) (lf 761933) (lf 3187075) (lf 134702523547656)) (node (lf 450611) (lf 66527500738633) (lf 136354072559706) (lf 138004682506350)) (node (lf 125908377215173) (lf 2007253) (lf 8486529189186280128556) (lf 828753600028393480))) (node (node (node (lf 5167751181) (lf 104465953521726) (lf 5167751181) (lf 5167751181)) (lf 14698586323) (lf 3277119) (lf 8634031101774372962380)) (node (lf 827429) (lf 1585320401457348696) (lf 102266124582956) (lf 137999849668620)) (node (lf 101717107957911) (lf 7315497005) (lf 7822194189957278826520) (lf 138002668585002)) (node (lf 57729259987013) (lf 2056315) (lf 7822338321638029361206) (lf 882786895388639244))) (node (node (node (lf 14228324501) (lf 936856480538820676) (lf 14228324501) (lf 14228324501)) (lf 135254830104726) (lf 3178833) (lf 8486529211176512684116)) (node (lf 7046832137) (lf 7181475939) (lf 116560715481146) (lf 137998775828502)) (node (lf 34638576050203) (lf 140753462198480) (lf 116558433779736) (lf 16443179112)) (node (lf 57729796874249) (lf 2105533) (lf 8486511180285328752694) (lf 6979928076))) (node (node (lf 101715094462613) (lf 104576584825608357357961290) (lf 3457381) (lf 126458870415456)) (node (lf 129754184655012) (lf 1099008066820014244) (lf 126457528238156) (lf 16844931098)) (node (lf 1564854) (lf 2056437) (lf 8633977040986658373676) (lf 138001997692998)) (node (lf 59928551710733) (lf 3326217) (lf 8634031091878768312378) (lf 882786897804951572)))) (node (node (node (node (lf 2483200005) (lf 12349341784) (lf 2483200005) (lf 2483200005)) (lf 12396576851988690042896) (lf 3309867) (lf 116561655005256)) (node (lf 4228112407) (lf 15101305045) (lf 3416479) (lf 1103490769484300296)) (node (lf 12550856883) (lf 1925227) (lf 128657893703776) (lf 1130512369261789222)) (node (lf 125358017413317) (lf 16712130791) (lf 126455380754476) (lf 936849886690279432))) (node (node (node (lf 3288473613) (lf 936857586492899398) (lf 3288473613) (lf 3288473613)) (lf 12544200349672429731860) (lf 3408193) (lf 8412724216084984234060)) (node (lf 1867941) (lf 123710025212065) (lf 126455380754476) (lf 138001997414412)) (node (lf 9076653869361651925158) (lf 15906726061) (lf 100065759117336) (lf 138004682096682)) (node (lf 44535120453641) (lf 2056427) (lf 8633995060882726027318) (lf 82470351585292))) (node (node (node (lf 84022336846697872777953286) (lf 936857580050448454) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 53332287332425) (lf 3391829) (lf 126458065109076)) (node (lf 10994736881380318601250) (lf 15772475619) (lf 128655343566906) (lf 1130500273559961622)) (node (lf 137451571470514) (lf 1007735) (lf 125354526933016) (lf 138001460691006)) (node (lf 114912455614601) (lf 1941725) (lf 8634103147273783115830) (lf 81368826724372))) (node (node (lf 88520954912905) (lf 137453853442267) (lf 3285391) (lf 126459138850916)) (node (lf 4228259887) (lf 57731273252903) (lf 119860995244116) (lf 16845176858)) (node (lf 4765294659) (lf 2023651) (lf 8412634126500250615852) (lf 138003608223818)) (node (lf 1062970472298815684) (lf 3211535) (lf 8486484160886587736122) (lf 936830093333495828)))) (node (node (node (node (lf 581639) (lf 101166076461092) (lf 581639) (lf 581639)) (lf 14027432137) (lf 3473717) (lf 8486529204579442917448)) (node (lf 1835169) (lf 53332690034767) (lf 3539325) (lf 134699301928968)) (node (lf 169328146415636) (lf 1126030764565946594) (lf 136354743648356) (lf 1130525563401519142)) (node (lf 98531217785703672605851654) (lf 2023607) (lf 7527172402059630149686) (lf 882780299661443080))) (node (node (node (lf 1543675923) (lf 12348883018) (lf 1543675923) (lf 1543675923)) (lf 1098999269653364932) (lf 3547567) (lf 9150611993433217990732)) (node (lf 1884327) (lf 141302345375905) (lf 918834384642424839) (lf 138003608223756)) (node (lf 9076653868811560468630) (lf 15906676941) (lf 9150485864056349065240) (lf 134701986283568)) (node (lf 48933703852101) (lf 893021) (lf 8412670160794827784246) (lf 104464342564876))) (node (node (node (lf 12282175639) (lf 6980042826) (lf 12282175639) (lf 12282175639)) (lf 48933972287513) (lf 3359067) (lf 123159932829786)) (node (lf 26941055082509) (lf 13134568226422340206628) (lf 119860189937736) (lf 1130525562327777302)) (node (lf 1564735) (lf 1007715) (lf 8264961094718503436332) (lf 1103490773510832196)) (node (lf 114362699776136) (lf 2105593) (lf 128655075131446) (lf 855771900063236116))) (node (node (lf 720660063086346376) (lf 6241869909) (lf 3252619) (lf 136354877866086)) (node (lf 4228243495) (lf 1108016365720846534) (lf 128657088397396) (lf 138000521756720)) (node (lf 1613893) (lf 2056403) (lf 8412670155297269645356) (lf 1130534362313244752)) (node (lf 129757137707204) (lf 3162391) (lf 125356808634426) (lf 10737762330))))) (node (node (node (node (node (lf 548899) (lf 12348882970) (lf 548899) (lf 548899)) (lf 7449747535) (lf 3195163) (lf 8043699260418551283784)) (node (lf 156136825372692) (lf 794717) (lf 3473785) (lf 1130494775062216712)) (node (lf 401425) (lf 66527500755017) (lf 125358956118106) (lf 138002669240400)) (node (lf 97926090784102505085681668) (lf 9224480056518695862450) (lf 8412724198492798189612) (lf 138004682096744))) (node (node (node (lf 13423018121) (lf 12348882986) (lf 13423018121) (lf 13423018121)) (lf 6107603027) (lf 3424567) (lf 8265096220299510841420)) (node (lf 303139) (lf 15034212570) (lf 123155503644696) (lf 137998775795724)) (node (lf 11437512784544503578646) (lf 7315742765) (lf 1917034) (lf 138001460477994)) (node (lf 1646665) (lf 206716307046488) (lf 8633977046484216512566) (lf 936823495189987336))) (node (node (node (lf 172037) (lf 104460584681534) (lf 172037) (lf 172037)) (lf 14966907031) (lf 3260743) (lf 8634085149367948017748)) (node (lf 7046832167) (lf 1153045214430625952) (lf 1490998) (lf 1103490770289606676)) (node (lf 136351858475160) (lf 16040960177) (lf 8412670144302153367576) (lf 16845832266)) (node (lf 57729259970569) (lf 2056381) (lf 8265123229802647207990) (lf 114361557975052))) (node (node (lf 1261056275853262856) (lf 66526426767385) (lf 3514795) (lf 126458467762266)) (node (lf 130304007577765) (lf 1099008066820260036) (lf 116561923440716) (lf 138000520839194)) (node (lf 12819316918) (lf 679987) (lf 8633913990591875072044) (lf 1130517868967493702)) (node (lf 44535388921925) (lf 3326211) (lf 8486421110491804434490) (lf 101165002719252)))) (node (node (node (node (lf 1409392645) (lf 107764488863812) (lf 1409392645) (lf 1409392645)) (lf 1712209) (lf 3490077) (lf 112163608428616)) (node (lf 2080595991) (lf 15101305051) (lf 3219847) (lf 138001058430984)) (node (lf 483379) (lf 8121032805) (lf 1785946) (lf 137999849701414)) (node (lf 125908377247941) (lf 8121147495) (lf 8634103141776224976940) (lf 828759097586614280))) (node (node (node (lf 9887797121270329483268) (lf 891820490707484740) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1794259) (lf 3309887) (lf 9150539935839179931724)) (node (lf 6778363941) (lf 1585320401457348688) (lf 112161729380396) (lf 16844668940)) (node (lf 101717107859607) (lf 1941739) (lf 8412490000317058220056) (lf 16845045802)) (node (lf 40136939708425) (lf 1007723) (lf 8043699250522946633782) (lf 81368826675212))) (node (node (node (lf 1736853) (lf 936856481612562500) (lf 1736853) (lf 1736853)) (lf 135254024700054) (lf 3244369) (lf 8634103163766457532500)) (node (lf 58827831877675) (lf 7181492323) (lf 119859250413626) (lf 134700913049622)) (node (lf 11585104751532957909018) (lf 140753462198448) (lf 119856968712216) (lf 1130512370872401982)) (node (lf 57730333745161) (lf 2007277) (lf 8634085132875273601078) (lf 114356189265932))) (node (node (lf 88520954929289) (lf 104576584825608357357961242) (lf 3506533) (lf 128657893703776)) (node (lf 129754989985965) (lf 1892455) (lf 128656551526476) (lf 138002668584986)) (node (lf 21475344432) (lf 2007251) (lf 109962706092076) (lf 1130534361642156102)) (node (lf 44535388872717) (lf 3178765) (lf 9150539925943575281722) (lf 891794097059708948)))) (node (node (node (node (lf 73735) (lf 12349341800) (lf 73735) (lf 73735)) (lf 12396644407632502292496) (lf 3375413) (lf 119860189937736)) (node (lf 6375858207) (lf 15101305037) (lf 3441021) (lf 1130512367248523272)) (node (lf 12483739827) (lf 61030211084331) (lf 1835104) (lf 137999849963558)) (node (lf 125358554284229) (lf 2040055) (lf 9150638997438796218412) (lf 101164197412872))) (node (node (node (lf 5435957261) (lf 108864000032838) (lf 5435957261) (lf 5435957261)) (lf 12544200348022960848916) (lf 3440961) (lf 8634085144969901506636)) (node (lf 15302230181) (lf 141302345490641) (lf 128654404042796) (lf 16844931084)) (node (lf 9076653869361651925142) (lf 1941733) (lf 7822257240352062128152) (lf 1130512369932877872)) (node (lf 57730333745223) (lf 2056411) (lf 112162400469046) (lf 90162369609740))) (node (node (node (lf 10256524826167014998022) (lf 936857581124190278) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66526963769429) (lf 3424597) (lf 128657088397396)) (node (lf 1417261) (lf 1876069) (lf 136351925076026) (lf 1130507970141470742)) (node (lf 137451705688242) (lf 974947) (lf 128653061865496) (lf 1130525565012131902)) (node (lf 114912455598217) (lf 1941693) (lf 125356540198966) (lf 81370839990292))) (node (node (lf 101715631349909) (lf 137453719216338) (lf 3482023) (lf 9150639028225121796196)) (node (lf 3154468903) (lf 61029808136231) (lf 123159530176596) (lf 138004682096666)) (node (lf 5570601027) (lf 2023635) (lf 8486421102795223040044) (lf 16845176906)) (node (lf 120960239378628) (lf 3244303) (lf 8634058113476532584506) (lf 81370840498196)))) (node (node (node (node (lf 1122313) (lf 882795693897973796) (lf 1122313) (lf 1122313)) (lf 15101206733) (lf 3506485) (lf 9150611991234194735176)) (node (lf 15033704600) (lf 12913153249393756454942) (lf 3383707) (lf 1130525561388253192)) (node (lf 20669825044) (lf 137454793089250) (lf 1867876) (lf 137999850209318)) (node (lf 12027736546106405347334) (lf 2039929) (lf 7822320307239519846454) (lf 882780300735184904))) (node (node (node (lf 1812127763) (lf 114361558171728) (lf 1812127763) (lf 1812127763)) (lf 1098999269653364884) (lf 3195205) (lf 136353133035596)) (node (lf 15436529831) (lf 1153045214564942032) (lf 112162400469046) (lf 1103464382010146836)) (node (lf 136901614297241) (lf 15906676909) (lf 7822338305145354944536) (lf 1130525564072607792)) (node (lf 57729796874309) (lf 208915397443676) (lf 8486457137089800208438) (lf 10738024460))) (node (node (node (lf 12215058583) (lf 122052770775114) (lf 12215058583) (lf 12215058583)) (lf 66526426865689) (lf 3277151) (lf 8634103167064992415834)) (node (lf 59926672416805) (lf 13134550210374361710628) (lf 123158724870216) (lf 1130534358420930582)) (node (lf 4228341815) (lf 1007699) (lf 100067101294636) (lf 134703328460868)) (node (lf 50033081294923) (lf 17249018081) (lf 136351656640566) (lf 87970862940180))) (node (node (lf 6107389979) (lf 6241869901) (lf 3375481) (lf 136355146301546)) (node (lf 7449468967) (lf 1108012517094375590) (lf 136353669906516) (lf 16443179168)) (node (lf 46734412161093) (lf 2056371) (lf 8634031084182186917932) (lf 16442523736)) (node (lf 1062970472298815684) (lf 3227927) (lf 8634112156672061128762) (lf 12349341722))))))
set_option maxRecDepth 524288 in
private def p14088 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x35635b8101000a015c1db82a7029a0ed41dc820d0402077c0f185e9042e035410f877c81ab1cdc08180d4842f05741bf8373042e091c09e8250842f0edc3b3886d0e0503561e083c3043e0d4a02bc3b70412080c38a4005820203e404886b7002e00c41fb847d07fe001406a86f50ec6091c36c803f00ae01943b940d5800a040407c8091002e00c41fb847d07fe0fcc246844d0d6e09b410b86d101aa001c3b182470db1085e1db82a705520ed41a28217116e1bc2136c01704da00fc02b80650f01085e081873703ca08640e6876c81ab0edc35b82a70552040407c8091002e00c41fb847d07fe0fd4247841307e61234226814d05360ee436880a301aa07840038217062e087c2f5431791521b6a136c76f048e1b7a003c0910ee9001608080f90122005c01883f708fa11141fa848f029a1adc14d83ad000a1bd41368007033509b60dc8772800f104c003817b01aa0a0418b826c800b040407c8091002e00c41f9848d089a1adc1db80050ef21ddc15387710552229a002c10101f2024400b803107ee11f422283f5091e104c2038005002e0ed40cd81a103720bbc1a287808e3721b437d41018d6e0edc3998101040e083438ac77110da1c12080c7330202024435b801700620fdc23e844507fe1cac38a8729048e1b4c01f805700ca1cba38ac179002e066c0dc872e8da3005c38a82470da200fc02b80650e351cce35b87350122005c1db82a7055222ac0f2872911ca23543998441088a06ec246847d089a0fdc10c88d9006122ae455870f018a1c8a472c72904121caa471c0f501fa1c4246fc091048e1c3c3ba86d291ab005c1da872b02f206841778344915702441bd8373076a040c1a282ff048e1cac38788d50da603f41008775807e048c1f1471f85ee17fa35bc8ab0eea237c35b88ab0f0a1bd439842f18e2a0bc438f48e182d61d3a3adc8990eb522ae13588dd0e561e0e1dc814d09b118063bc837b06e60ee418088ab0c011da61e083c306991ade3b486b706961cfc06687828ed31adc3bd83b90e621da4048816b0ead1da635b87750ed2237e44c87568ed30ed41a282ef040200e400b80f900620fd41fb848f08fa101c2098445000a237c3b481e50e3a03243c148df802e06d40ce46b78d6e09ac46ec3b902d61d4246dc3c107860d4a3bbc34b0e7203343bb46b784d601fc1e383c30772236c1a5872b0e7212b635b80ef01b212b246dc8db01f209ac0498017076a1dc401c820500620fdc23e8445068a0bbc46e876303ca1c5c064877691bb081400b81b5033d236e135872a91b303d446a48d785fe0d1239bc1e50e6e0d2c3b348d58e460d2c39648d3829a1c02468c3b70772233e0a685f88deb05341da83b905f51b7636e826b0db103ee37a80f901f61d3c0f2875a8deb1c9c39481e50de923363ab826b0ea122e6395826b0e611bde02a88b90ded1bd607c86f485f70c6c30141e5876a0bea002c0f9029a0014003808303ca0352465c3f30061229e0da821881ff229c07f81010e25229e39080fd0eb50a8e13582a2912b0edc395826b0ccd11ee24a847b06d110b61db83b9085a057c2fc42fb85f60d1237ac1010e691bc61e083c3069e0bec381442d876e172220ac47508590fee1fd80d108c21052224c43108911b0645380308a9323240b9442b80ee05221fec14d01a10416082817287e3125421543eb88a210c41f8405580aa1b041b6837307820ea4374814900ee1b8202ac895024201042a480610dd21b84038807b0d9a1a0c3788019001a2264375809500aa0ff424683eb0dea008c01986a88deb073c37a48c9890610da2a4c041078a0db41da837d047e01140248548918f0e8c462c3bf09021254249489584a2225437548c387220e8c09280c702dd120e242848291830fec01848bf84420b1a22ac49508a922f6087811a84a309440af83b50bb922ee087811891731b9418d86ec90e321c4341425384a622de1db83c1078621b41a948b5819a1bd202ac055007e00f4360489b8062226c20948b380e60092458c01900ad0f8e00c83e28853127c21448af85e60bdc3b648ad88660e8a455c71705ee1d8a454c767048e1dea35ac6b5048e1af2453c3f3091a0fba452c3f70061228e23e844487c700c41fb83e307fe016a1a8c86d06a12286135870881d7040c075489f811e015244ec4450335226e24783f491330ee40b5489780620fdc1f183ff00ad124624883be912b0ee40b44893871a062414c823c90f721ec2144891850e0ab209cc05d0271223e03f80868867120420cc49508310f761c483dd0751049e0b881270866108e24f842290f7127c20b44578236106e1df887b08351016206848508ad0fa61f4840488bb127c22e488d87120ea2445c40d1113121420d446389061214231488787160b9c1ea823c82ab0ee40ac8154910b0ee40aa4883872e0eaa440c39b0349100623a840090ff0b8c43ec3bf08d621ee242849690f30e5c1d4487780de026243ac3750702093210bc201042d21ce037809a857b01ec0124251876a0ee4301424b84a20ddc12542b7857a0aec1ed42b3856e0acc1ed48718d3209ac34f486f849a092c1cd81d10349075e0eb802890db0ae4153486b84fe0ec40f0832504db09b41df845d093e1242434c3a305ba219e2408469892a11a2432c29707b5218e1d8827f03c209c213dc27b04dd) (ReplayFast.packedGroup 6 0x1134203841301a60ff400180010106078403286b9042a1c0c0d9870a81b30ee425040a3841208043b3409b8062026c1fc40078146001c3748005057a1a0a051c6e1000f001c051874101a3001415e86908147001c380409b88ea117c1504081800a1a2443888d080ab0754014400780aa001c395814d0e561ce41e383c3077212b2003c055076e001c040886d013603440a6805511c602441e383b707860ed41dc80ef01fa040406c80350ac612ac2b3826b03c61c7401880a307f503f600283b7077221c40cc868081a305341db886d07721cfc13584ce81370edc43688e301221c8c38787310036082c13580ff000a1a2403d83b710da1cc4357803500620fe423a845f01360aa414f40818df20154471801b01220f1c1e183b5077203bc37d814d01461bf404086ab01b200d42b380d103c6226a07dc3f9006103561e383c301de1bec0a686fd114202061db83b90ac60364355400780aa001c387814d0e221c3c38c83c7078a0f0c1dc80ef03f61ab40f480d90ac1001e02a80d5010203ec1db82a705520a6c00d88e3078e0f141e183b5077203bc0fd8123029a001c39d86b901b2159c2b181e10ac1001e00d80910402068435886bb007600c400383f70d4e11f407e86b4834308040a6801b01220ee401b81e90062001c2b083f301b2123436a844d00de084c0d380268247238c04887230d5e1cb43978035040200c446f83f70e5211f407ec1790362227207dc3c7078a0edc1e183b901de07ec07d814d020203f439d877b01b209ac2b141018d7a09ac15e80ff86fe0dcc09a842c81fb0edc1dc81e90ac2179406c826b0e7d03ee1db86af0e621cb413580fe81030f0402a83c5076e0f0c0fd8081078e0f0c07783b707721bec0a6870904d617942b1802d0d5503564718091000a1a1c34d86890d16006c01d8201029a028c01883f5091e104c06880d90d01020616382a680cb1b04017405586f60dcc1da83b900aa019437b8091011e03ec3a887130e4e1d6c36b824706360c043a7820705ee02042ff406581aa1bac04a826d00ca1b3206ac091011e03ec36b8065848e035202ac00500ca015437b80fd02021a443a082bd0e0104061bf8373027a0ee40a681010e2e077c36c410186fe0dcc09e81a10202048c18b8250834305341dc84ba82031c8418d825081fb015437b837f06e6019409e80fd076e1c9c395870f0da61cd4091820d0202001c38d85ea82030edc45c85c880ab0dfc1b98065027a0f141e1834b0342015437586ed0dc61b34377812302020eb20d0c34b00ca0f141e183b5034203541a281b7034607ec3c18751042e1d64359875503d2072426d41b786960dfc1b9813d078a0edc1e181fb036e1d44466875301fe1aca0dbc3b7076a0ee40a684bb099e135426586dd03c2048c38b41a186960dfc1b9813d078a0edc1e183b50e4e1cac38786d302461314260810183f6078425f40658342040437b844510ee068408086f700ca1c0437b870d0e0a053412383b7076a0ee418d88a10bed0196222887706e60dec18083b5077206dc3a887130e9e1d6c03282f7063619920dbc14d0c0205341b9837b06020f141db83c1076a0ee417d82a7058e06dc18d85ff115e0bc20dbc37306f60c041db83b507721c843b787810f0e06dc17a85f50bfe17840f0821b0bcd0bee0a683b507720bec1ff87848ccb01fc2ff4445800a0edc1bd8373076a0ee434386910d321a8c0a6831b0bee21c412383010e3e1a5a080c1a1000a0ed408080d5068a091c33284450d0519960378664888b00141db83b910e2233c34843ff84d62342080c6e1034203541238101000a1a7c459874a8203040413587048203234c08042a3800a1a120d0c0fd076e1cac387801b0cce1cd410686fb034200c435b80050d1201bc37283c507821cc41ff802b03aa0afc43941a18e561cd4106870f00360fdc1fc847d08ea111422f82a303421cc2151c72b0e6a083415186e48d6f21b42f5c5eb0e590ffe1bd83730e520c041ff88948d5301ac01241a1848e1ca40bc83ff0341199e0028689076a1bec03780d5068a19960d180268bd700dc35740fd81fa03e407b871281fb03f439344418e8e09ac3a5431788821b7a002c317000a1b9c00288b4862f0c5c00286f688830c6c36943ff8e6a0bdc3874317869600143778317069600141d6c3c5076e0f0c35481fb01fe1bb207ec0fd0e1d0c5e1a5800500aa0f141e186ed03f60784279426d812e1bca103c7130eb60edc1bd8373076a0c043a782f70cc9066606c856282030edc1dc85f881ff07a427440fb8122024c3ab40658eb61c4c1db837b06e6066418082f70ccd001600283b70a1d00161dc86b7000a019401c816b042d019644c86b7000a085c44c8005020203fc136875b040e03ec032426d8772079447040ff800a09b43ad8207113203fc032c1010d6e001400b874f048e1b5c3aa803f011e019444b426d800a083c1e283c3076a03541a281a311321acc0fd87590ea207a40e684da82031adc00281011132085e1db875310da1c02080c00511ba005c35b83b7054e0aa40da820302f2066c220848d089a0862002c6b7000a00cc01c83b70d7221b435540d586f60dcc1da88d680af083c1a940058202053435b83b7000a015c06a8763048e085c0f28779040e1c5210bc6d902ba0dfc1b983b90e2e04f40efc1230b35)) (q (ReplayFast.packedGroup 6 0x7ca35ec2570d79189e1458287051a189a369c28d0c5911be237847105ce0a7c369811c8dab095c35146d386ce08da31ac325064618d21d2c04908ce0e92368c30307451b3620f82e7053e09141af82368d830ca425246bd80921a8e23386a28d770ebc166832310fa0b7235cc2d10d6f0e6c1c343e787720f9a1d2c5e707491ad614c818f01f91ace2a483a48d630ecc22946af852e0f8410f82be8d5b01741254369821a0da424246ab87020dd412446a78316126a351c3a5046b120420c84550469158e2b183a68bef090411e8481111217dc1d1469f80920232213c427046d179e2f384808d37121434cc43d02e51a5e0b988c907451a4612b823888c7118c1d3468f82a221ec45d468b85ce046a344c049023d08d611a868186ce046a25bc8c5074d10161458404895b099425644a586061292250c22f07e900460088680892b0e3425040ed87c203b2227c32d0929112e24183a288870b4c19881e485fb20f4422831b104d09462258804830f0a04447417587360bf2009c1bd03de004c01b820302ea12dc22188a304a2113c0c38259042512961c782cb094a0e8a343c04107f91a160e3875c8d070e0406c410185320402340c0dd005d199e173811e88670e8c219811a8ccb0cac057811f091a0b8a300c22b086111d613e84748bff0a6410c45f786b6046a2fac2d103c917ae1c08375049d179e20c811e8bcb0a641fd45e1835e20ca209c22b0532104a2b1c4810a8f106408c4519815a22ea277c4c50f2513ae19b8156898f0b741ae823c898b06d40e0882e87bb123408c4397872e0f7225dc41902350c5e18b88bc896f05d40d5819a80b7023c02d44ad87ca0e9a255c0450092151a252c48108d20b6a202c02d08091286115849f873a0e1a24ec2cd05b5119e1ac835b08cd126e168815689330e741244405811a101411b42ff85a2068c17f4497852e125a22fc32d08bd125e19c8478892b0ca419284b306fa12da249c28d050213a2077c0ef01d20cfc05a448f85ba1236136841c890b043408d40038736000a23ec309061e146220dc41b117511e610f81fa88ef1ff43dc80850fb1117e193832b08bd11d6113823482cf0a440b34473808a11b602484a488cf08d422cc11b062f0b9c22d4167845a0682093c467024e017c0b38459062e14a222cc07100da1162235c23f04da0b6a233c4d902be131a232c2d1070d118605a80f088bf13bc1be84ea88b320043ee80850f79049e26c84c700a6049a229c10f08ad114611781a0824f0e44089815f024d11362138232889702143e040e388320904071811e888b219c1d1444183d2079c3d6443f886a05c221ec889086d10ee14a83da88630a5407e442f866e0d4a216c88d06ea0792213c29f04851086148822d03bd104e0c780d8826f0e7409b4411831a103e11580fe88170f8445f440787020ffe0c9815687fb0a541fdc22b03bd0fe60c7812287ef09d412143f5873a017412643f3831a221a1f6c22d03310f9e0ac83da878709f41e143e5919205c20a8c10f02a10f1646283a48787089c13842c585260682160c2c507960b021dfc22f051e0a940cc4347868e0f6a10cc22b01f9008e0e5802307da094c10c4333866606da1bec32f06f90eb6169815687570b2c17043a985aa06da1cac22b11250df616981b686e70cbc0db42178802085a1b6c3d7079a0d4a1b4c229082d03b6110835281d303b41eb80e886a30ba40b8431f80ea009218ec06d009504ee1ce813c826704cc1bc813a80b700fc02d43178712220a011c0170045067600e819c833700740cd419f803a067a02dc01900b5016600c805884e30ec4138426f876209ba13dc3b104f505461d98150829f0ecc0a74301871221e217dc485084d0bc6242846a8483125412042ed892a102a175c48d11950ba621e843a85cf10f421042a3887a1042150c46708c90a7e233845884ef119c225427588ce103a139c47708e509b623b846c8453127c114421b8862086a129c43108a10946247843e848b12741df424389360efa120c493077d08fe24c83be847b125c1df422988f20da210dc453045100261f38008842f0f940044207807e006444f41e587160ba20efc38d047d06de1da831e83670edc13a41a1876e09da0ccc3b704e5055e1c582e682a70e2c176412387160baa080c38d048903fe1c6824081fb0e3411e40d9871a090a06ac3b50639034e1c483aa81a30ee40ab40a38772054a041c39507b90206034805e80f71efc04287de80ab0a9c117827680631184217400791320002002c1d5049d00060008007000a1a0c04186e0800300c43a0803101a20002018c0310002015403d887706fe0dcc09b842d116e110203dc36d06e60f0403d83a9029101560188001000e001404080550d1d02061db83c107860d44040405583ca0dcc1be80bb025e094a018c001000e01540188083000a1a6437a86a280ab0004003800500aa020c34c4055800e0004018805501070af41bf8373017621dc09b4055829a00141a5869b078a0f0c1dc868103f607a4265403180020014344802500f61c92000c7010e0a0004151803101aa0edc0148221054d00c646d80018002001c1bd837305461da402a82fd0179000e0d1824e80031c04382800703ca0d2c08486fb029a03640008707006e1aaa000c14d01f2035c051809100620fcc1fa848d091e) (q (ReplayFast.packedGroup 6 0x15d401682510d4a0fda183c04906760274351825b09ba03b4081869b01c6130439484ce84a300b434f407b80f61c9c1288303861e141a128c07b0e4e0c0c12883fd0822141413084dc86070df42858511060613d210ec30709b901ee03d821c8607012418d407b80f61c9c0b384e7074a012435e831b077e0c0a1d2c727061213ea03dc72706fa059c1cf85f5014a0e9405883af09ce11dc03d831b0632012428e841b02821ca426643a58e4e059c27384fd0d7a0e94181825b051e102c271421d82ce1c9c10e804909f1087610e807b08ee059c27387270632144c27cc30f09f1144e1d78243053e11441df829309e6147c28b81850d210cf6024871a83fb0cf40fe421d8e4e1c9424e830f0a3507de10e81f684a309443f044e785160a3414384e7092e13da288c2870502124c24b850486071c9c28a837d093a1444181851280f701ec401431b8e6e11dc1be83af06360c643f1823d1112047c05285f506891cde03d87d483fb0a640c781fc896b133c26581e109a912ce393830f061212cc2fa84b48aeb117c22785748e6b063410c41f7831607da2d4c3b70b511cce04e84768e630f34180472f87962232396c28707661bf2395c115110904ee08a834502762212394c11502a91c9e1cb85288e4b148c182851e842b00dc0f482148e330f2c180468b82b2028a0ffc21d07b20f5c0c581fe8d070a640c78683006911c61d78325051a09020fcc1f9088a11c41ad868a8be70ef4101c30f0e31044614082870be501660ac80f080870444021811a807b00f402c419f8406067a2a5c049071a140a1b2c391115a1b8a1abc3650231086e024854a82ef0cac1ab400982ee086c004446b859611aa144c32305111c8e1c883e48e430e2c1c6819689ff012427f471f910a049a38ec05d017505be0af80eb02dd1c6e145845686af02bc1ab4719815a0d5a38bc22b0e2b0e7402e824e8e2708ac1fa449d85aa127228ec51d0f751c2e19e81528183031c40e882b0182208a063c0c70196030c41040c79036031c40c46fb8516090237bc0490999147604287fe833b147405784b882f305e4104819c829f044c0a74547816a02c410bc33f02ad04a600c801b0251025609480950032085a1abc54706ae1bda2a3c547074515de024828b0d4515d61cb857b06120c3c2bb85750df302c42fa43df87be0c0236dc381034102560928129012a22c234cc6db05610de61c2837904990bde140824085e70bdc1798836833708240bc819a87db0a441f640d585aa0352320c0490909167e0c684ea84730a2c11c40d5866a035224ec32f0b3d0fe6145864083f30c8c24e4035867a0fe2008c035002107de0fc83d503ed0eee07086f881c71a6445e40e18776038407186fa8df3090411e843511121be40b94649809222f2308c18709bf222c45e43e587ca0e8a253c345069904de02e83f5070a04da251c4a704c2099425144a7894e099c26f45c3844e08da29dc53b0b85036e40e87c901b6209a301c3b3075e180a2fcc3b1076617e22f4c32d064e17a209dc3cd069d04d609a813b0291127e117849e8b5301540d9459f868603522a8c32508ad14ee2a882610a7504e605e81388a7b18140af85de8a77167c2d182570b5114e629d853904ca184229dc25f04ae14ea131c829108e05344064211850a0844158425d84ba14f41318648818b1e5c41580c510451bae38986eb0e15174602e81a5049504e61ce81388267017409945c38ba2170a389c6250cb2095433846eb84b6095c30d40c98dd62084064878e8dd7031c066878c84fb09f437546ef815e1bba02fc05f049d1c461d78656894b05f42524491830a060c306427f875e09fc24846f78dee0b7232fc32b015e08f4178c2f11112047c08c804106ca197c06c459786560c8c2cb46d986560c8c2bf413f827e105a32fc17d05c10a261d782888b0b0ec41d78584887b0ec41d7865e855705c421e811a83e30aac0f8458f8db2163a137c2a70499098e1318612827f117413740d3827e034a387c3af0cfd1c360d181da82eb068c0ba45f5866e17d2316c33703c915c62b8832d064a15fa2b8c62d064e15c209dc05d027511961c584648ae71c3419283270ae51c3631b832d0b11097612e853c8c33095c12d825f0a75097612c825d0c311c2e32582610c291c2632582650a9917462e882550b511c1e040886e8aa316ec12d85a28a7b154429e82550a951a4614186908bb70e441c785da8923124422e88628d031a04137470581560462381c2d103491a9e19e86a68e0302ac37146fd84821bee21a817285470a8c04646f981ba047a2a3c86909020d942a346f786b60f722f3c5e7074d1bd602083fa87cf0cec1f342a3881a0a8c444824506c2046a379c33702a503f614c80fc8cbb0a04143865c8de30104242422d845a0a4407e449b866e126a377c48f023d077e0ef84848ddb0a1c146863883bf01040ef46eb8c8609fc31846e9864a0c8c314464185020a1c32044458646111424e46e786560902144c87d093909f613e82890c6507ce04281f28dcb095c2e546df85161b7a22cc459047108a6086839304511236246811e88cb0e7423246d1871e1b42371c10d02311b8633382448dbf1af433546d986461b6236ec22106991b6e08180568b1f163c19583290af1163e2c7832d0c751b6619383250ae91b5e016824304ee) (ReplayFast.packedGroup 6 0x105c087841f04ea117408983b301060f6414084570116186c39a812503da0f0c325412581060f6439a813e8227020c3358057010e020c1d688bd083e0b9c13a848b0da2044c0c3865a8227044c1918083093a19ba089c057010e0eb428886b08223062c19840578106015c0ac85fa80af056402b80cb873e1382033c1490fb5015e1d6815901060444043806700ae05cc359843506b612ea02bc3cd07ae040c08980cb023e107c15080570561044e08181250bcd019e1d68159010604441ec82610bf2132403383950e6a040c26584d106521bf2033c3ad02b2020c08883d900f617e426480e9072a1cd405284cb09a20ca403340c784ae11d2043c1130082020c1d683d907f60fe4024864b0266010404383d907f609ac02083d907f6011423683ad01060104089813d07b20fec02480c70c9613bc02e83ad01060f5c0a780ad07e5053e45d82e70916053c112835900060e8c18783090c99053e45d841708ba01fc34783f904f609c414d831910ea06dc27140c780920f6402083fb0556044c1d6808307b201041fd83f90266011c02483ad01060f6402083fb07f2044c0ac80d7029e029407288bb082e107c20c845d04ea0a8421a80c7055605c40b9816102c607fc14d864308e6140403f829d07ea041c0448065044a07b413842ab810613da131c38f06120e8a0ffc2af041e0db2063c049018d053e1ec8041027a0fec041844309c60c9409fc1ff09bd04f609f8113075a0f6402083fb029e0c4c09e414f821e0e9c2b1848b014a0ba42748172827f0e7c04183d900820fec375413387661cb420d8103024b0294074411382b201041ec83fb0ded021e1ec804107f6056404386f681870f6437a408782be044c1c8808708321c8c0b8843705f6049406186e2810f057c21f4083875a0f7c0418409026604fc0af8113010e109421a8481118504fe02083fd09fd04ce04182ab0811020e0418159075a166c2e4861100820ff41354087822610641f8811b029e010403f83fd09dd020e09980870442087c20483b3075a020c11583fd0c0212740ca8041078e119408585110a4e154427940838266021c110826301061394281825b0a51021e1d6840907b20f3415f829b09b20ff402080870a1d04f630a83990c2d04ce09983d904c60f3402e804b07fa13b420483ad027a0f7c09f413d80ba012c1fe8472826704cc1ce824f070a05640b580bd027904ce05e84f509f20f641e682c702b20ff4180816b013210ac09944f9875a136420444f584420692277c0490c85136628183990a1d04fe14d84d90a9e04fc2a644d989b2097c1cc866889b3021c32143e3834a17aa1ccc07f00920e6209fc28100fe089c09f88bc810f01fc043426382b210240b5807b04c509ae02485c4813709ac105809a841b08341f1440982b21362043c281010e1034204888908ba1a02276c09905850c5e18b84748437011410d44e9820603a2273c2870c95031e063817088a70a2c024845289c719bc0d8865689bf18e40d886308733137c1cc44e18be206c430242a5854a1aba24fc0490bd90aae086815f0555114611782c487e71b7c32943ad87b21142183c38d060d0226143808886630cc41d641b5876e127a0d8c28b0d7906ae1f981b5037206c40d5879a87e70fcc27081c5037a1e82270c84903961e621f9c3f3109513762778834869305f402080fe8493068c1cd822b0491076e1fe822b069210c2037c1db00de092a21dc38d08750fce1f988548473012411c439980920a2c0434357831613aa1a4c2bf0e0e0b0a069c39901a50b761c888c6847f02b4033c23f048a09b4173835705b9006600c801700cd0d1e1a4834686bb062c38542db847a0d7416d44d586520c9433c44d38142205202cc33500b1133e19c83e110c910ee1f0843a81ab0d0c06a414d905a209c0a68806804300843cb43f3836a07043d14189865a1b5a080c18902010dde1ba837707e5133619a81b685d7081404b82ea81f303e445244c180f61eca0dac4c10f3a06d442644c1835206bc3d3425d84ba14e430c826704c21512259c5d702be17f2258c5990b16095c2c1444186de09321d2c045009214b218dc4410fd5087610e87f103d61ec210ec1ef03ce1eba064c0c900ba0872186c33b01e10c0e1c583d300730cec23040238072008a13ec54b0d8908761c481410d19054e0e3877e81930e240a4868c818b0324062413b8b520a9a063c5c502be17c203dc727073e054c1be8337061a01ec06b81090636087405e84d3027602c40a080c6843b01ec0a980d70df101ee3938153061a0df403d831306360e9410e83f709a908761fb830307621324269827d0936132c0be818d064a090c14f821c87ef1ca40b6868a874b02c4259431b8e4e0c4c0a9831b074a0c941fb447789c207dc27643f789ca07dc27943a586fa149a18dc07b06060c340a983b10a4617d4052841a84ff0c9413f430d86121c9a183c22b0d6d0c0e134851084fb132435384d2843b133437b85c282a71c9c187851e80f701ec027872702ce0c0c0b3807b00820c1c274851106fa142c1d7832502a602943704153866e059c39385f502a614240c6821c80f701ec13e83bf013909f6393827d061a141c0fb831309b90c361878726860f1c9c0fe83950a0e0c3426e427d84fa01ec1fe809c84fb13a403d872709ea09f402483070962)))) (q (q (ReplayFast.packedGroup 6 0x24163405f8722010e1d18481083207aa00ac043002a0e4403d83a3090210fc053828b00bd029e1c8807b0746120420c83af0c8204a2021c043067e0e4403d83a30902106400a80010c820e441d1848100bf11c43184043872201ec1d184810832010c02f8641075e1ba416e405f80f60024138404386760054000c295071a015c21d83e702d2000200ac3af00f6051c00a804304f6189c16e4043872201ec1d18481083208ac02182610ae6025416e404384560e4403d83a30902106404a821505ba0abc1b280a5078900560a383af0722017c030807b07461204243847f083209cc0b18627014e0b741928365090a029400a85f50c82010a0b1c3af00f60e441d18481083208ac04a82dd0642015c054c3650d2e029407540a787220e8c2408419075e029c31a82dd001212141188644814f0ebc12b86e905ba0024103409584f2077a021c10d08460ebc31580a90086029c167822905f205ec04a4147873e050420d412980f615c446340b9864a1582054c0b90c55017e0a380a9025214cc133825f04ca169c2e085cf072a0a54300805f0b6a1cd40be85d90d821752094c0a902c6155a054c0a90a6a02a40a3825f0b8a051c1328267015201ec09482cd052a1cd42d542cd83fa0ebc2d1831f0b620c941664129828e099413380a900f604a42d5860102fa0e5402f85db0746111424084710b6504a61d785cb0b4604a41918279059b231c1c7805f0b9907e614485d682df10841168143808205f40fc41298b96168c191805f043212942e640a9875e01ec1c880a90252058c0a18327118e0a2c2a64143872201ec1d1848108321904296412981520e441d7807b025205bc1d1848103fa0b3416e816702850b3619383250a5505be09480a9072201ec1d18481083205bc0f5c6f10bc905be1c883af00f6163c16e83a309020f1c222817d045a050e23882810a8104a60548391075e051c03d826704ca04a40a1829503fa1cd4157816703d6231a0a1c39100f60e8c24083af03fa15cc0a184710c11050e39a827905b904a61c8807b0746120420c842f028e01ec21540a980f6058c0a1843f07220e8c24582e9090210641b28485014a0024255838b067e11c4320853f052e015c0b783e70a6d00261c883a3090210642428365002a11fc211810d02520ebc19182cd088a02a437d82dd08f6010c140800883df04340f74143873e050c050844980f6205a21fc39100f60e8c2408419085f1bc41fe4163872201ec0b1442b84ca0ebc2148279053218d416e4163821a058a214c3910746120420c86f107f5109e3278425815a1b8a0a3c39f028e106e03d8840842316241088578882f0c9c192855a87c717a42b3428d85a20f8a0a7c1ed029d0626146818887cf0f841f3440b867610ea204c2870c8d101e14582810b710a0e2de82830b95100e143828d0c6d0fe605d82de87e30a2c36943eb85221cd21ebc2870b950f362e586bd0b790f1e1468542878b0634379430b861619043884271851609c21e1c3e10442042421743b38ca6097c2aa43ad875e1c4412b866e8753195412b866c8733173412b85be80bf0e6c0d1822b00bd0db62e9835f84ae171218fc287051a16c218cc28b050e16ea189c3270cf10c2e1d785dc85ff1b642be83270c9d0bee145828d0b590b7e1cd82fe858f0a1c1458644855f0abc2b583250ad90abe193832d0c1508ce14682810b5d067e0cf835f0465049619b812485570864148826e850b012c208427b8ae6095c2b84271851a18a2135c57d0362161a0f6c30f062607b212cc05701e1094e1e783c906a508960a484d2842b163c1204213832a1802103c285050618a20ffc3af0cf107c60d1871683b70a540ed41ef809210ca0f6c3090c3907ae140828d0c0d079e0f581ed03d2079c3e141ed906207bc3e241eb8f8e20ec0f58832827b0cac057813c833f11341ac83c4833701fc01687b68333101c0cc418b8c26124430f418787c21b720b1c0450865021e086808682c30a5415f4151852a102a0a7c14f0ce60c44311414f86160c1430f411b8d9a046c1b08367084d00f601e8028805f08040f4821307d600ba01ec03d017a02d4168854680c708bc153403d80f6053c01e80630fa61fe404287b480c71c74012403d8176053c0e981d7034e04840a887f510c2215c031803d080611240cd885a82a302f40d382ef02a205842018449033d0586090814f00b60094030803d0fad0546090814f03a6069c42c87ef00c62024103840304a6214c1008853042a1f2a0a7c31f004a01e440b413f8766181209ec28b00921b82061c2cb015a030a099c65904b219c2092c29708f1044e089863d065a1642089c32b065215ea071c5970b220c9c33b40c3860a0b7a01ac6b5070200d2045c86b03c207c202bc1590e62015c3028057075a1cc4334861100ae1cc402480c30cb1021e1c884328107069438b40578116015c08783b3010e020c1d683cd07ae22f420b845d0852038c089843306b20e3c287828100fe115c0a88271063219bc1d4866c82270c4c04540e3917a107c1508261050e1a64071408b80ae021c1d6808b022622f420f8275021e0ecc143818708ae185c1ec8735072a198c19486328227021c02b88bd083e09d40458083075a0fe40c386d50c85022e0418057075a022c03f85048117022c04183ad0a09022e0438057117a) (q (ReplayFast.packedGroup 6 0x1e940af80228017002c007878a80eb0b040ee8025057a01d403d87e7100e02143e440ed87c20afc1ea80ec82bf0814105885a801b003401141598626164a044c0870111007605783aa802f005c00e8792812b0254292414780f60bf429240ff831a10c2054c38b027e02a4387811505a606d2073c0a70322207a06ac3050cf9022e1a080e702e9020e1ca8082810f022c384404380f6060c000804301aa176c1d1848b05d2051c34540438086062c04382990852172407f859a810f060c16b808702b200e2043c18902f60e4404383a30dee122c0af83508317062402182930b5105ee18c817a8313010c0008183076a015c18184ce8307010c0c1829902ee10a42af4183830605dc2c581b10b05060e24b804282f70db408385c482eb0024070c0e10a3d05be024865280cf0284033415b80ae056a07dc435086e03ec12040ff8dea1842070c0e109e5010e070830f008616da070c329040500b601681e10f99026e11582aa8127024c04d405f877a0382021c0ad06c900de021805e801317d4004402f806e00ba004c16f02ea00241e280ff0106128a0b7c009078a05bc07f417580120f1407f839f02de020c112416f810604920b1c17d0de505562f683250bc500260a18008828f05740b8414380ae0c32004c00900f60e7c0a4814280131bcc0be81550c4e110c03d8009028d05561e181548013002413d83ad118d051e1d38481091611541748147047215c20aac62d024603fa0a3c627033e03ca0a1c05101b60e943f3413384560e7402e826e8253012c1fd412580960ff2091c05d0519041e0248467046a0e8207fc443000103ee1aa844a8117095c04540f3820a160a05cc3e30bd202e2053c0a70315033e14584e681830d0c16a817481530ec433440a7814e02a432840bf88be113c25740a982fe060c31e40a78302060c31740958972033c26b408b84be154a044c1330ab1017e0f384da808f064c02f8047039e070c0e4879a80ff087418d87e880cb0ed416a830680bf011c02f81c5037a1ea202fc79f0396213a023c04700be06fc0e087aa80bf1e9c0e38860808f214442681cd0f39010e26e80430bc21e52021c4c503521e42008c839104a0bd44224009871e0ea2000c00100121772000c01100020024021808905f5010e0218011024a00041d7800900f6011c03240018012010c00883af00f607f41fe804102ce08cc2fb83210002105a021c0090bae01ec00480110086017c03f8089854a101a03fc07b0012004402182fb00bf0ff40a18600808701ec004805f075e010c032c8c706b60cf42e2405f80f600441d7805f064600242eb405f8d0e17da008c06500be00440048319031e0a1c11682810b8d019602f83bd001201ec03282030505019614383d7050205bc2e3405f80ca017c008800900fe16ec1cf85770a761a9c1cc8263090210641ae80a50d1101fe02f800906be051a032c05f00120ebc03d8065012a0c8c11f406580be00241d7807b074e120412083230799017e00881fd0022002403d806500be172c144817d0bfd017e130805f06460e542d2406580120ebc03d84b700870c8c261401180120c7c008804300120db2021c07b001200441d784b7064a16b40d885b0802301ec0048043075e004420b88c7096e0d642fb804108421044207817d00ca167413085b080cb0ebc03f855d0b8e07840c4401180f60024021801100ca02242d8826108221672044c421075e0c9412188c70bee09dc1ac8411081e05f403f85c703c207cc13f407f875e0c94121827704c2022c2d04065875e01042fb8047864a12fa008c0d700f600241d784b7074e0c942408489091616c425e82ed05420ba4448817102e60ac414d8205012e03d408380fb05d610541f78011008e019404483ed0b5e01fc0b24011874e120417685e700220232021c009063e010a04ac6e50b79010e0048043075e01ec04a823f07990256004804300f6017e1d781f904560d242fb404386460c942d9400980f60d940558009021a01ec1c8805f086601040218049014d010e004839100f60e8c24084190dc6029408684330082010c04a84030d06190420440958012017c021839100f60e8c08684330082120420c86e3014a122415080a9012a037c03d8696812b0c842c481b10afe1a0c04a82af04c20842054c00900be0e4403d83a3021a10cc020848108320b7438085890b0a06c4210857e814f0ff42bf405f8722002403d83a309160ba41b280a5021a10cc02f804303fa0d0402481710d2e057c08185ed02b203ca021c009021a017c1c8807b074610cc2408419008601242134043872201ec021405f80f60d940528391073e017c34b85f50206050405f80c0812b0634091838101fd017e004805f09aa002403d83910746120420c84250c75017e1c8807b0746120420c84850082017c1f8830b05b9017e1c8807b0746120420c8469090608ac210840f012a05f416e82db087900561b182368013002400a805f015201ec05340a983fa125c1c8807b075e139c46383270b05017e03d805f0029029e1c881ee80bf015c19c83910151002600a8009092e0e4403d83a3090210641d7805f014e231c32082fe80130e4403d83a309160ba40948171001212ca094c01502520a5c1f3837102a904a603d801507220e8c240841900be029c320807b075e0b741918652814f) (ReplayFast.packedGroup 6 0x23c3428694811f06b40dd869281170c0c084407d87620bda03ac4630559015607780b5011603c201fc39f007e002c1fb80250036013a01fc02500360fdc01f404f819e180c02d80090902029420c8241011e01ec45d811f093e0554192825700e900fe30186050122114c32c4025828200041fb81690a7a01ec41640118022002c01282a7076e00fa012c01107ee0e5c29480bd02d6015400040118706085c1c283f70016045c153801b058a064c04e804f072e00440128149025a01f2048c63f064a19fa043c451013501d601e85e280e7016c24082410762143a018c1650062230202dc05b092e016c00580e080c70f64442405b80f60e9c039835500c6006c04381fd006a029404882610b1618e4376807500b50246039838f0a46018c0438035014a07f400d807306aa02440b3860f0cba01d402d856e810f018c00d807b074e01cc1c780a304c2029c043859500c219d2053c62100c215ba051c66b00c2162a043c24902ce0a9a031c07b074e01cc1c7839f0dd6021c1d4805d0346000c03186ac80eb22242418075023100fe117803e813702cc0ba40938292014404940998132026c300809c8137006c0a087bb001a006c40880a3102607a404d8813032a203c0df881681470034109822281371884021860c813300340ca408584962204126400d801a026410c83cb045a0e5400d83010109003602b800d007102660c680a0806f10841fe82a68037050c00d80b4804f0d0412c401b8036001c24a80370246009c04c8148806f009c115839d0822063421883eb063a09ba013c0110036001c24a822b007e015c09c809b052a0a6419f802701e21c0c11182e5006d026e00d8007092a0cfc02b809b006603c204dc007003608ac01f8139009502660698129073a1cba00dc37f00ae102c04c839702ce04cc00d409980ae0d040fe84608037045400d814902d6026200dc057066a03c404d838306fa006a050c0570071026e1da849505a60cd402b8460813301ec0a684b51079024e050821b0fb502461c581a305be0b44008812b025e06d4153824a80270ca40c28012811f22ec2fd407586b601ce03d83a2808f0b2c21280ad060a123a01ac03500110076246832b003900be300809a805b0a1c06e80df054500a6052802e801f1dac0d78760801b0b4c2cf400b892e003419b83e10052002c161829507fe003401482d1001d00a624b833707160034014802d00ae001c21d82b30326126c0d281ab09c900b624b83df01620024294400d86fa0cdc0c38221004a1c341a2400b801a0cdc1c583e100160ae415a8353069a001c047834680170cdc357800b04420aec023807500e605741ef837d0926015c03d80bf005a03ec0b8402d80f612e429284f1005a143203ac3370716001c15b407380ea0264039813680eb0cdc1f0800d00ea0d3c047c0e5016101d61ec83e1057e0884039834b005202ec062407387be0524038815b06f20342023c3ed033100361f08337085a17d41be8345001a0f84039400d86fa026410f80090bea003415d82b903650036387867d057208841f086690cfe0b3c2e8800d0bbe011c0ed865880e70cdc1a6405b865a08f202ac39d026900fe1c586b8802f02b400b403d8516041a019c38105ca036200dc4cd016d005e055852e8023005c03a8121004a01ec3e48797104e20f4403803301ee004402a87fb108a023c01f820c802301740d38025002e0b7c01e807500f6209c07b87970f9200cc403883d06fa006c1cb80550022051c17e8247095221044218265012501561be801705be0d1201ec07b107a1f241be8521018a0bf41a5847703d220fa00bc025034e02f417781a307f2048400b807b0f921e5c413883d106e201c01981790412111c451840100b61fec098882d012203e2012c03d0de618b40e985eb066e0d74004839700f6096401284b900e6036a01ec03d05be01541be8344810b01ec0a08001107a143429281e109e1015619b8187004a02c402b808503a60754275834d07020dec1c183750796221436d805504de0fd40934085866e061c042834d03ae13ac1c083830bd61c5438f408587820f2c02a824b0d5a01fe093816d01450046179801080eb01ec411406f8d961b241ed406180f605da023c22700920da2017c2e901d605ca00ac0df02e5004e08e846f083e0b8414f8014801b0e4c2ef400b808e01841f08161001601ec02787f68017003403d800a801b01bc017800d0026008e24d81a480271abc070400b80de1abc017817500160cc405a400b8d5e0f840b082bf051e0034014804700c201bc154804f09821fb403f87f30fea1e2c00587ef0c0e182c0f18013004501be35783e1001a05840c9404787c20034357802902c2011a030c3e102c200340248614805f0f7c00683e102c21abc037800d0c4a1abc017817f0c7d00be1f082bf051e19a41f08161005e003415f86af09fe09e4030845b0b8601be3098029008d01860528666805f00341f082bf051e0f641ea81610d5e00bc1ef80a700c218f43308651044e012420280f10b21018635783e102c2003401783df09ca0c4405680e6805f0f8400682bf07aa17d40f2800f834a1aaa006c2c101320b0403a80ed07c205841548061021201bc06b81a703a601ec027800f09821f343e787d10f120804006400f8016003c3fa80851015003e017885d10be))) (q (ReplayFast.packedGroup 6 0xc04c80090002010c01880610036010403c401b872e001c0008289001e0fec03483b108d601ca002c397000a050441f400d872e001c01e4009800e0e5c04c803e800f001c1fe83fb00d200241cd806d000e0fec11583d9000a01fc12640098006001c1fe833707f6104c1be83cb0446129a003c005072e050400380810891001e0058007000608ac09d8084800f001c11d83d907aa00140ab83830e3d001e001828d04760f540ab4003800a000c0c687350b3e0f641bb83830e3e00ba001c007049200dc00382490456000c0d1800501021aa40a881d9047604ea003c39700b200141ca800d007e011c0004005872e001402d8045000a001c1fe8066800f012c002c005073a08ac032801d00ba0a34004801b07fa0fec1ea81b700aa1cca002c00700ca007402e828d04560e74002810b00a2010402181fd003602fc22b4065803a08ac07f873500d20194036871280cb0a1400ec01d053201a41ec801b0e5602dc0328033002a00c401e819a80cb1c6400ec3fb003a034c025401d80860074000801b0456013432f8032803b006c00083fb0082019410c817d009607c402c801d006501961fd8041022a08ac03a82c900ca006c019406580860004115832b0dde02bc0a782f100ca01da00bc049002d011e023802080f70e041fa4079806600c4030866480ef00ec11e4035815600d203ac39d001101ce24e805880e30c44272406f84aa1392036c269054d01ae0d0850e80d30a442874063845e143a012c3970049010e021828b003101860c084e48003000433d405f8002024a02dc0010ab10166000867c80ab000404a405380020352028c0010151013e00080e2809b000409f403f8002044a01ec001033900ee000870e806b00042c04033800212e2018c0010c7d00ae0008670804300042ef40198002196200bc0010bdd005600084d6801f000433f400987720454002400180020df402980310166003c00480ab002a00641cf80510956047c3f282e7028a122c02d401580620132004c00f0062002400c858d0afa0c2401e825f009a14ba007c031016605d40048019001e00542408419006600842b288bd117601140418016804302cc0ba8395073e00240a784e50002006401a802b02920084297403582ea003c08a8058806700c40598175072a00542408419001e0e7c004814f000202ac382881d021601640a4403186fa0002004c49d000300d401d8055001200c40fe8009000200ec06585fa8003000402d84810832192428140318002016c2408419007e02e4018804e8013015401d803507ee002401981b10ae500ce000805b090211540fb845109ca143c12d804908e9002601a83f70002016c24582e9001207f407940098002045401a83f70772015402d8481083200242b880a5023e010424a80630065015601d803500be0154058800880ab000402a845100e5015601a803b00a9017e000805b09020fdc01f8603048201560fe80ce8077002c01ac03500a600ec0074035806a010e14081670a1d00ee02d8483003207fc0ac823c806b0064329807b00aa00f2018c8bb014a00d200cc2d7016a006408180430a92016a00cc0e90032010c02d84810832146200cc0610ad217cc16b805f008601840188019010e143a00cc05b09160ba424482a107d201ec090814b003214c2018c2d700d2028a00cc265056212b40b9803b01ea01d400c8097053a00c2034c05f024a0efc28782810762010c02d848100be1b9c021805b090210641d280ad023d017e16b804c80b3019404140558766013602680530166125c0ba404d809a014e02b8054809b013400780530536128428783f300b6120422a80610146160c02480c680a70134007805b09120a8402980a300c2033c1cf84b10559014e02d848b05d20414135404d801e01741ce822b02ce09ba016c02d07760a8a016c3bd00be02342068275111210e408f802d02e5005602d8014803b02bc00e4005800a0e1a00fc2930a1d0056007837d0001003e02185d7001e00540ba80a505de11f41b24015801e0bbc1c880150902007a00ac1210086005400782ef00020e4420c86e3090a0294020816f00b2040425981ed07c900560908043001e0bbc2c984510a1e0134240848b083201f417480150dc501361c8801f88fa0e8a007c1210002127409080430ce900162a5807b000a003c1e883d307920f3c037400f801e0e3403c8050800b007c026800f01160dac1e483cf06de09f4035800506a501361c6804d04f9007e3a684e50e421d0c0e18748801f003c04e822100a60f4409d400f803e01b403484e500e206e40e5800f043e1d9200fc06900e2007c04e406d8116094c1b5806906de014c2728071037201b400f824e80db152c1c6838904ba091c363806d0e8901c627287210d26023c35040698d3a0e2c1c68069032e1d7a034c15309c9003e272838b071a0644007405380ee014c272806901360242034c72100a70dac1b7824d00ee022c029873d019a1dfa029c09d044201a402980890a9601c2044c389071a0222034c6ff013a01dc053874900d213940dc801f0e8901a6110809f00d209f2053c36b088101de1b5836f01920932038c07100ee01b436740718d8601c435f409d8116094a047c1c3038e1a7200fc4e501360e2c1c681d1032d003e00f808f001d026e0e781c50ec102460a9875e811f) (q (ReplayFast.packedGroup 4 0x240188329064a003c0004009801200041958033014200260058009001a04441ab805f004a004403d400d801a003e1be800e801b00241fb8019002a002c18a8049001a01bc015400d821e00240088025077a0c5c22c806302fa008c24c400980660c9c00782d30665001e001800900160004003801b043e0ce40058001008600cc00c8005023604f40be83b10019001e004800b0002001c00180310042010c08680330032001405780128013001c0108003000a000c0198019003a0024031806a803b121420f82750086002400f82510061002602183b1005a00aa003c0070012010c028801d06fa003c1938032803b000c12184570dc20a7c1b380a5006a058c11b40098086000401e811f083a22241368009098e006c000400d803e07d2004c03d023e1074136800100121b8402782d9018601c40608058801300ec24e8052800f000c002c0490031000e1cb80070002000c038800500ae001c01c4005800e02cc1cb80070002000c115800502fa018407e8030800b00740068397000e00040218005001221fc171836107b900161cb8043000e0004002820f003a003435d800f065e0a640fd401d872e001c013809880370cac01940058036001410f839700860a640038001000617fc0be8289001e12740d2837302761aaa00dc397000e) (ReplayFast.packedGroup 1 0x3970006001c1fb804d0676010c000823d048a22240028017023e015c01440058002010c00286b08003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14088 : (runProg 6 (evenMask 217) (s14088,get4 s14088 0) p14088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h69 h78 h84 h90 h96 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u20 := (R (R (R u69 (R Z4188 u63 63) 69) u84 84) u127 127)
  have u26 := (R (R (R u69 (R Z4312 u63 63) 69) u90 90) u127 127)
  have u32 := (R (R (R u69 (R Z4468 u63 63) 69) u96 96) u127 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s14088 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7298 u16 16) u77 77),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1981 7),Z3427,(R (R Z5580 u63 63) u127 127)⟩,⟨Z615,(R u62 (R u14 Z2358 14) 62),Z3859,(R Z5956 u70 70)⟩,⟨(R u7 Z1149 7),Z2665,(R (R Z4585 u63 63) u127 127),(R Z6316 u16 16)⟩,⟨Z1724,(R u121 Z2961 121),Z5275,(R Z6700 u108 108)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z7578 u28 28),(R u20 Z161 20),(R u20 Z161 20)⟩,(R u120 Z2073 120),Z3570,(R (R Z5697 u63 63) u127 127)⟩,⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R Z2425 u63 63),(R u69 Z3918 69),(R Z6022 u116 116)⟩,⟨Z1341,Z2772,(R u69 Z4696 69),Z6448⟩,⟨(R Z1791 u43 43),(R (R Z3092 u58 58) u64 64),Z5446,Z6864⟩⟩,⟨⟨⟨Z440,(R (R (R Z7764 u28 28) u108 108) u116 116),Z440,Z440⟩,(R Z2186 u108 108),Z3642,Z5761⟩,⟨(R u20 Z971 20),(R Z2502 u108 108),(R u69 Z4340 69),(R Z6108 u77 77)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R u126 Z2818 126),Z4851,(R Z6536 u28 28)⟩,⟨Z1831,(R u126 Z3195 126),Z5469,(R (R (R Z6942 u16 16) u70 70) u108 108)⟩⟩,⟨⟨⟨Z546,(R (R Z7844 u108 108) u116 116),Z546,Z546⟩,Z2259,Z3756,Z5826⟩,⟨Z1092,(R Z2585 u58 58),(R u69 Z4496 69),(R (R Z6236 u16 16) u77 77)⟩,⟨(R u32 Z1555 32),(R u57 Z2944 57),Z5224,(R Z6622 u116 116)⟩,⟨Z1879,(R u126 (R u120 Z3304 120) 126),Z5527,(R (R Z7078 u16 16) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z7381 u77 77) u116 116),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1990 7),Z3451,Z5656⟩,⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R u62 Z2365 62),Z3863,(R Z5984 u85 85)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R u20 Z2675 20),(R u69 Z4632 69),(R Z6340 u16 16)⟩,⟨Z1749,(R u126 (R u121 Z2992 121) 126),Z5294,(R (R Z6729 u70 70) u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R Z7683 u85 85) u108 108) u116 116),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R Z2105 u43 43),Z3589,Z5711⟩,⟨(R u26 Z873 26),Z2454,(R u69 Z4036 69),(R (R Z6040 u70 70) u77 77)⟩,⟨(R Z1365 u28 28),(R u62 Z2789 62),(R (R u69 (R Z4732 u63 63) 69) u127 127),(R Z6468 u85 85)⟩,⟨Z1819,(R (R Z3118 u108 108) u116 116),Z5452,(R Z6876 u116 116)⟩⟩,⟨⟨⟨(R u26 (R u14 Z459 14) 26),Z7798,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,(R (R u107 Z2236 107) u108 108),Z3651,Z5772⟩,⟨(R u20 Z980 20),Z2507,(R u69 Z4376 69),(R Z6162 u116 116)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R u120 Z2913 120),Z4864,(R (R Z6554 u28 28) u108 108)⟩,⟨Z1835,(R u126 Z3200 126),(R (R Z5487 u63 63) u127 127),(R (R (R Z6999 u28 28) u70 70) u116 116)⟩⟩,⟨⟨Z573,Z2295,Z3776,(R (R Z5837 u63 63) u127 127)⟩,⟨(R (R Z1123 u70 70) u85 85),(R Z2608 u116 116),(R u69 Z4524 69),(R (R Z6256 u28 28) u77 77)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R u57 Z2948 57) u58 58),(R (R Z5234 u63 63) u127 127),Z6644⟩,⟨Z1928,Z3337,Z5538,(R Z7146 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7447 u16 16) u28 28) u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,Z2041,Z3458,Z5665⟩,⟨(R u7 Z719 7),(R u126 Z2380 126),Z3873,Z5996⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u20 Z2682 20),(R u69 Z4652 69),Z6408⟩,⟨(R Z1759 u97 97),(R u57 Z3022 57),Z5301,(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z7742 u28 28) u101 101),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z2149,Z3613,(R (R Z5716 u63 63) u127 127)⟩,⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R (R Z2480 u16 16) u64 64),(R u69 Z4224 69),(R Z6060 u70 70)⟩,⟨Z1384,(R u126 Z2803 126),(R (R Z4783 u63 63) u127 127),(R Z6484 u85 85)⟩,⟨Z1823,(R u62 (R u57 Z3130 57) 62),Z5457,(R Z6896 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z492 u66 66) u78 78) u90 90),(R (R Z7813 u108 108) u116 116),(R (R (R Z492 u66 66) u78 78) u90 90),(R (R (R Z492 u66 66) u78 78) u90 90)⟩,(R (R u107 Z2240 107) u108 108),Z3696,Z5777⟩,⟨(R Z1044 u5 5),(R u121 Z2535 121),(R u69 Z4400 69),Z6184⟩,⟨(R Z1472 u30 30),(R u120 Z2928 120),Z4887,(R Z6580 u101 101)⟩,⟨Z1845,(R u126 Z3205 126),Z5492,(R (R (R Z7032 u70 70) u108 108) u116 116)⟩⟩,⟨⟨Z578,Z2320,Z3783,(R (R Z5852 u63 63) u127 127)⟩,⟨(R (R Z1127 u70 70) u85 85),Z2619,(R u69 Z4548 69),(R (R Z6280 u77 77) u108 108)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R u121 Z2953 121),Z5258,(R Z6656 u101 101)⟩,⟨Z1945,Z3380,(R (R Z5550 u63 63) u127 127),(R Z7158 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7491 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z2055 u56 56),Z3564,Z5691⟩,⟨(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96),(R u126 Z2391 126),Z3877,(R Z6008 u101 101)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2729,(R u69 Z4676 69),Z6432⟩,⟨Z1765,(R u121 Z3048 121),(R (R Z5312 u63 63) u127 127),Z6856⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z7753 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z2162 u58 58),Z3618,(R (R Z5737 u63 63) u127 127)⟩,⟨(R u20 Z926 20),Z2489,(R u69 Z4248 69),(R Z6084 u70 70)⟩,⟨Z1391,(R u126 (R u120 Z2812 120) 126),Z4839,(R Z6512 u101 101)⟩,⟨Z1827,(R u126 (R u121 Z3157 121) 126),Z5465,(R (R (R Z6934 u16 16) u70 70) u85 85)⟩⟩,⟨⟨⟨(R Z517 u43 43),(R (R Z7828 u108 108) u116 116),(R Z517 u43 43),(R Z517 u43 43)⟩,Z2255,Z3713,(R (R Z5788 u63 63) u127 127)⟩,⟨Z1079,Z2572,(R (R u69 (R Z4420 u63 63) 69) u127 127),(R Z6212 u101 101)⟩,⟨(R u126 Z1535 126),(R u57 Z2940 57),(R (R Z4903 u63 63) u127 127),(R Z6596 u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),(R u126 Z3209 126),Z5499,(R (R Z7070 u16 16) u85 85)⟩⟩,⟨⟨Z586,Z2348,Z3833,(R (R Z5859 u63 63) u127 127)⟩,⟨(R u7 Z1143 7),Z2637,(R u69 Z4568 69),(R Z6300 u16 16)⟩,⟨(R u1 Z1672 1),(R u121 Z2957 121),Z5264,(R Z6672 u101 101)⟩,⟨(R (R Z1973 u70 70) u101 101),Z3386,(R (R Z5565 u63 63) u127 127),(R (R Z7186 u77 77) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z7301 u16 16) u77 77) u101 101),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1984 7),Z3430,(R (R Z5583 u63 63) u127 127)⟩,⟨(R Z625 u5 5),(R u62 Z2360 62),Z3860,(R Z5968 u77 77)⟩,⟨Z1182,Z2668,(R (R u69 (R Z4588 u63 63) 69) u127 127),(R Z6324 u16 16)⟩,⟨Z1726,(R u121 Z2962 121),(R (R Z5276 u63 63) u127 127),(R Z6704 u116 116)⟩⟩,⟨⟨⟨Z163,(R (R Z7595 u28 28) u116 116),Z163,Z163⟩,(R (R Z2078 u72 72) u103 103),Z3572,Z5700⟩,⟨(R u1 Z823 1),(R (R Z2427 u43 43) u63 63),(R u69 Z4004 69),Z6028⟩,⟨Z1358,(R u62 Z2777 62),(R (R u69 (R Z4708 u63 63) 69) u127 127),(R Z6452 u85 85)⟩,⟨(R u107 Z1799 107),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5447,(R Z6865 u108 108)⟩⟩,⟨⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z7766 u28 28) u116 116),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,Z2187,Z3644,(R (R Z5767 u63 63) u127 127)⟩,⟨(R u20 Z974 20),(R Z2503 u108 108),(R u69 Z4348 69),(R Z6110 u16 16)⟩,⟨(R (R Z1443 u90 90) u96 96),(R u120 Z2852 120),Z4853,(R Z6538 u28 28)⟩,⟨Z1832,(R u126 Z3197 126),Z5471,(R (R Z6993 u28 28) u70 70)⟩⟩,⟨⟨Z550,Z2260,Z3760,(R (R Z5827 u63 63) u127 127)⟩,⟨Z1095,(R Z2586 u58 58),(R u69 Z4500 69),(R Z6244 u77 77)⟩,⟨(R u32 Z1556 32),(R u57 Z2945 57),Z5227,(R Z6632 u101 101)⟩,⟨Z1885,Z3322,Z5532,(R Z7081 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7390 u77 77) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1992 7),Z3452,Z5659⟩,⟨(R (R u14 Z677 14) u30 30),(R u62 (R u14 Z2367 14) 62),Z3864,Z5988⟩,⟨Z1235,(R u20 Z2676 20),(R u69 Z4636 69),(R (R Z6344 u16 16) u116 116)⟩,⟨Z1750,(R u126 (R u121 Z2996 121) 126),(R (R Z5297 u63 63) u127 127),(R Z6746 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R (R Z7695 u28 28) u116 116),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,(R u121 (R u107 Z2112 107) 121),Z3591,Z5712⟩,⟨(R u26 (R u20 Z875 20) 26),Z2459,Z4197,(R (R Z6044 u16 16) u70 70)⟩,⟨Z1369,(R u62 Z2790 62),Z4773,(R (R Z6472 u85 85) u101 101)⟩,⟨Z1820,(R (R Z3121 u108 108) u116 116),(R (R Z5453 u63 63) u127 127),(R (R Z6879 u108 108) u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90),(R Z7799 u108 108),(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90)⟩,(R (R u107 Z2237 107) u108 108),Z3677,(R (R Z5773 u63 63) u127 127)⟩,⟨(R u20 Z983 20),(R u57 Z2509 57),(R u69 Z4380 69),(R Z6164 u116 116)⟩,⟨Z1447,(R u120 Z2914 120),Z4866,(R Z6560 u28 28)⟩,⟨Z1836,(R u126 Z3202 126),Z5488,(R (R Z7020 u70 70) u116 116)⟩⟩,⟨⟨Z574,Z2310,Z3778,(R (R Z5842 u63 63) u127 127)⟩,⟨(R Z1124 u85 85),Z2611,(R u69 Z4532 69),(R Z6260 u77 77)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R u121 Z2949 121),Z5247,(R Z6646 u116 116)⟩,⟨Z1931,Z3351,(R (R Z5541 u63 63) u127 127),Z7147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7448 u16 16) u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z2052,Z3519,Z5670⟩,⟨(R u7 Z720 7),(R u126 Z2382 126),Z3874,Z5998⟩,⟨(R u57 Z1248 57),(R u20 Z2686 20),(R u69 Z4656 69),Z6416⟩,⟨(R (R Z1760 u66 66) u97 97),(R u57 Z3033 57),(R (R Z5302 u63 63) u127 127),(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7743 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z2157 u58 58),Z3614,(R (R Z5731 u63 63) u127 127)⟩,⟨(R (R (R Z912 u81 81) u84 84) u90 90),Z2482,(R u69 Z4232 69),(R Z6068 u70 70)⟩,⟨Z1388,(R u126 Z2806 126),Z4809,(R (R Z6488 u85 85) u116 116)⟩,⟨Z1824,(R u62 (R u57 Z3131 57) 62),Z5458,(R (R Z6899 u70 70) u116 116)⟩⟩,⟨⟨⟨Z493,(R (R Z7821 u101 101) u116 116),Z493,Z493⟩,(R u107 Z2241 107),Z3706,(R (R Z5778 u63 63) u127 127)⟩,⟨(R Z1047 u5 5),(R u121 Z2538 121),(R u69 Z4404 69),(R Z6188 u85 85)⟩,⟨(R (R Z1497 u77 77) u85 85),(R u120 (R Z2930 u116 116) 120),(R (R Z4888 u63 63) u127 127),Z6584⟩,⟨Z1848,(R u126 Z3206 126),(R (R Z5493 u63 63) u127 127),(R Z7051 u116 116)⟩⟩,⟨⟨Z580,(R Z2342 u101 101),Z3789,Z5855⟩,⟨(R Z1128 u70 70),Z2620,(R (R u69 (R Z4552 u63 63) 69) u127 127),(R Z6284 u77 77)⟩,⟨(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R u121 Z2954 121),Z5261,(R (R Z6660 u101 101) u108 108)⟩,⟨Z1949,Z3382,Z5559,(R (R Z7161 u101 101) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7512 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z2067,Z3566,(R (R Z5692 u63 63) u127 127)⟩,⟨(R (R (R Z806 u72 72) u78 78) u79 79),Z2401,Z3878,Z6012⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2735,(R u69 Z4680 69),(R Z6436 u108 108)⟩,⟨(R Z1787 u43 43),(R u121 (R u107 Z3058 107) 121),(R (R Z5430 u63 63) u127 127),Z6858⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z7754 u28 28) u101 101),(R u7 Z344 7),(R u7 Z344 7)⟩,Z2180,Z3619,Z5739⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z2495,(R u69 Z4316 69),(R (R Z6088 u70 70) u108 108)⟩,⟨Z1392,(R u126 (R u120 Z2813 120) 126),Z4842,Z6516⟩,⟨Z1828,(R u62 Z3181 62),Z5466,(R (R (R Z6936 u16 16) u28 28) u70 70)⟩⟩,⟨⟨⟨(R Z519 u43 43),(R (R Z7835 u101 101) u116 116),(R Z519 u43 43),(R Z519 u43 43)⟩,Z2256,Z3715,Z5818⟩,⟨Z1082,(R Z2581 u58 58),(R u69 Z4472 69),Z6216⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R u57 Z2941 57),Z5211,Z6600⟩,⟨(R (R Z1869 u108 108) u116 116),(R u126 Z3210 126),(R (R Z5502 u63 63) u127 127),(R (R Z7072 u16 16) u28 28)⟩⟩,⟨⟨Z589,(R u62 Z2351 62),Z3835,(R (R Z5862 u63 63) u127 127)⟩,⟨(R u7 Z1145 7),Z2658,(R u69 Z4572 69),(R (R Z6304 u16 16) u85 85)⟩,⟨(R u1 Z1674 1),(R u121 Z2958 121),Z5266,Z6680⟩,⟨(R (R Z1974 u70 70) u101 101),Z3388,(R (R Z5571 u63 63) u127 127),(R (R Z7255 u28 28) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7303 u16 16) u77 77) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1986 7),Z3437,(R (R Z5586 u63 63) u127 127)⟩,⟨(R u14 Z657 14),(R u62 Z2362 62),Z3861,(R Z5972 u16 16)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R u20 Z2670 20),(R u69 Z4624 69),(R (R Z6328 u16 16) u101 101)⟩,⟨Z1729,(R u121 Z2963 121),Z5288,Z6708⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R Z7596 u28 28),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,Z2083,Z3574,(R (R Z5707 u63 63) u127 127)⟩,⟨Z864,(R u107 Z2428 107),(R u69 Z4012 69),(R Z6031 u70 70)⟩,⟨(R Z1363 u28 28),(R u62 Z2780 62),(R u69 Z4716 69),(R (R Z6456 u28 28) u85 85)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5448,(R (R Z6872 u101 101) u116 116)⟩⟩,⟨⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z7768 u28 28) u116 116),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,(R Z2188 u108 108),Z3645,Z5768⟩,⟨(R u20 Z976 20),(R Z2505 u108 108),(R u69 Z4356 69),(R Z6130 u28 28)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z2877 u87 87) u103 103) u127 127),Z4861,(R Z6542 u28 28)⟩,⟨Z1833,(R u126 Z3198 126),(R (R Z5472 u63 63) u127 127),(R (R (R Z6995 u28 28) u70 70) u101 101)⟩⟩,⟨⟨Z555,Z2261,Z3762,Z5828⟩,⟨Z1113,Z2596,(R (R u69 (R Z4512 u63 63) 69) u127 127),(R (R Z6248 u77 77) u85 85)⟩,⟨(R Z1579 u63 63),(R u57 Z2946 57),Z5229,Z6634⟩,⟨Z1888,Z3323,Z5534,(R Z7085 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7393 u77 77) u108 108) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1993 7),Z3454,Z5661⟩,⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R u62 (R u14 Z2368 14) 62),Z3866,(R Z5990 u28 28)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2680,(R u69 Z4644 69),(R Z6348 u16 16)⟩,⟨Z1752,(R u126 (R u121 Z2997 121) 126),Z5298,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z7739 u28 28) u116 116),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u121 Z2115 121),Z3610,Z5713⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z2477 u16 16) u64 64),(R u69 Z4200 69),(R Z6052 u70 70)⟩,⟨Z1370,(R u62 Z2792 62),Z4774,(R Z6476 u85 85)⟩,⟨Z1821,Z3124,Z5454,(R Z6893 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R Z7808 u108 108),(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,(R (R u107 Z2238 107) u108 108),Z3689,Z5774⟩,⟨(R u20 Z989 20),(R u57 Z2512 57),(R u69 Z4384 69),(R Z6172 u77 77)⟩,⟨Z1461,(R u120 (R Z2925 u116 116) 120),(R (R Z4867 u63 63) u127 127),(R (R Z6562 u28 28) u116 116)⟩,⟨Z1837,(R u126 Z3203 126),Z5489,(R (R (R Z7025 u70 70) u101 101) u116 116)⟩⟩,⟨⟨Z575,Z2316,Z3780,(R (R Z5846 u63 63) u127 127)⟩,⟨(R (R Z1125 u70 70) u85 85),(R Z2612 u116 116),(R u69 Z4536 69),(R (R Z6272 u77 77) u101 101)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R u121 Z2950 121),Z5254,(R Z6648 u116 116)⟩,⟨Z1934,Z3359,Z5547,(R Z7150 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z7449 u16 16) u28 28) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z2053 u56 56),Z3524,(R (R Z5671 u63 63) u127 127)⟩,⟨(R u7 Z722 7),(R u126 Z2386 126),Z3875,Z6002⟩,⟨(R u121 Z1274 121),Z2719,(R u69 Z4660 69),Z6424⟩,⟨(R (R Z1761 u66 66) u97 97),(R u121 Z3046 121),(R (R Z5306 u63 63) u127 127),(R Z6843 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7749 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z2159 u58 58),Z3615,Z5732⟩,⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),Z2484,(R u69 Z4236 69),(R Z6076 u70 70)⟩,⟨Z1389,(R u126 Z2807 126),(R (R Z4812 u63 63) u127 127),(R Z6492 u85 85)⟩,⟨Z1825,(R u126 (R u121 Z3155 121) 126),Z5460,(R (R Z6915 u70 70) u116 116)⟩⟩,⟨⟨⟨Z514,(R Z7823 u108 108),Z514,Z514⟩,Z2253,Z3708,(R (R Z5782 u63 63) u127 127)⟩,⟨(R Z1049 u5 5),(R u121 Z2544 121),(R u69 Z4408 69),Z6192⟩,⟨(R (R Z1498 u77 77) u85 85),(R u57 Z2938 57),(R (R Z4893 u63 63) u127 127),(R Z6588 u108 108)⟩,⟨Z1851,(R u126 Z3207 126),Z5495,(R (R Z7062 u77 77) u101 101)⟩⟩,⟨⟨Z583,(R (R Z2345 u77 77) u101 101),Z3823,(R (R Z5856 u63 63) u127 127)⟩,⟨(R u7 Z1137 7),Z2623,(R u69 Z4560 69),(R (R Z6288 u77 77) u116 116)⟩,⟨(R u1 Z1663 1),(R u121 Z2955 121),Z5262,(R Z6664 u101 101)⟩,⟨(R Z1971 u101 101),Z3384,Z5561,(R Z7165 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7529 u28 28) u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u120 Z2068 120),Z3568,Z5693⟩,⟨(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),Z2403,Z3879,(R Z6014 u108 108)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2766 u101 101),(R u69 Z4688 69),Z6440⟩,⟨Z1788,(R u121 (R u107 Z3060 107) 121),Z5443,(R Z6859 u108 108)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z2183 u108 108),Z3620,Z5741⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z2500,Z4325,(R Z6092 u70 70)⟩,⟨Z1393,(R u126 Z2815 126),Z4847,(R Z6518 u108 108)⟩,⟨Z1829,(R u62 Z3191 62),Z5467,(R (R Z6937 u16 16) u70 70)⟩⟩,⟨⟨⟨(R u107 Z529 107),(R (R (R Z7838 u101 101) u108 108) u116 116),(R u107 Z529 107),(R u107 Z529 107)⟩,Z2257,Z3733,(R (R Z5822 u63 63) u127 127)⟩,⟨Z1088,(R Z2582 u58 58),(R u69 Z4484 69),Z6224⟩,⟨Z1553,(R u57 Z2942 57),Z5215,Z6602⟩,⟨(R (R Z1870 u108 108) u116 116),(R u126 (R u120 Z3301 120) 126),(R (R Z5505 u63 63) u127 127),(R Z7073 u16 16)⟩⟩,⟨⟨(R Z594 u108 108),(R u62 Z2354 62),Z3854,(R (R Z5868 u63 63) u127 127)⟩,⟨(R u7 Z1146 7),(R Z2660 u116 116),(R u69 Z4576 69),(R Z6308 u16 16)⟩,⟨Z1712,(R u121 Z2959 121),Z5271,Z6688⟩,⟨(R (R Z1975 u70 70) u101 101),Z3422,(R (R Z5576 u63 63) u127 127),(R (R (R Z7295 u16 16) u77 77) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1987 7),Z3443,Z5655⟩,⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R u62 (R u14 Z2364 14) 62),Z3862,Z5980⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2674,(R u69 Z4628 69),(R Z6332 u16 16)⟩,⟨Z1734,(R u121 Z2964 121),Z5292,(R Z6712 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z7650 u28 28) u85 85) u116 116),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u57 Z2089 57),Z3575,Z5710⟩,⟨(R u26 (R u20 Z866 20) 26),(R (R (R Z2451 u79 79) u103 103) u127 127),(R u69 Z4024 69),(R Z6036 u70 70)⟩,⟨(R Z1364 u28 28),(R u62 Z2781 62),(R (R u69 (R Z4720 u63 63) 69) u127 127),(R Z6460 u85 85)⟩,⟨Z1818,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5450,(R Z6874 u108 108)⟩⟩,⟨⟨⟨(R u26 (R u14 Z457 14) 26),(R (R Z7792 u108 108) u116 116),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,(R u107 Z2233 107),Z3647,Z5770⟩,⟨(R u20 Z977 20),(R Z2506 u108 108),(R (R u69 (R Z4368 u63 63) 69) u127 127),Z6142⟩,⟨(R (R Z1445 u84 84) u96 96),(R u120 Z2908 120),Z4862,(R (R Z6548 u28 28) u101 101)⟩,⟨Z1834,(R u126 Z3199 126),Z5481,(R (R Z6996 u28 28) u70 70)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z2262,Z3763,(R (R Z5831 u63 63) u127 127)⟩,⟨Z1115,(R Z2607 u116 116),(R u69 Z4516 69),(R Z6252 u77 77)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R u57 Z2947 57),Z5231,Z6636⟩,⟨Z1925,Z3327,Z5537,(R (R Z7135 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7445 u16 16) u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,Z2030,Z3456,(R (R Z5662 u63 63) u127 127)⟩,⟨(R u7 Z716 7),(R u126 Z2377 126),Z3868,(R Z5992 u28 28)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u20 Z2681 20),(R (R u69 (R Z4648 u63 63) 69) u127 127),(R Z6404 u85 85)⟩,⟨Z1755,(R u57 Z3020 57),Z5299,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7741 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u107 Z2121 107) 121),Z3611,Z5715⟩,⟨(R u26 Z882 26),(R (R Z2478 u16 16) u64 64),(R u69 Z4212 69),(R (R Z6056 u70 70) u85 85)⟩,⟨Z1375,(R u126 (R u120 Z2800 120) 126),Z4778,(R (R Z6480 u85 85) u108 108)⟩,⟨Z1822,(R u62 (R u57 Z3129 57) 62),Z5456,(R (R Z6895 u70 70) u101 101)⟩⟩,⟨⟨⟨(R (R (R (R Z491 u66 66) u73 73) u78 78) u90 90),(R Z7810 u116 116),(R (R (R (R Z491 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z491 u66 66) u73 73) u78 78) u90 90)⟩,(R (R u107 Z2239 107) u108 108),Z3691,Z5775⟩,⟨Z1032,(R u57 Z2518 57),(R u69 Z4392 69),(R Z6174 u16 16)⟩,⟨(R Z1470 u30 30),(R u120 (R Z2926 u116 116) 120),(R (R Z4882 u63 63) u127 127),Z6576⟩,⟨Z1838,(R u126 Z3204 126),Z5490,(R (R Z7029 u70 70) u116 116)⟩⟩,⟨⟨Z577,Z2318,Z3782,(R (R Z5849 u63 63) u127 127)⟩,⟨(R (R Z1126 u70 70) u85 85),Z2613,(R u69 Z4540 69),(R Z6276 u77 77)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u121 Z2952 121),(R (R Z5257 u63 63) u127 127),Z6652⟩,⟨Z1937,Z3372,Z5549,(R Z7156 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z2054 u56 56),Z3563,(R (R Z5686 u63 63) u127 127)⟩,⟨(R u7 Z725 7),(R u126 Z2388 126),Z3876,Z6004⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),Z2723,(R (R u69 (R Z4672 u63 63) 69) u127 127),(R Z6428 u101 101)⟩,⟨(R (R Z1762 u66 66) u97 97),(R u121 (R u107 Z3047 107) 121),Z5308,(R (R Z6846 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z7752 u28 28) u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z2161 u58 58),Z3616,Z5734⟩,⟨(R (R (R Z915 u66 66) u81 81) u90 90),Z2488,(R u69 Z4240 69),(R (R Z6080 u70 70) u101 101)⟩,⟨Z1390,(R u126 (R u120 Z2809 120) 126),Z4816,Z6508⟩,⟨Z1826,(R u126 (R u121 Z3156 121) 126),(R (R Z5463 u63 63) u127 127),(R (R Z6918 u70 70) u77 77)⟩⟩,⟨⟨⟨(R Z515 u43 43),(R Z7825 u116 116),(R Z515 u43 43),(R Z515 u43 43)⟩,Z2254,Z3710,(R (R Z5785 u63 63) u127 127)⟩,⟨Z1076,Z2560,(R u69 Z4416 69),Z6200⟩,⟨(R (R Z1499 u77 77) u85 85),(R u57 Z2939 57),(R (R Z4900 u63 63) u127 127),Z6592⟩,⟨Z1857,(R u126 Z3208 126),(R (R Z5498 u63 63) u127 127),(R (R Z7066 u77 77) u116 116)⟩⟩,⟨⟨Z584,(R (R Z2346 u77 77) u101 101),Z3830,Z5858⟩,⟨(R u7 Z1141 7),Z2632,(R u69 Z4564 69),(R Z6292 u77 77)⟩,⟨(R u1 Z1668 1),(R u121 Z2956 121),Z5263,(R (R Z6668 u101 101) u116 116)⟩,⟨(R (R Z1972 u70 70) u101 101),Z3385,Z5562,(R (R Z7168 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z7544 u116 116),Z141,Z141⟩,(R u120 Z2070 120),Z3569,Z5696⟩,⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z2423 u43 43),Z3881,Z6020⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2770 u85 85) u101 101),(R (R u69 (R Z4692 u63 63) 69) u127 127),(R Z6444 u116 116)⟩,⟨(R Z1790 u43 43),Z3071,Z5444,(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z7761 u28 28) u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z2185 u108 108),Z3633,(R (R Z5752 u63 63) u127 127)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z2501 u108 108),(R u69 Z4328 69),Z6102⟩,⟨Z1430,(R u126 Z2816 126),Z4849,Z6524⟩,⟨Z1830,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5468,(R (R (R Z6940 u16 16) u70 70) u101 101)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z7840 u101 101) u116 116),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,Z2258,Z3754,Z5824⟩,⟨Z1089,(R Z2584 u58 58),(R u69 Z4488 69),Z6232⟩,⟨(R u32 Z1554 32),(R u57 Z2943 57),(R (R Z5221 u63 63) u127 127),(R Z6614 u108 108)⟩,⟨Z1873,(R u126 Z3302 126),(R (R Z5508 u63 63) u127 127),(R (R Z7076 u16 16) u101 101)⟩⟩,⟨⟨(R u14 Z609 14),(R u62 Z2356 62),Z3858,(R (R Z5871 u63 63) u127 127)⟩,⟨(R u7 Z1148 7),(R Z2663 u116 116),(R u69 Z4584 69),(R (R Z6310 u16 16) u28 28)⟩,⟨Z1723,(R u121 Z2960 121),Z5273,(R (R Z6694 u108 108) u116 116)⟩,⟨(R Z1976 u70 70),Z3425,Z5577,(R (R (R Z7297 u16 16) u28 28) u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14088 ok14088)
