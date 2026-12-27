import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28170 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8456192011) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 8486421102795223040044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079625) (lf 1080969471202115648) (lf 16175079625) (lf 16175079625)) (node (lf 2056413) (lf 1130522265537675312) (lf 2056413) (lf 2056413))) (node (node (lf 614411) (lf 8486276978811053899804) (lf 614411) (lf 614411)) (node (lf 91882494582086001678942224) (lf 105560230330420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 1117009264277127252) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 828752500516749320) (lf 3178801) (lf 3178801))) (node (node (lf 10256777031044682629126) (lf 85769021243420) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823216705591) (lf 100062672142390) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305049) (lf 1130514566271811592) (lf 15101305049) (lf 15101305049)) (node (lf 3309935) (lf 8191327228716233981974) (lf 3309935) (lf 3309935))) (node (node (lf 14966579355) (lf 131948912263208) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 963886874261880890) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 1130494776270176282) (lf 131957436235950) (lf 131957436235950)) (node (lf 1116987274916986924) (lf 12752191550) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1597575) (lf 963886877550231636) (lf 1597575) (lf 1597575)) (node (lf 95669055742090) (lf 94565114265644) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916691) (lf 8412670170690432434248) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 1130512370872401982) (lf 3285391) (lf 3285391))) (node (node (lf 918820095354028164) (lf 85769020932124) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691405331) (lf 963886874261880884) (lf 3691405331) (lf 3691405331)) (node (lf 136903762043081) (lf 123152416637018) (lf 136903762043081) (lf 136903762043081)) (node (lf 3547567) (lf 999900281473581064) (lf 3547567) (lf 3547567))) (node (node (lf 1777815) (lf 1080958476085461032) (lf 1777815) (lf 1777815)) (node (lf 12953575609) (lf 7896107283534492270646) (lf 12953575609) (lf 12953575609)) (node (lf 1603336999258325028) (lf 138001058463756) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539321) (lf 96768029491236) (lf 3539321) (lf 3539321))) (node (node (lf 2617548835) (lf 900814488306352172) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 7114276922) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 1130494776941264932) (lf 2023669) (lf 2023669)) (node (lf 123154362794036) (lf 111063425695806) (lf 123154362794036) (lf 123154362794036)))) (node (node (node (lf 4630683653) (lf 136348502523994) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907620) (lf 864791188308672564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 8265096220299510841420) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 1130514570432561222) (lf 3293453) (lf 3293453))) (node (node (lf 1433759) (lf 918820090991296540) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 126450683035700) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 1080987063388291168) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424597) (lf 7453250294686092181516) (lf 3424597) (lf 3424597))) (node (node (lf 50031738724379) (lf 8456142888) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1008906379203444790) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 1103473178103300116) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 85765799510027) (lf 12349390886) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 8338730055520019054755) (lf 8412535047308448284716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 131949851967546) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 1130496976098770982) (lf 2040053) (lf 2040053)) (node (lf 1008906381149601846) (lf 130855440597066) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 319495) (lf 85765396955164) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 6040272948) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 1035944469373599828) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244315) (lf 16443490398) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 8412580074508629049372) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115755) (lf 1117019159478976564) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 1130485978969063432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3514795) (lf 108861583835156) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230797) (lf 918839882200645672) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182403) (lf 1035933474257109050) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676909) (lf 1130493676490096662) (lf 15906676909) (lf 15906676909)) (node (lf 117656804573224) (lf 12349423658) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 125355869642884) (lf 94566456180780) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 918839884214009920) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 1103489672254357546) (lf 16712130743) (lf 16712130743)) (lf 117656804573242)))) (node (node (node (node (lf 286739) (lf 963875882433953856) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 7896161321232462676012) (lf 26940786647049) (lf 26940786647049)) (node (lf 16107962572) (lf 1008911876761583680) (lf 16107962572) (lf 16107962572)) (node (lf 137455329968348) (lf 1130534360165761072) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1663115) (lf 774704906270769180) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 954873077803057204) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332425) (lf 1117010363385856086) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375413) (lf 828753600028393480) (lf 3375413) (lf 3375413))) (node (node (lf 84023517546408279781031942) (lf 1026906485403975708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251522628260181950494) (lf 7379562420672666271798) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 1130525561388253192) (lf 6913040483) (lf 6913040483)) (node (lf 3482023) (lf 972878684917268506) (lf 3482023) (lf 3482023))) (node (node (lf 1302685) (lf 1117015860944044072) (lf 1302685) (lf 1302685)) (node (lf 98531217821732469624815622) (lf 116555346772026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974385) (lf 138001058578458) (lf 1974385) (lf 1974385)) (node (lf 3892740107) (lf 13154844740) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 1335443) (lf 1080980466318344203) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369429) (lf 954873080621727816) (lf 48933972369429) (lf 48933972369429)) (node (lf 3514795) (lf 1130525565012131902) (lf 3514795) (lf 3514795))) (node (node (lf 253969) (lf 819740897981153308) (lf 253969) (lf 253969)) (node (lf 3557072917) (lf 1035944469373550644) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 126450951569498) (lf 15101272277) (lf 15101272277)) (node (lf 3211591) (lf 107761266884616) (lf 3211591) (lf 3211591))) (node (node (lf 1515669) (lf 3892740136) (lf 1515669) (lf 1515669)) (node (lf 1597507) (lf 8412670160794827784246) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 1130514566540247052) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359103) (lf 108862657576996) (lf 3359103) (lf 3359103))) (node (node (lf 6644097059) (lf 1008900880973856812) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 1035951066443415610) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007219) (lf 138001058660388) (lf 2007219) (lf 2007219)) (node (lf 131950724382772) (lf 108864805060676) (lf 131950724382772) (lf 131950724382772)))) (node (node (node (lf 11074084997) (lf 1035951068658057312) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 100061598367796) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 8265105227498765598796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 16845946950) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 1008892084880883740) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 8456454196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 1117015861346893920) (lf 14832804045) (lf 14832804045)) (node (lf 3424599) (lf 12349177868) (lf 3424599) (lf 3424599))) (node (node (lf 85232590957989897477251082) (lf 100064014286888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042021443) (lf 1035927976967716918) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720617126) (lf 1130500273425743892) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 963856091224653852) (lf 108862791794726) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 55528357437477) (lf 819749698637578284) (lf 55528357437477) (lf 55528357437477)) (node (lf 112163810721930) (lf 7896107289032050409536) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523817079) (lf 1130507971215212582) (lf 8523817079) (lf 8523817079)) (lf 1080963975456096310))) (node (node (node (lf 1368199) (lf 1026906483658653724) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 7114014772) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415255) (lf 8412724220483030745172) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211559) (lf 16846274670) (lf 3211559) (lf 3211559))) (node (node (lf 10182836931262867980292) (lf 9150449837458353291292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 483373) (lf 1117024657037197364) (lf 483373) (lf 483373)) (node (lf 123160269340830) (lf 1130494775062216712) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506533) (lf 130851816718356) (lf 3506533) (lf 3506533))) (node (node (lf 2080595991) (lf 105560230330408) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 105561572507706) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826572574827) (lf 134702523662358) (lf 69826572574827) (lf 69826572574827)) (node (lf 136348502523944) (lf 891813893100847152) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 56628540153895) (lf 8265006130714777223212) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832738445) (lf 954868680159297600) (lf 14832738445) (lf 14832738445)) (node (lf 1117028512710705334) (lf 1103500667370799146) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 9328869434)))) (node (node (node (node (lf 1106053) (lf 1116998270033264704) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1026926276613275712) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 138002266783818) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 80999653353768227677749252) (lf 900805692213329948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953275027628) (lf 1080973869248479284) (lf 131953275027628) (lf 131953275027628)) (node (lf 12691900407449987481672) (lf 9150593984532266614870) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3359031) (lf 91268592222216) (lf 3359031) (lf 3359031))) (node (node (lf 12282224791) (lf 1080949680932519964) (lf 12282224791) (lf 12282224791)) (node (lf 105565935550638) (lf 864791190053584950) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789635) (lf 1130485979237498892) (lf 15369789635) (lf 15369789635)) (node (lf 3506547) (lf 828753601907441700) (lf 3506547) (lf 3506547))) (node (node (lf 1843359) (lf 131948912394280) (lf 1843359) (lf 1843359)) (node (lf 127008023044291) (lf 117653784674362) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194289) (lf 1130514567479771162) (lf 16175194289) (lf 16175194289)) (node (lf 105557411659787) (lf 13557497930) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 1089541) (lf 1026938371845161046) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1035922479409578028) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 8412724213885960978504) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211529) (lf 1103490773510832196) (lf 3211529) (lf 3211529))) (node (node (lf 385055) (lf 819740900128636956) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 117653784674356) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 8456585306) (lf 16711950553) (lf 16711950553)) (node (lf 3342663) (lf 8191327221019652587528) (lf 3342663) (lf 3342663))) (node (node (lf 14564139157) (lf 117653515960360) (lf 14564139157) (lf 14564139157)) (node (lf 13356277955) (lf 8265105215404137693238) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 16442818572) (lf 1892455) (lf 1892455)) (node (lf 3473791) (lf 93469628776486) (lf 3473791) (lf 3473791))) (node (node (lf 11476967587) (lf 1080958476085526572) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 123153758814266) (lf 14564270277) (lf 14564270277)) (node (lf 2023603) (lf 1103490771363348516) (lf 2023603) (lf 2023603)) (node (lf 9060728884) (lf 118760409858116) (lf 9060728884) (lf 9060728884)))) (node (node (node (lf 13221601413) (lf 126453166194790) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 100062672109620) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 9150593979034708475980) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277077) (lf 1103503968053215306) (lf 3277077) (lf 3277077))) (node (node (lf 1812127763) (lf 1080949679992553500) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1117015860944044084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1117024657037197418) (lf 1826911) (lf 1826911)) (node (lf 3473755) (lf 8191029990041315360788) (lf 3473755) (lf 3473755))) (node (node (lf 86871888846986) (lf 117653516009512) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042086981) (lf 1116992771602710582) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 1103489670777962516) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1116978478823964700) (lf 118758396592166) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 88253503491431971867082756) (lf 963864884029112364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 9150485886046581620800) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 1103500667102363686) (lf 8523800679) (lf 8523800679)) (lf 105557411708939))) (node (node (node (lf 9740205138888510980100) (lf 774704901304713244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 900825483422728244) (lf 16040583343) (lf 16040583343)) (node (lf 8191327264458147414166) (lf 1008922873220038740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408169) (lf 7305577260705321746440) (lf 3408169) (lf 3408169))) (node (node (lf 117108525670547) (lf 8265096193911231774748) (lf 117108525670547) (lf 117108525670547)) (node (lf 532509) (lf 900819985864540214) (lf 532509) (lf 532509)) (node (lf 1843297) (lf 134702523547656) (lf 1843297) (lf 1843297)) (node (lf 3457383) (lf 972878684648833046) (lf 3457383) (lf 3457383))) (node (node (lf 6375596055) (lf 963886874261880872) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1026930672914726970) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833871) (lf 1130512368188047382) (lf 61030076833871) (lf 61030076833871)) (node (lf 94561892663303) (lf 7305793455477668479024) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 88859811120685952352403462) (lf 8855301941074556616748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 9150539929242110165056) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 16845717546) (lf 206716307161176) (lf 206716307161176)) (lf 7114014731)))) (node (node (node (node (lf 1597573) (lf 1117002667811340360) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 8412679162496524402732) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 1080969472141819968) (lf 6107586627) (lf 6107586627)) (node (lf 3219847) (lf 2007224) (lf 3219847) (lf 3219847))) (node (node (lf 112710479093893) (lf 85767947190300) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 1008918473160097844) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 1080981566769725526) (lf 14564384981) (lf 14564384981)) (node (lf 3522871) (lf 96766150443016) (lf 3522871) (lf 3522871))) (node (node (lf 1237141) (lf 864785690750451752) (lf 1237141) (lf 1237141)) (node (lf 105015575691422) (lf 864791191127326774) (lf 105015575691422) (lf 105015575691422)) (node (lf 1035953273856082082) (lf 1130494775330652172) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424633) (lf 828755800930730020) (lf 3424633) (lf 3424633))) (node (node (lf 15101075613) (lf 131949851967528) (lf 15101075613) (lf 15101075613)) (node (lf 1035945575462789254) (lf 1080981565829988410) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 974931) (lf 16442933274) (lf 974931) (lf 974931)) (node (lf 117656804573236) (lf 15973417070) (lf 117656804573236) (lf 117656804573236)))) (node (node (node (lf 4630585349) (lf 117656804900950) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1008916276150272072) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 16443277380) (lf 3326217) (lf 3326217))) (node (node (lf 1302667) (lf 819740901202378780) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 1080981565829988404) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1026943868799320160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391821) (lf 6272586616372495335436) (lf 3391821) (lf 3391821))) (node (node (lf 14564139145) (lf 126450682724392) (lf 14564139145) (lf 14564139145)) (node (lf 13624729795) (lf 1008906378532306998) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 1130485979774369812) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 85765396856839) (lf 96768163708966) (lf 85765396856839) (lf 85765396856839))) (node (node (lf 12013854883) (lf 7527091331768779194412) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 126452293746746) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795)) (node (lf 900819990092513334) (lf 118760544075846) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 7231862348606289805445) (lf 136348770959466) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243495) (lf 109955995090996) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 8412679184486756958292) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 1103512764146368586) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 7527136358968959959068) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1117018059967332404) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 1130480481410842632) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375457) (lf 7969876226739257507860) (lf 3375457) (lf 3375457))) (node (node (lf 15944730714125) (lf 7114014760) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 963875879145439290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177957) (lf 16845537300) (lf 16175177957) (lf 16175177957)) (node (lf 9060122664) (lf 7010555475006696325162) (lf 9060122664) (lf 9060122664))) (node (node (lf 125355869642914) (lf 1035922479140782124) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 918839883140268096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798647) (lf 1130534359494672422) (lf 7986798647) (lf 7986798647)) (lf 112155286781963))) (node (node (node (lf 1138699) (lf 7379472334386467536924) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 105559156588596) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 1035944470984310868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244331) (lf 82472499068936) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670533) (lf 963856088204754972) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 100061598400566) (lf 1564735) (lf 1564735)) (node (lf 23623114840) (lf 1103489669972656136) (lf 23623114840) (lf 23623114840)) (node (lf 3441003) (lf 7969849206241004863510) (lf 3441003) (lf 3441003))) (node (node (lf 1564831) (lf 1008923970718318632) (lf 1564831) (lf 1564831)) (node (lf 8412634141899923931268) (lf 1035940071326974010) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110621361578709332567638062) (lf 16442900502) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 900814492802809900) (lf 7969903263730184568880) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 819750800901554310) (lf 7896107278036934131756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 9150548936441364922432) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 1130511270421233712) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 136348502523962))))) (node (node (node (node (node (lf 286725) (lf 9329164346) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 8855355984270085161004) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429390024) (lf 105561572720704) (lf 131956429390024) (lf 131956429390024)) (node (lf 2007277) (lf 1130525564072607792) (lf 2007277) (lf 2007277))) (node (node (lf 1155211) (lf 774704904928591900) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191824) (lf 1080969471201902644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348809) (lf 1026938369496268886) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211569) (lf 7305649318299359805448) (lf 3211569) (lf 3211569))) (node (node (lf 10256777044239291965458) (lf 85770363420700) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 96111964126363120197550110) (lf 1080963973643714614) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843421) (lf 1103500665089097736) (lf 1843421) (lf 1843421)) (node (lf 3375473) (lf 118757322850326) (lf 3375473) (lf 3375473))) (node (node (lf 12819095703) (lf 136347495645224) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 116554273030202) (lf 56630687899719) (lf 56630687899719)) (node (lf 16108085422) (lf 1130496975293464602) (lf 16108085422) (lf 16108085422)) (node (lf 100064618266676) (lf 891820490707484740) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 1204363) (lf 963886874261880843) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 1116987273641672748) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134467) (lf 954873079279550536) (lf 14430134467) (lf 14430134467)) (node (lf 3293443) (lf 1130514569895690302) (lf 3293443) (lf 3293443))) (node (node (lf 918828891447050372) (lf 1080949679992504348) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388643) (lf 116554273030196) (lf 12282388643) (lf 12282388643)) (node (lf 14564384969) (lf 1080987063388209242) (lf 14564384969) (lf 14564384969)) (node (lf 3178821) (lf 12349145096) (lf 3178821) (lf 3178821))) (node (node (lf 14563860617) (lf 1116987273641295912) (lf 14563860617) (lf 14563860617)) (node (lf 12953575601) (lf 8265042165009354391606) (lf 12953575601) (lf 12953575601)) (node (lf 195719848296484) (lf 1130507969470382092) (lf 195719848296484) (lf 195719848296484)) (node (lf 3187075) (lf 972878685588357156) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 954857684640104492) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 136347495645242) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056437) (lf 1130496975964553252) (lf 2056437) (lf 2056437)) (node (lf 125351036878859) (lf 8191327250706466537534) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 4630814725) (lf 136348770959450) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 900819985864507444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 8855392030659290234956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 1103500669249847366) (lf 3162383) (lf 3162383))) (node (node (lf 95668115947654) (lf 954848888547131420) (lf 95668115947654) (lf 95668115947654)) (node (lf 105015642841255) (lf 7114276916) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1117015860944126048) (lf 15101305045) (lf 15101305045)) (node (lf 3473749) (lf 93467883945996) (lf 3473749) (lf 3473749))) (node (node (lf 50031738740763) (lf 100059450884136) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1008906380545622070) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1130494775867523092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85771235573788) (lf 1071957877524906022) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 1351717) (lf 8486322023603420708908) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 136347898544186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 1130500274633703462) (lf 2007269) (lf 2007269)) (node (lf 1008906381418037302) (lf 122060286967896) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 581639) (lf 85765799608348) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 123151745237044) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 116555346821204) (lf 122610110881991) (lf 122610110881991)) (node (lf 3359011) (lf 16846143582) (lf 3359011) (lf 3359011))) (node (node (lf 7748434236364146507923) (lf 8486367050803601473564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 126452293746740) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1130488177992351752) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375461) (lf 8191327227616722354196) (lf 3375461) (lf 3375461))) (node (node (lf 10537312397) (lf 954868679756480552) (lf 10537312397) (lf 10537312397)) (node (lf 117111747322053) (lf 105560230330426) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906480301) (lf 1130494776001740822) (lf 15906480301) (lf 15906480301)) (node (lf 126453166161960) (lf 107763548586026) (lf 126453166161960) (lf 126453166161960))) (node (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 14832738501) (lf 8855355995265201438784) (lf 14832738501) (lf 14832738501)) (node (lf 16577781975) (lf 1130511270018580522) (lf 16577781975) (lf 16577781975)) (lf 117653516009483)))) (node (node (node (node (lf 548883) (lf 105562445135936) (lf 548883) (lf 548883)) (node (lf 1333091880732508196) (lf 8265096202707324796972) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16107962568) (lf 9150593972437638709312) (lf 16107962568) (lf 16107962568)) (node (lf 69826438225983) (lf 134702926594110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1155085) (lf 819740897712701468) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 963880277192015924) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 117656200626262) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391797) (lf 7305658325498614562824) (lf 3391797) (lf 3391797))) (node (node (lf 10671546515) (lf 1035913684658733084) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372719) (lf 7527136373262611120182) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 16442785800) (lf 7181475939) (lf 7181475939)) (node (lf 3359091) (lf 12349292570) (lf 3359091) (lf 3359091))) (node (node (lf 12953313437) (lf 1117018059967332392) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768159698950) (lf 1080980466318344250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 24696987758) (lf 1130507970409906202) (lf 24696987758) (lf 24696987758)) (node (lf 9328607284) (lf 972886383511928902) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 1597587) (lf 1117009264881107028) (lf 1597587) (lf 1597587)) (node (lf 3288703019) (lf 1008900882987483180) (lf 3288703019) (lf 3288703019)) (node (lf 46734814781461) (lf 8265105225299742343240) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 16443228222) (lf 3547567) (lf 3547567))) (node (node (lf 385041) (lf 7084369465202851627036) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 1080980466318344244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762026697) (lf 1080990361923141722) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227975) (lf 8191246156226359771144) (lf 3227975) (lf 3227975))) (node (node (lf 1777813) (lf 105557411659816) (lf 1777813) (lf 1777813)) (node (lf 4765294659) (lf 954863183674900534) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 1103500665357533196) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3383707) (lf 118758262374436) (lf 3383707) (lf 3383707))) (node (node (lf 3422904355) (lf 1026915279751774252) (lf 3422904355) (lf 3422904355)) (node (lf 110514274869385) (lf 123152416636986) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056439) (lf 1103486373316771876) (lf 2056439) (lf 2056439)) (node (lf 136348502523956) (lf 7969903274725300846660) (lf 136348502523956) (lf 136348502523956)))) (node (node (node (lf 13221568645) (lf 1117015861950873696) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 1008906378532012084) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 9150548943038434689100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 1130534361642156102) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 1026906483658801180) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1026943867054456884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 1117019159479009382) (lf 14832803997) (lf 14832803997)) (node (lf 3277145) (lf 104463000387596) (lf 3277145) (lf 3277145))) (node (node (lf 85232590957989897410068490) (lf 105557411708968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 8855473083357955145782) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 134702523645972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1008892087498440732) (lf 7969903258232626429990) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 29139809902597) (lf 864785690750566444) (lf 29139809902597) (lf 29139809902597)) (node (lf 13691871370) (lf 8265042170506912530496) (lf 13691871370) (lf 13691871370)) (node (lf 8121147495) (lf 1130511269750145062) (lf 8121147495) (lf 8121147495)) (lf 100064618856502))) (node (node (node (lf 1630343) (lf 85769020833820) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 131948912001076) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 1008922871877861460) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227943) (lf 7305541231908302716936) (lf 3227943) (lf 3227943))) (node (node (lf 10182981046450943836164) (lf 864776898818342940) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 483357) (lf 131949851967540) (lf 483357) (lf 483357)) (node (lf 15034212510) (lf 1130496974085505032) (lf 15034212510) (lf 15034212510)) (node (lf 3359079) (lf 7305658333195195957270) (lf 3359079) (lf 3359079))) (node (node (lf 4228112411) (lf 105561572507688) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 954873077803057210) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856929871) (lf 138001058545686) (lf 62129856929871) (lf 62129856929871)) (node (lf 136348770959400) (lf 972878686393663536) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 88858040197222780681601030) (lf 8412580083304722071596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906480269) (lf 8265096213702441074752) (lf 15906480269) (lf 15906480269)) (node (lf 2039929) (lf 1130522265135022122) (lf 2039929) (lf 2039929)) (lf 123154362794042)))) (node (node (node (node (lf 1138821) (lf 954873081225707592) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 954857687458938924) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 8855473088855513284672) (lf 5704933443) (lf 5704933443)) (node (lf 3162371) (lf 134704671424600) (lf 3162371) (lf 3162371))) (node (node (lf 81000833945388945089052676) (lf 918820090991247388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564880044) (lf 1117002666804314164) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709622509781) (lf 9150611998930776129622) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408183) (lf 828759097586614280) (lf 3408183) (lf 3408183))) (node (node (lf 14429905047) (lf 94561490010152) (lf 14429905047) (lf 14429905047)) (node (lf 105565935550622) (lf 8265006136212335362102) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789603) (lf 1130488178260787212) (lf 15369789603) (lf 15369789603)) (node (lf 3252619) (lf 7453232293481722200100) (lf 3252619) (lf 3252619))) (node (node (lf 15101075615) (lf 136347495776296) (lf 15101075615) (lf 15101075615)) (node (lf 963880284776317062) (lf 1008923970718318650) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177905) (lf 1103500666297057306) (lf 16175177905) (lf 16175177905)) (node (lf 109960223064116) (lf 999917876880851032) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 872488965) (lf 1035945571099918422) (lf 872488965) (lf 872488965)) (node (lf 11068262641749675245580) (lf 8855473077860397006892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544182333624451366932) (lf 1008916274808094792) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227913) (lf 1103500669115629636) (lf 3227913) (lf 3227913))) (node (node (lf 647199) (lf 8264961085922410414108) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 1008923970718318644) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885001) (lf 131949851967578) (lf 16711885001) (lf 16711885001)) (node (lf 3162443) (lf 118756383326216) (lf 3162443) (lf 3162443))) (node (node (lf 1515657) (lf 6040223784) (lf 1515657) (lf 1515657)) (node (lf 13624713411) (lf 963870382929657910) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 1103512759985618956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506559) (lf 828759099599880230) (lf 3506559) (lf 3506559))) (node (node (lf 12013838499) (lf 1116987273641361452) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 125352782102586) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419)) (node (lf 8456142859) (lf 130855037943876) (lf 8456142859) (lf 8456142859)))) (node (node (node (lf 11074183301) (lf 1080990363735162982) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1080963973643681844) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 9150611993433217990732) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 1130525565817438282) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 1116978477548388380) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 123153758814260) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 136347898544234) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277151) (lf 972878684514615316) (lf 3277151) (lf 3277151))) (node (node (lf 85772310036618) (lf 6040272936) (lf 85772310036618) (lf 85772310036618)) (node (lf 55530505150469) (lf 900825483422728250) (lf 55530505150469) (lf 55530505150469)) (node (lf 1630363545428901930) (lf 1130514567077117972) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94567060045864) (lf 122056931524646) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 125905692565667) (lf 94564040261676) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 900825487046672448) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 1130525563401519142) (lf 8523800663) (lf 8523800663)) (lf 105562444922938))) (node (node (node (lf 79791760605864921497911300) (lf 6715389547731715719196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 918839882200645684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571222) (lf 9150611997831264501844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457321) (lf 7969660047360073564168) (lf 3457321) (lf 3457321))) (node (node (lf 10537312389) (lf 8412670146501176623132) (lf 10537312389) (lf 10537312389)) (node (lf 434221) (lf 918834384642457654) (lf 434221) (lf 434221)) (node (lf 193520556818520) (lf 138001058430984) (lf 193520556818520) (lf 193520556818520)) (node (lf 3539303) (lf 999900282413105174) (lf 3539303) (lf 3539303))) (node (node (lf 6375858207) (lf 1008922871206674472) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1080973869248479290) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 1130514567211335702) (lf 69826438324303) (lf 69826438324303)) (node (lf 94561892663307) (lf 7969876242132420296752) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 100617059360931) (lf 9150449846254446313516) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731147) (lf 954868682575216704) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 1130534359763107882) (lf 25233924184) (lf 25233924184)) (lf 9329000506)))) (node (node (node (node (lf 1138823) (lf 109960223506504) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 963864886713696300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586579) (lf 1116998269160849472) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 2056376) (lf 3227907) (lf 3227907))) (node (node (lf 112711552835717) (lf 1008892084880834588) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 1080976068271767604) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509769) (lf 1117010363788755030) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244351) (lf 882806691161735176) (lf 3244351) (lf 3244351))) (node (node (lf 12416376981) (lf 954857684640038952) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130496974353940492) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 93469494558756) (lf 3449251) (lf 3449251))) (node (node (lf 1843393) (lf 819749693805723692) (lf 1843393) (lf 1843393)) (node (lf 1035945575395639430) (lf 117656200593466) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811091) (lf 16845586458) (lf 811091) (lf 811091)) (node (lf 117653515960331) (lf 7969885257028256448574) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 1409392645) (lf 126452897726554) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 94566456573996) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 9150611991234194735176) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 16845930564) (lf 3178765) (lf 3178765))) (node (node (lf 1433739) (lf 819740902544556060) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 1117010363385823284) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 8855473106447699329120) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457357) (lf 828752500785184780) (lf 3457357) (lf 3457357))) (node (node (lf 972878684649324680) (lf 7113965608) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161600707) (lf 1035927976699183158) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 1103466581033435156) (lf 127008828350631) (lf 127008828350631)) (node (lf 85770967089180) (lf 891813892429758502) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 15235080355) (lf 7822239236948668891180) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 131948912394298) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 16443015204) (lf 1859763) (lf 1859763)) (node (lf 954863185621057590) (lf 122059079008326) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 1105927) (lf 136348502573176) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 112155286782004) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 8855401042256591503444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 1130534361910591562) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 7822284264148849655836) (lf 10403111059) (lf 10403111059)) (node (lf 4228341803) (lf 125352782102580) (lf 4228341803) (lf 4228341803)) (node (lf 69825364451415) (lf 1103463281693196296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408225) (lf 107762072190996) (lf 3408225) (lf 3408225))) (node (node (lf 10537361557) (lf 131948912001064) (lf 10537361557) (lf 10537361557)) (node (lf 125907571876035) (lf 105559156588602) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177933) (lf 1130534358286712852) (lf 16175177933) (lf 16175177933)) (node (lf 9328558120) (lf 96768432144426) (lf 9328558120) (lf 9328558120))) (node (node (lf 1026915284114751620) (lf 94565114003500) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182524098150412) (lf 8265060184905422045248) (lf 182524098150412) (lf 182524098150412)) (node (lf 7986667575) (lf 1130500274902138922) (lf 7986667575) (lf 7986667575)) (lf 112159514787898))) (node (node (node (lf 106507) (lf 7822194192156302082076) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 1008911876090232884) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 1080980466318524500) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 7969687068957837836296) (lf 3260715) (lf 3260715))) (node (node (lf 954848892909928580) (lf 8265105201110486532124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 1008906378532044854) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321437) (lf 1103490769484300296) (lf 15101321437) (lf 15101321437)) (node (lf 3457387) (lf 8191210135125922136086) (lf 3457387) (lf 3457387))) (node (node (lf 1826975) (lf 1117010363385823272) (lf 1826975) (lf 1826975)) (node (lf 8412670170696942895236) (lf 112157300195386) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110621361578709332299202606) (lf 16845553686) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 954857688331354156) (lf 118759067680816) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 1035923583015338118) (lf 8265042159511796252716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101173961) (lf 963875881829974080) (lf 15101173961) (lf 15101173961)) (node (lf 1121531563521802424) (lf 1103490772168654896) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 136347495383051))))) (node (node (node (node (node (lf 548869) (lf 900825487650652224) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 9150503889449974857772) (lf 22542605918217) (lf 22542605918217)) (node (lf 15034056904) (lf 8412724209487914467392) (lf 15034056904) (lf 15034056904)) (node (lf 2007261) (lf 16443113520) (lf 2007261) (lf 2007261))) (node (node (lf 1269899) (lf 8855211860285916020764) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 1116998268757737524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769431) (lf 117654858448982) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244337) (lf 7969732104954111623176) (lf 3244337) (lf 3244337))) (node (node (lf 10256777044238822162438) (lf 8412724189696705167388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 96114251527134608856825886) (lf 1116992771199549494) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843417) (lf 1130522262853320712) (lf 1843417) (lf 1843417)) (node (lf 3408241) (lf 122055857782806) (lf 3408241) (lf 3408241))) (node (node (lf 14966579351) (lf 8456454184) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 1008922871206674490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436235950) (lf 1130500273828397082) (lf 131957436235950) (lf 131957436235950)) (node (lf 100064886702132) (lf 972885284000301124) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 94566456442924) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134419) (lf 8855392028460266979400) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 1103500668712976446) (lf 3318163) (lf 3318163))) (node (node (lf 918828892453707914) (lf 1116978477548339228) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 1008922871206674484) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 1117015860944044122) (lf 16711885015) (lf 16711885015)) (node (lf 3195205) (lf 7969849198544423469064) (lf 3195205) (lf 3195205))) (node (node (lf 14564139159) (lf 94566456066088) (lf 14564139159) (lf 14564139159)) (node (lf 12953526449) (lf 900819989488533558) (lf 12953526449) (lf 12953526449)) (node (lf 125909316706469) (lf 1103490769752735756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3219847) (lf 12349374500) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 963864884029063212) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 8456454202) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007267) (lf 1130500274499485732) (lf 2007267) (lf 2007267)) (node (lf 126452897726516) (lf 118760007204926) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 9463472261) (lf 9060728922) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 918834384642424884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 9150539935839179931724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 1130525565549002822) (lf 3211535) (lf 3211535))) (node (node (lf 1140957193) (lf 963856087936090140) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 131948912263220) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 9150666047623862812768) (lf 15101305037) (lf 15101305037)) (node (lf 3490133) (lf 828759097855049740) (lf 3490133) (lf 3490133))) (node (node (lf 85231410240267290920763402) (lf 864791188308672552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530236715075) (lf 1026920777712959542) (lf 55530236715075) (lf 55530236715075)) (node (lf 1071983720075411622) (lf 1103475377126588436) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 864776894657298439) (lf 104464745218086) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 29139809902627) (lf 819749697295401004) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385855918090) (lf 7527172407557188288576) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 134702523793446) (lf 2007253) (lf 2007253)) (node (lf 1035927978913873974) (lf 130856380121176) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 1122439) (lf 864776894657396764) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 125351036928052) (lf 16040468655) (lf 16040468655)) (node (lf 135804250415303) (lf 1080980466318393428) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195173) (lf 1130534363252768862) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 864776897476165660) (lf 1220629) (lf 1220629)) (node (lf 532539) (lf 136347495776308) (lf 532539) (lf 532539)) (node (lf 105785658223678075989245982) (lf 1103472077786349576) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391845) (lf 118757188632596) (lf 3391845) (lf 3391845))) (node (node (lf 990878240020267148) (lf 1008911876090232872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840344261) (lf 1080969471201902650) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 1130496975025029142) (lf 1957999) (lf 1957999)) (node (lf 9329000488) (lf 118758665027626) (lf 9329000488) (lf 9329000488))) (node (node (lf 25841275035683) (lf 7822284272944942678060) (lf 25841275035683) (lf 25841275035683)) (node (lf 15906480325) (lf 918839885556187200) (lf 15906480325) (lf 15906480325)) (node (lf 16577781943) (lf 1130512369530224682) (lf 16577781943) (lf 16577781943)) (lf 117657073008698)))) (node (node (node (node (lf 548899) (lf 1008911878976176192) (lf 548899) (lf 548899)) (node (lf 1333088032240467976) (lf 8486457131592242069548) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728595) (lf 1008911878103760960) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 138001461477438) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 24740152582149) (lf 85765799706652) (lf 24740152582149) (lf 24740152582149)) (node (lf 132504104607917) (lf 1008916274136809524) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 8412724221582542372950) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473717) (lf 7453232278088559411208) (lf 3473717) (lf 3473717))) (node (node (lf 12282159251) (lf 1080949679992946716) (lf 12282159251) (lf 12282159251)) (node (lf 106115691372703) (lf 7822284278442500816950) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 16845438984) (lf 7181492323) (lf 7181492323)) (node (lf 3391859) (lf 8191327230915257237530) (lf 3391859) (lf 3391859))) (node (node (lf 15100797085) (lf 125352782102568) (lf 15100797085) (lf 15100797085)) (node (lf 118210990497987) (lf 1117009263874179130) (lf 118210990497987) (lf 118210990497987)) (node (lf 202317723713584) (lf 1130511268944838682) (lf 202317723713584) (lf 202317723713584)) (node (lf 105557411659783) (lf 999907981276201030) (lf 105557411659783) (lf 105557411659783)))) (node (node (node (lf 1597603) (lf 117656804606038) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 9150611975841031946284) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 9150548940839411433544) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 16845881406) (lf 3383707) (lf 3383707))) (node (node (lf 647185) (lf 7527091322972686172188) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 1117009263874179124) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 126452293746778) (lf 14564368585) (lf 14564368585)) (node (lf 3260743) (lf 108860778528776) (lf 3260743) (lf 3260743))) (node (node (lf 12416360585) (lf 109955995041832) (lf 12416360585) (lf 12416360585)) (node (lf 5033730115) (lf 954863185017077814) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1103503963892465676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408255) (lf 122056797306916) (lf 3408255) (lf 3408255))) (node (node (lf 87650737709102135901454371) (lf 1035922479140732972) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564270279) (lf 1080987063388209210) (lf 14564270279) (lf 14564270279)) (node (lf 2023651) (lf 1130507971080994852) (lf 2023651) (lf 2023651)) (node (lf 136347495333899) (lf 111063828348996) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 10000375941) (lf 123154363039840) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 1026920777309929524) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 963882478899740748) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 1103500669518282826) (lf 3178773) (lf 3178773))) (node (node (lf 1543675923) (lf 1035913683047759900) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1035951066443415604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 9150666050922397696102) (lf 14832738461) (lf 14832738461)) (node (lf 3391835) (lf 108861046964236) (lf 3391835) (lf 3391835))) (node (node (lf 87421711769747) (lf 109955995090984) (lf 87421711769747) (lf 87421711769747)) (node (lf 55530505183301) (lf 1035927978309894198) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 1103486372243030036) (lf 61030076604459) (lf 61030076604459)) (node (lf 1035913685262712860) (lf 111061815083046) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 55528894308389) (lf 900814488306401324) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163810721930) (lf 8412616123096857378880) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147479) (lf 1130512369261789222) (lf 8121147479) (lf 8121147479)) (lf 100064014286859))) (node (node (node (lf 1122313) (lf 1080949679992406044) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 136347495383092) (lf 12819226791) (lf 12819226791)) (node (lf 122609976533143) (lf 8855446078252865290324) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260711) (lf 7969624018563054534664) (lf 3260711) (lf 3260711))) (node (node (lf 10537312403) (lf 7822320292945868685340) (lf 10537312403) (lf 10537312403)) (node (lf 532533) (lf 136347898544180) (lf 532533) (lf 532533)) (node (lf 123160269340830) (lf 1103478674856214536) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408231) (lf 7969741119849947774998) (lf 3408231) (lf 3408231))) (node (node (lf 6375596059) (lf 1080976068271767592) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 963880277192015930) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574823) (lf 1130507970141470742) (lf 69826572574823) (lf 69826572574823)) (node (lf 9060728872) (lf 12349472816) (lf 9060728872) (lf 9060728872))) (node (node (lf 88859811084653856798556166) (lf 8486367059599694495788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 8412670166292385923136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307161176) (lf 1130525563669954602) (lf 206716307161176) (lf 206716307161176)) (lf 125351036928011)))) (node (node (node (node (lf 1204357) (lf 963880280480464968) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 963864884297777196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 1035933475868033088) (lf 5704933395) (lf 5704933395)) (node (lf 3187075) (lf 134705074077790) (lf 3187075) (lf 3187075))) (node (node (lf 81000834017446539126980612) (lf 954848888547082268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685166) (lf 109959619084340) (lf 131954281685166) (lf 131954281685166)) (node (lf 119311441764553) (lf 1026938371241181270) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424567) (lf 7305703361494888349704) (lf 3424567) (lf 3424567))) (node (node (lf 118209782145171) (lf 819749693805658152) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935485086) (lf 8412580088802280210486) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007363) (lf 1103472078054785036) (lf 15504007363) (lf 15504007363)) (node (lf 3375481) (lf 7969741127546529169444) (lf 3375481) (lf 3375481))) (node (node (lf 1581213) (lf 8456585256) (lf 1581213) (lf 1581213)) (node (lf 1035937878814244998) (lf 1035945568885194810) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507124990128) (lf 1130522264061280282) (lf 132507124990128) (lf 132507124990128)) (node (lf 109955995041803) (lf 14497022040) (lf 109955995041803) (lf 109955995041803)))) (node (node (node (lf 1409359877) (lf 1035945568885194763) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 1035922480751755308) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 8855446071655795523656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260681) (lf 1103503967650562116) (lf 3260681) (lf 3260681))) (node (node (lf 647215) (lf 8412535038512355262492) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 1026938369496236084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9150593986187843240136) (lf 136347898544218) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3195211) (lf 122054918258696) (lf 3195211) (lf 3195211))) (node (node (lf 1777801) (lf 123151745187880) (lf 1777801) (lf 1777801)) (node (lf 14161584323) (lf 9150548930943806783542) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1130534357749841932) (lf 61029808136231) (lf 61029808136231)) (node (lf 136348502523915) (lf 7453277330577507614758) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 15235063971) (lf 94566456131628) (lf 15235063971) (lf 15235063971)) (node (lf 119310502109321) (lf 126450951569466) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056403) (lf 1103500666968145956) (lf 2056403) (lf 2056403)) (node (lf 100059450884103) (lf 111063962566726) (lf 100059450884103) (lf 100059450884103)))) (node (node (node (lf 13221666949) (lf 126452897923174) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 100064014286900) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 1117004866230616140) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 16443326538) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 85770363158556) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 1035953265466703924) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 1117024657439916144) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 12349243412) (lf 3318163) (lf 3318163))) (node (node (lf 86871821664394) (lf 125351036928040) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042021381) (lf 918839882200645690) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630361895557480490) (lf 1103500665894404116) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94560953106443) (lf 130853024677926) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 125905692565637) (lf 1008900880973905964) (lf 125905692565637) (lf 125905692565637)) (node (lf 182524098199620) (lf 7822338327135587500096) (lf 182524098199620) (lf 182524098199620)) (node (lf 8523800631) (lf 16443031590) (lf 8523800631) (lf 8523800631)) (lf 109960223064122))) (node (node (node (lf 13490004101) (lf 774704901707366428) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 954868679756480564) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 1035944469642133588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162411) (lf 81372987424776) (lf 3162411) (lf 3162411))) (node (node (lf 14295474325) (lf 8486457122796149047324) (lf 14295474325) (lf 14295474325)) (node (lf 434205) (lf 954863182198292534) (lf 434205) (lf 434205)) (node (lf 193520556818520) (lf 1103486371437723656) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359083) (lf 12349259798) (lf 3359083) (lf 3359083))) (node (node (lf 1302683) (lf 1080980466318344232) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 1117002666804314170) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438324271) (lf 1103500666028621846) (lf 69826438324271) (lf 69826438324271)) (node (lf 94567328596012) (lf 7969885249331675054128) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 127005875298467) (lf 864785694911365164) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 8265105220901695832128) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437720) (lf 138001058758704) (lf 136905708437720) (lf 136905708437720)) (lf 131948912001035)))) (node (node (node (node (lf 1204359) (lf 1117004866834595916) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 1008900880974168108) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430150867) (lf 7896161336625625464904) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 138004682702958) (lf 3252619) (lf 3252619))) (node (node (lf 112711552966797) (lf 1026906483658752028) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 1117004865827602484) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 1026943867054456922) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277119) (lf 891813890416492552) (lf 3277119) (lf 3277119))) (node (node (lf 1237129) (lf 1035922479140667432) (lf 1237129) (lf 1237129)) (node (lf 4362592305) (lf 9150449851752004452406) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542276) (lf 1130500272888872972) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473785) (lf 828759099465662500) (lf 3473785) (lf 3473785))) (node (node (lf 123158188507292) (lf 94561892728876) (lf 123158188507292) (lf 123158188507292)) (node (lf 1646665) (lf 123151745499194) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 1130534358689366042) (lf 811059) (lf 811059)) (node (lf 9060433972) (lf 8191246185913173721150) (lf 9060433972) (lf 9060433972)))) (node (node (node (lf 2483134469) (lf 126453166162010) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1080958477025542188) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 1117002667207360584) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195149) (lf 1103512763743715396) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 864776894657544220) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 117656200593460) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 9150621011627589025888) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375445) (lf 90169349013516) (lf 3375445) (lf 3375445))) (node (node (lf 1269787) (lf 131948911951912) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 100064014581814) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 1130488178797658132) (lf 131407143297191) (lf 131407143297191)) (node (lf 85771235524636) (lf 972878685722574886) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 12013887651) (lf 7896026213243641315372) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 136347495776314) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 1103512761596231716) (lf 1728691) (lf 1728691)) (node (lf 954863185889493046) (lf 118760812511306) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 73735) (lf 136348771008632) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 116553870164020) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 9150548947436481200212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 16443441240) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 864776896402423836) (lf 14161207443) (lf 14161207443)) (node (lf 4228341787) (lf 126450951569460) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451407) (lf 1130484879457419272) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440993) (lf 7969885233938512265236) (lf 3440993) (lf 3440993))) (node (node (lf 10537361549) (lf 8456192040) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289283) (lf 1008911876090232890) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177901) (lf 1130488178931875862) (lf 16175177901) (lf 16175177901)) (node (lf 3892641803) (lf 855785095679164458) (lf 3892641803) (lf 3892641803))) (node (node (lf 125355399856260) (lf 1080958476085575724) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980293) (lf 8412634137495366893632) (lf 13758980293) (lf 13758980293)) (node (lf 16712130791) (lf 138001058709546) (lf 16712130791) (lf 16712130791)) (lf 116553870163979))) (node (node (node (lf 221195) (lf 8264916049926136627228) (lf 221195) (lf 221195)) (node (lf 62126769446953) (lf 1026926274868150324) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348821) (lf 116556689129556) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309867) (lf 6125057697579801018376) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 963856090620674076) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 1026920777309962294) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321433) (lf 1130512367248523272) (lf 15101321433) (lf 15101321433)) (node (lf 3162479) (lf 104463671476246) (lf 3162479) (lf 3162479))) (node (node (lf 10671579287) (lf 126450683035688) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 1117004865827602490) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 1130534358420930582) (lf 132507192058031) (lf 132507192058031)) (node (lf 1026915282369413164) (lf 972881985465417790) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 1035927981061849222) (lf 9150485875051465343020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174915785) (lf 1008911876090445888) (lf 16174915785) (lf 16174915785)) (node (lf 136905573990584) (lf 1130512369932877872) (lf 136905573990584) (lf 136905573990584)) (lf 136348770959418))))) (node (node (node (node (node (lf 286727) (lf 954868683447631936) (lf 286727) (lf 286727)) (node (lf 26940786663433) (lf 918828890439909420) (lf 26940786663433) (lf 26940786663433)) (node (lf 16107798728) (lf 8486511185782886891584) (lf 16107798728) (lf 16107798728)) (node (lf 1941725) (lf 16845766704) (lf 1941725) (lf 1941725))) (node (node (lf 1400971) (lf 9150359765465805717532) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 105561572507700) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 1080981565830021206) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309873) (lf 90169080578056) (lf 3309873) (lf 3309873))) (node (node (lf 10256777044239291965446) (lf 1008892086894460956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96114251527134608588390430) (lf 100064014319670) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 1103503963624030216) (lf 1859683) (lf 1859683)) (node (lf 3457393) (lf 855785094605422618) (lf 3457393) (lf 3457393))) (node (node (lf 14966841503) (lf 1080987063388209192) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 1035944469373550650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040902830) (lf 134702523695130) (lf 16040902830) (lf 16040902830)) (node (lf 9060171828) (lf 999906881764573252) (lf 9060171828) (lf 9060171828)))) (node (node (node (lf 1597579) (lf 1035944471588290644) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 48933972369477) (lf 9150539933640156676168) (lf 48933972369477) (lf 48933972369477)) (node (lf 3482023) (lf 1130522266477199422) (lf 3482023) (lf 3482023))) (node (node (lf 7527046286980775231620) (lf 85770363109404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187621) (lf 1026937269984591924) (lf 3557187621) (lf 3557187621)) (node (lf 123709622493385) (lf 125352782102618) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162439) (lf 104462731952136) (lf 3162439) (lf 3162439))) (node (node (lf 1220745) (lf 100059182432296) (lf 1220745) (lf 1220745)) (node (lf 106115624272048) (lf 918834387998048310) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820260036) (lf 1130512367516958732) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3416479) (lf 104464611000356) (lf 3416479) (lf 3416479))) (node (node (lf 3422871587) (lf 94564040212524) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 1026943867054456890) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 134702523777060) (lf 2007251) (lf 2007251)) (node (lf 126450682724363) (lf 130854635290686) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 10000343173) (lf 9329164378) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 954863182198259764) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 954875279644983372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 16443293766) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 85767947239452) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 136347495645236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1080987064327864416) (lf 15101304989) (lf 15101304989)) (node (lf 3359063) (lf 96766418878476) (lf 3359063) (lf 3359063))) (node (node (lf 85232590831888008332066826) (lf 1026920777309929512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505150531) (lf 1026920779055136822) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108012517094375590) (lf 1130496974890811412) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 900805696441352220) (lf 7969885243834116915238) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 29140078370853) (lf 8855256905078282829868) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 7822320312737077985344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 138001058676774) (lf 2023543) (lf 2023543)) (node (lf 100064887128118) (lf 130856782774366) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 1237127) (lf 954848888546983964) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 126450682773556) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 116556688998484) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162407) (lf 16443621486) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 8855301932278463594524) (lf 46732801187861) (lf 46732801187861)) (node (lf 483381) (lf 8456585268) (lf 483381) (lf 483381)) (node (lf 15034212566) (lf 1130493675550572552) (lf 15034212566) (lf 15034212566)) (node (lf 3457381) (lf 122055723565076) (lf 3457381) (lf 3457381))) (node (node (lf 1302559) (lf 1026926274868150312) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1116998268757737530) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129856929895) (lf 1130500273559961622) (lf 62129856929895) (lf 62129856929895)) (node (lf 131950724382760) (lf 122057199960106) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 30239321546787) (lf 864785692495446060) (lf 30239321546787) (lf 30239321546787)) (node (lf 13758931085) (lf 7896161332227578953792) (lf 13758931085) (lf 13758931085)) (node (lf 16577650871) (lf 1130514568553513002) (lf 16577650871) (lf 16577650871)) (lf 6040272907)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933476472012864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 8855392013067104190508) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839167571) (lf 8855464081656258527296) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 138001998348358) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 42334217805837) (lf 864776894657495068) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 1026930672914726964) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769417) (lf 8855446079352376918102) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522869) (lf 7969741112153366380552) (lf 3522869) (lf 3522869))) (node (node (lf 14429642899) (lf 85770363551772) (lf 14429642899) (lf 14429642899)) (node (lf 864796144030826654) (lf 7896071254737473241142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 1130534357481406472) (lf 15504023779) (lf 15504023779)) (node (lf 3424627) (lf 118757591285786) (lf 3424627) (lf 3424627))) (node (node (lf 1581215) (lf 126452293746728) (lf 1581215) (lf 1581215)) (node (lf 127008023060679) (lf 116556688949306) (lf 127008023060679) (lf 127008023060679)) (node (lf 24696987696) (lf 1130512368456482842) (lf 24696987696) (lf 24696987696)) (node (lf 105562176487476) (lf 13289062470) (lf 105562176487476) (lf 105562176487476)))) (node (node (node (lf 7158066364012550996100) (lf 1008923973335646294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1026915281496997932) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 109959619231816) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178761) (lf 1130534361105285182) (lf 3178761) (lf 3178761))) (node (node (lf 253963) (lf 7822239228152575868956) (lf 253963) (lf 253963)) (node (lf 34638307680295) (lf 116556688949300) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 131948912394330) (lf 16711885013) (lf 16711885013)) (node (lf 3293511) (lf 7969903241739952013320) (lf 3293511) (lf 3293511))) (node (node (lf 14563844233) (lf 116553870114856) (lf 14563844233) (lf 14563844233)) (node (lf 5033746499) (lf 963870381855916086) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820014244) (lf 1130525561656688652) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3441023) (lf 130852890460196) (lf 3441023) (lf 3441023))) (node (node (lf 11208532131) (lf 94565113954348) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 1117015860944044090) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 1103489671851704356) (lf 2023635) (lf 2023635)) (node (lf 136348770959412) (lf 8191327254005001420868) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 11074117765) (lf 1117018060974129252) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 1035927976698888244) (lf 4228259887) (lf 4228259887)) (node (lf 48934106587159) (lf 8855446073854818779212) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195157) (lf 1130522267282505802) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 85769020981276) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1080987063388209204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927826794610844) (lf 1117019159881777254) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440987) (lf 118756651761676) (lf 3440987) (lf 3440987))) (node (node (lf 711654513434574986) (lf 116553870164008) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 100064014712886) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098570) (lf 1130507970007253012) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1116978478555529244) (lf 8191327237512327004198) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 55528894341157) (lf 954857684640153644) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624688778) (lf 8855337980866691924032) (lf 13624688778) (lf 13624688778)) (node (lf 8121147447) (lf 1130514568285077542) (lf 8121147447) (lf 8121147447)) (lf 105562176487482))) (node (node (node (lf 9740061023700435124228) (lf 85770363011100) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 8456192052) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 9150593983432754987092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309863) (lf 7231790284410349322248) (lf 3309863) (lf 3309863))) (node (node (lf 14295408787) (lf 7896161312436369653788) (lf 14295408787) (lf 14295408787)) (node (lf 532525) (lf 864791188308705334) (lf 532525) (lf 532525)) (node (lf 14967029918) (lf 1130500272620437512) (lf 14967029918) (lf 14967029918)) (node (lf 3424615) (lf 891813891356016662) (lf 3424615) (lf 3424615))) (node (node (lf 4228112407) (lf 1117004865827602472) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1008916274136809530) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 1130511268676403222) (lf 69826438324327) (lf 69826438324327)) (node (lf 94567328546860) (lf 104465416306736) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 88859811120685952419553286) (lf 864785693569187884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 8855392024062220468288) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 16443064362) (lf 25233924214) (lf 25233924214)) (lf 126450682773515)))) (node (node (node (node (lf 1335429) (lf 1008916276754251848) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 8265105209906579554348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 105561572851776) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 138003608961118) (lf 3195139) (lf 3195139))) (node (node (lf 95118293049477) (lf 963856087936040988) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 963882476215304244) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 1035945570495938646) (lf 136903762043093) (lf 136903762043093)) (node (lf 3473719) (lf 7969786148149640167432) (lf 3473719) (lf 3473719))) (node (node (lf 7896026205551422750854) (lf 94561892663336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 8486367065097252634678) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 1130493675819008012) (lf 15504007331) (lf 15504007331)) (node (lf 3408249) (lf 91270471270436) (lf 3408249) (lf 3408249))) (node (node (lf 1843357) (lf 1117024657037197352) (lf 1843357) (lf 1843357)) (node (lf 8486466154191170060422) (lf 117654858416186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974947) (lf 1130525562596212762) (lf 974947) (lf 974947)) (node (lf 116553870114827) (lf 14899675230) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 2483101701) (lf 1117010364392734806) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 1080958476085968940) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 9150593976835685220424) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293449) (lf 1130525565414785092) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590002182) (lf 8486322014807327686684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 1035945568885194804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 9150612004428334268512) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375437) (lf 130851011411976) (lf 3375437) (lf 3375437))) (node (node (lf 1777849) (lf 125351036878888) (lf 1777849) (lf 1777849)) (node (lf 15235326147) (lf 963870384271835190) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 1103464382010146836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 85770966990876) (lf 7969786164642314584102) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 11476983971) (lf 819749694074175532) (lf 11476983971) (lf 11476983971)) (node (lf 14564270217) (lf 1117019159478976570) (lf 14564270217) (lf 14564270217)) (node (lf 2056371) (lf 1103503965503078436) (lf 2056371) (lf 2056371)) (node (lf 100064886734902) (lf 8191327255104513048646) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 13221798021) (lf 126452293746699) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 105557411708980) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 8265105231896812109908) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227927) (lf 16845979722) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 7379562406379015110684) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 1080989262411497524) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 1103458883646619656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342687) (lf 7305793440084505690132) (lf 3342687) (lf 3342687))) (node (node (lf 1286173) (lf 126450682773544) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 954868679756480570) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164155175485482) (lf 16442884116) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 94567328481320) (lf 828759099868315690) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 94569074278532) (lf 1026915279751823404) (lf 94569074278532) (lf 94569074278532)) (node (lf 182524098199564) (lf 7896125303430559924288) (lf 182524098199564) (lf 182524098199564)) (node (lf 7986798679) (lf 16845684774) (lf 7986798679) (lf 7986798679)) (lf 109955995090955))) (node (node (node (lf 109960357789828) (lf 7084324429206577840156) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416605737) (lf 963875879145439284) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061472918) (lf 8855473099850629562452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195179) (lf 8191029983444245594120) (lf 3195179) (lf 3195179))) (node (node (lf 14295408773) (lf 954848890023739420) (lf 14295408773) (lf 14295408773)) (node (lf 368669) (lf 963870381587251254) (lf 368669) (lf 368669)) (node (lf 23623114846) (lf 1130507969201946632) (lf 23623114846) (lf 23623114846)) (node (lf 3391851) (lf 7305766419586253045782) (lf 3391851) (lf 3391851))) (node (node (lf 1302679) (lf 1117009263874179112) (lf 1302679) (lf 1302679)) (node (lf 7822338331541218279556) (lf 109959619084346) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438291535) (lf 1130525562327777302) (lf 69826438291535) (lf 69826438291535)) (node (lf 900814492534374444) (lf 108863462883376) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 127005875364007) (lf 7822320301741961707564) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 8412679173491640680512) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 1130507971886301232) (lf 136905708437688) (lf 136905708437688)) (lf 131950724382778)))) (node (node (node (node (lf 1335431) (lf 1117004867103031372) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 1035922479141044268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 8265096218100487585864) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 1130511271360757822) (lf 3260675) (lf 3260675))) (node (node (lf 774704907278172292) (lf 1035913683047710748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691405347) (lf 112158642372660) (lf 3691405347) (lf 3691405347)) (node (lf 15101272279) (lf 1035951066443415642) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 972878683709308936) (lf 3350935) (lf 3350935))) (node (node (lf 1515671) (lf 94565113888808) (lf 1515671) (lf 1515671)) (node (lf 106115691389105) (lf 864791192469504054) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542244) (lf 134702523580428) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506553) (lf 7969786163542802956324) (lf 3506553) (lf 3506553))) (node (node (lf 1335331) (lf 864785690750517292) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 126450683035706) (lf 48933166964805) (lf 48933166964805)) (node (lf 1666396739890462770) (lf 1103473179177041956) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 6040223755) (lf 108864402407486) (lf 6040223755) (lf 6040223755)))) (node (node (node (lf 4630618117) (lf 9329000538) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 100059450884148) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 7896161338824648720460) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 1130534361507938372) (lf 3244301) (lf 3244301))) (node (node (lf 1433735) (lf 900805692213379100) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 123151745499188) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 1035951068054077536) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391829) (lf 828755799320117260) (lf 3391829) (lf 3391829))) (node (node (lf 50029725442067) (lf 136347495333928) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 8412724203990356328502) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1103472078591655956) (lf 135805189808295) (lf 135805189808295)) (node (lf 819740903148535836) (lf 999900283486847014) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 15235113123) (lf 8264961094718503436332) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 8456585274) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 963870384875814966) (lf 122059347443786) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 188423) (lf 774704900767809564) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 117653516009524) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748167) (lf 963886876946251860) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195163) (lf 1130534362850115672) (lf 3195163) (lf 3195163))) (node (node (lf 12013756563) (lf 8265006121918684200988) (lf 12013756563) (lf 12013756563)) (node (lf 3959775259) (lf 1080990361923141684) (lf 3959775259) (lf 3959775259)) (node (lf 69825364451359) (lf 1103464381204840456) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490145) (lf 8191246162823429537812) (lf 3490145) (lf 3490145))) (node (node (lf 86322065875085) (lf 900825483422728232) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 1026926274868150330) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 1103472078725873686) (lf 15906676941) (lf 15906676941)) (node (lf 116557292929064) (lf 972878685991010346) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 1026915284114751620) (lf 1116987273641410604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980237) (lf 8486421113790339317824) (lf 13758980237) (lf 13758980237)) (node (lf 16712130775) (lf 1130507971483648042) (lf 16712130775) (lf 16712130775)) (lf 116557561364538))) (node (node (node (lf 352267) (lf 8412490002516081475612) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 1035933474257109044) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106603593) (lf 1080980467258097748) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391789) (lf 6272631650169745866760) (lf 3391789) (lf 3391789))) (node (node (lf 10256632915856606773254) (lf 1008892084881145884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 1035927976698921014) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 1103492968507588616) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 108861718052886) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 7114276904) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 112158642372666) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16108085478) (lf 1130493676758532122) (lf 16108085478) (lf 16108085478)) (node (lf 94567328989228) (lf 999903583229689918) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 1035927981531652230) (lf 8265060173910305767468) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16175079629) (lf 1026926274868363328) (lf 16175079629) (lf 16175079629)) (node (lf 2056429) (lf 1130514568956166192) (lf 2056429) (lf 2056429)) (lf 9060728890))))))
set_option maxRecDepth 524288 in
private def p28170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41943aa8207026604a46708ceb19ba01fc0d280cd01fe196437f867b0aee085c88391048aef0184324866d016e15dc0f84755a13e39a412681e300c216cc2d590a5123e1d542a585690ae6403c82f81332209419615690648ceb1c8c33a509f93c2345e17389b4932b446c68b8d1a8c3b379c8078de48c2b018412880b70c8e187433586430c2a1a040d290d520c6427c29882ad214e0c444ca831b0ada0a12893c08704d208841128227033e427a892c1a50a6a07c2891c06120c607bc29a8de4a2431c4c335511f8192031c66c5105819244142a68d00a23b080c1038ce6a23708c41168da28c671c4c319510380c2081c88151198a9a373a88bcdf51bad44561f983f72227373c8078dcca223065c275510f80be02dc85d8108a21b04cc674510b889a11642778dd2a21314d472451078192031c8398cd89a4f022480783cb07be349a882d06901921a0e0998cea8c3341a40bf8fd501aa351c842815700c2094419090970622346c156803b012218ec31e86150c32199c34181ef0502159c2b68a3a9a2f08a468b5103806a01ba880c5b70b5605e484182cd063143fe6e785351c8143f6392863ca0bf417c14050fba0e6346287cc2ad20c543de6c08d910a6a403c6c750f58a3e41d62cf90750dc543ce027809ea1e319a4877c7250ced1a1e343866aa1db15a4656500d9b9e340486a80c9201943ae32187230c7543a606382310501439e5dc85691769439630090e3808a011c0b250e187e60fdc72050df8c3a437632380b6a17302dc32186470c2a187431786ab217201ca86dc7130d55436603080631b99435e0cf8224a1ab06940f65073810641ca869c32f08b20e2a868c0290449433e1348224a19b11b427750cb87e60fdc864cdff201e37f285fc54d065e12e41e350b3a01e39126fad0b3211e41a485f8df51bb9431e06580d12102360a861cd8f201e36426facdf51cd242cc85f908f04da05e48618d20a18b01bc00080fe85070a0c05b50c380d208b406180890efe153470850c18c7a1c943414df59bea42fe13690828c43188405b50bd8e26195a85dc6570d0f1c4c32346218c421922141c64b050618963128686a17300141c350b78b6616ac2a081fa800f094413f90610d02001c02f80630c2a35946b88675201e085c2a68d72a16b01f403f8d82a16709b40418069216305e406150af8ade26b2856cd8302d23592855c7230ca542a622c8108a14f084c4ae856f12ad429648f89250ade2472851c5310715428618f82bb06214256156831b21291886310865901fd427e1268061016e4184323831b0c3a0c4433582ad03d541ee83d8666a13b418482e81e0a13705a407f509984da0b3284bc15d2109425613f900b03d5424e3918666a1231c9432f508f8bfe090c123808704d2422a846c247211706c411250898e461a9a843c17904c60c8c18a5085810a054282cc5b70b56019c03482cd20b1420e0bc8321062942060bf8fd4a0ff196437f866ca0fb03fc037865320f71c8c31750798e4a193a83bc3d1078541d6395870aa0d3021c834507387be0f2a838c6250cdd41be8078478a0db04cc68746f78e4e1bda835c66f016e1894325506984d208820f0cfe71cc907660ec801703c1419e15e906586420c4206dc08501b5418e0d281ea81b7036c0aa506184fe417e05b86810e46190a82ec3f507e2416e725900f1cb5416605e80bf0631415e6df9055835e07e2829c06904da06bc0fd47078e621634313c6270e0d41462e4862d0c1d413e26a84f29fd701ac7f5504d8032412e01681d6a093012c7f44fd5810a0552189c5c91fa90c4618980c10621411e1388586a08b179c169811305460b2a821c48f20351a662e283630992110a315c62b0d3106e60dc81bb0b7d41062e084ab0be918a6314871e8c5b18b4394503f82260b3281ec5c90c211a2e393868a8c5b18b438a85f0a077175c1c1845aa07317242f85037836a00ba81ac5d50c2140ce3958690a06313cc35f87270db540be2e2841d0932132c07a8444a05b1044218502b8bbe12948135029853207a415a470f8e1e167a360c71b0d81409e2e085f4a04b116c35e86c78e561b1a811c28b018540862d985a51fbd407e133821ea03b18342c587290e561c0a80dc5ed203313cc36ec7190e361b7280bc47f202b103c2175013802a00ac1bb501186720f22807c08906720f3a806c2812017199c3918680a0131ab4803c6ff0cb106d60d981b50b7d40160358394a00701ac1c9500181120f3a771c06b0bea17742ef839a9dbf16b42dc84729da33b8c76884551dbd17ee2ee85fa9fff3f9c7f74ffd817a06722fec5c10bf93fee27f840a9ff303040ce4ff780ca01da7fac2650b090f2604483c888ef16ac2398b9688e311dc2d784709fe7140c3044ff189f618227f7cd01097234227f1c08906663f8a7f6c06b074e3fae19883949fd301941d980769fcf05ec27f84ea9fcb01941d783949fc70f741e44fe1875e0e4a7efc4cd0c113f762f7851f1fb71c5c372c7270dc93f6626286089faf0ef42604fd58bde183c38a8fd38e561ca27e8cfd118da12046474fd1890a122c62d4fcf891e17ca7e6c5cf0be13f2e7e582e505e223427e5c8e705d62d927e4c41f084200ba5e4c4d31663105c25d4b23964612142438bca96472f242478bf496432c8c590848f16612c8e24284871645) (ReplayFast.packedGroup 6 0x2c1c26a819115f50a0e07e8175018202e42db85ab0b6a3604880817b05a237246e9828320de12e46e7900f079e373423c802d08b208946e082e315ee0bfc5cd506fa2fe350e17d82ff17490a0e0bd8dd3213e030407e91011b9216dc2d582d102ea360403e8167017201746a18dd90b0616248378dc1044a08840168227079e373c25c90f3051a370c064824f050543ce5888c0306022d6a837c17b1ba6030407e91011b9205d46c085ab0b6a0b8c8798b6916b612e426d8dcf20de2d62879c0c101fa44046e482551a8637642c1858902f6374c84f818b21e6370c1928dc6a1e705d46c0807d02ce02e402e80c905063686113822d045234648798da09a8705ec6e980c101fa44046e481751b02182c6a18dc105c6063c5b44d4382f6374c06080fd22023724305825d213e05d46c0807d02ce02e402e8225044200b40d88227079e36846e784b91806371c1928dc30192350a8cdc2071c0d466602e8205006e01ba88dc0c10172067c0d2911aa32f14c42c351959be645946df514182ea03041038205228236128c9d0731bcd464612a824b1bed463e06083ef07e63914732918d8a7a161a8c5c54d1ca5350e104906082bf00cc01a8d1902be350a8c4c25d1be5428e8b390551b45080606080bd0172388c80783cf1c4200b41948459214608028c3c4591735415606080bd20a9415e15680c1017a415a8c2c3a1070d460e29881faa0fb017486286d50cde07ac004800320f9431602e86370cb643128c0c3f920b91a1e34381eea2ff2cf417e8af8a2fb02dc183864922f71bfc34e51799bee0ac46b3510584c644128bbd0bd0cc1422e8898b628cfb192c10a86d50cf936966d28ddb010e422a8bad1751b3945960d89164a2eb0b8c6f951738362090a8b8c25f1b811ac634f86b0a2df020c11b8220a2db0b9c45f50eba1d602da8b5c04f047206c40eb51699bb60b8c6fb5167810e44aa8b2c087046a088a8b1c05d018a024403891618c6618fa8afc0d101fd45761718214a2b7105c26984bca2b3134c65c515782fe45561318314a2a705d47ea801d01b602142db85ab210e15dc1685151882210ba896c07f0429054623b8d9b225a054256ecadd05da0b94534514da27a082c339871c95bb2b745b1512d81b602142db85ab0bfe05d47ea9097003a44d4168912b048615de13080c282a3366c06d857722a2431c042893b08ee16dc2d5817502a2425c6d4819522a60b446d6912d132a45346d25153a10e0aec6d282071b4145466cd847722a2075c06d85b70b5600a40d7908105a14546042801502ea05528a7c2e7177d4536130828ea28b45145344577927615dc0e382e914d115de6cd8085038605d484b8fd5005245242bb514b85ce276a8a4c5ff048e09148a3c25f044945161728a80a2870b9c1768b62982f0b9460b46418daa19028a0cd7f227f08ec14748cf85ce233a821c5c909aa410a89dc083047643ca89cd0871b0944ae0db82670449188e33e800f0daa188a35fc26103f119ce384867288ef1afc89f86bf08ee0c0489c50ad84ca2ef62c88582972f1b3425e46bf88ee444c89586bf0fe62e5c16b8bbd0fe618042d185b5031e06540cd813702a22eac22291411b292e5e89d8d888d7f11dc3f9911322561afc5de82d7215a362235fc47716022efc2ea911322561afc8a18b971711450e245819b17551afe0728ba10be21c5c39386bf172e40b45c44b9781ea29a417a88ce8c5318a4362472984c24152348c2091afd11de3489143226e362c3f98e0d01fa11dc5cb81510c02168c2da87291c4e11145c49145032e2eaa8a2c5a30b56122c2fa8bbc8e53383407e8b9717422efc3948bab09aa13ac714472989621ca416c4b9781fa2e845df85b503022e5c714447797422efc2da80d51faa060471484db026211da8a1c69116020c4449d914302fe0c64131827104da16cc2d5911703d2150c5da472997422efc2da82d70e522ef28a1c3211b1145062458b888e5344f438a872b0e5240f42688b9789b613545cb8477093e2eaa348c691227f0b9c528513d8b9217ba89dc175032a054256ec2e715011b3639386cc8d230b9c89c869115ca168c2d58e2d0c3217da348c5d5053a24ec2d985ab05ce0c4c2f785650e2a1cac34882b503c607a42a18adca2730b9c57347198e361c6289bcd8b01b635b289ad087211d44ce06d8d88a2631c9c35f493b92b20b9c49d512f879e388a88dc2251bbd444e18d911b22262efa896c9db14760bf44f7512ba2362d8a86bc06120c607ac86b8d82a2530c7c6c4511ba2360bec1808c16a2372d3c17e8b18a2270bfc58051078ba6135c30850c7810a431a882c17f0631431e1118221005203047ea50ad82ea03540aa417d82ea425a06dc17d01b5057e04280d502be054a854c72b0e5240f2327c64f0e4a18c27f7cd830a9a3642671cfef19c502be0578e1aa14b017c6f68de5218e05c4854509f87ea0fc4889506783060af418c475584123682057c275015e1d5488b506585ce21d2057c0af0eab09c4841461985ae0b5418840af826602ba2bbc9db05ce26ba057c0af123e081c68640af8aee02bc0548e6920d2419c84180bb0eaa42b467582070c311d5612681e300c216cc2d5854d0eaa081c85289250a62152c2b4900f20191d560b38ce11a0205a41e78ce300563f522bbce69049a01848349067213e)) (q (ReplayFast.packedGroup 6 0x3045de91811c8a463c8d851b79c4238a480784b91c45467e30e84b91bd935be0ba828322ce42d40b3805d22ea467c6b78d9d1b0646dc12b80b6a373153471150bf81a235926b7d0bf1ade45d41c0828322ce16ac2da817902f641746ef8e2f237235b423c84591c46153425c8c84a35b377c12b8e2ea17f35bc8cf917502ea0a0c8b390b502ce017407e8183235a377c7178257016e191439286b5237242fc71151b982ea0a0c8b390b5233e059c02e8d6f22ea38bc6ef8257016e030405e80b9079e460c1998e1ea36f467c8ba828302ea030405e80b923660f3c8c183331b19461e1e883caa16f01740804d6f82ea0a0c8b390b5233e059c02e9175213a02dc32486ff0da635bc8d990b71be6461c6f350b7a2ea35bc8d981750506459c85a919f02ce017484e80b70c8a1c9433b82e3216e085411391b6a16f45d41418381018202f40cf90b6a36f45d46b791b305c605d41419167216a467c0b3805d213a02dc32486ff0d3a0e0400380c1017a16cc2d5854103fe0a3c156831b060546d62da84d10b560e0423c8ba5173612e422c8d72a3670a0c8b38175231305447f78d9c878f15341e3518782ce05dc0bd8d651bda116430584b909c9427612a91889adf467c8ba81750506459c85a8167018202f405c805d07760f2c1e783dd1ade37cc6f1825d230602da6b7c02d233e45d40ba828322ce42d40b380c1017a017412a80b7213a460c71f8d8d0c160b8c0bb84d1070216ac2da8479230e35ba8c1c6470e261aac194802d00ba0e848c18386a13b05d41419167216a467c0b3805d04aa02dc32387130d56030405e817b230642728d4c2ad03f1467e8ba83f71cd145d68d48006a1731134851c0d1020142861e78de6a0bb05ec0bc8e28a0af428470b50558a9a086c10c800905ee05126cac25505c6002c006814b0782086a003c0071c0d35ee01681f8840311643058b9a800f05d41419167216a059c06080b900ba001c2c385310a7a0804127817702f6365405b86470e261aac7248e631af6434c22c8e5707160ca41e74d959c920fd4731469180ba42e2100c1791c59001e0ba828322ce42d40b3805d1bea468c003817b1b1638bc6ef8e2902ee1a446b680b701a2191410087250972197c16f814a800f467c14191671bea468c82b80070d230fcc8d9400782f60a0c6fa91672346467c82b8175216a059c02e80b70c86192439186ff0d021a74003860b1b2a37b41718303055a41548da8db8800f05d41419167216a37d48d1816700ba02dc32486ff0d3a467c18382ad060a190c391862f02ee415c00390a3006e0824037400782ea0a0c8b390b502ce0b8c0a8821320aa1a44003505782ea0a0c8b390b502ce01746f9917502f6399482e80b70c86192439186ff0d021a741819057236b0824114827ea33f01740ba82831bea459c8d1831d233d427605c805d1ca6403c1e78e4506520ccc84e51b387f20fdc0bd90b2a363403c729519fa2ce42d40b3817b1b1638a40bb91851ada02dc06886450e4a197c10084b9233d08060b39185016e191c38986ab1c46080480782ad1c42116488751af8a9a44ba870d0e11c960fbc72d51ad9c5206146b651ab8c8602da8d2d0731c45468e8c8824f1bbd4686141919da2ce37c2861c3f107ea430a8c2c3f107ea388c8078e20a2fb45f412d825d1b9145f66ec82591c5d435e8398d34a16742cc729509da30a38da835c4b91bfd369631791a09b47150c1cc4b3985ba2e9258fc5352309250e2a68ba0850705dc14148aba0d607b2141c2831af51f3606485911acd19062a682df17410a0e2db85ab01fa0a0c3e691a305f20ac416888ab21ae250c84e80c502f60ac432080d10562096406080b900ba4674171819303de07ac298819f0342161c1128da51b4637cc68d860b2276062c58f419382ce19bc33586d50e26196c34d8109060e135c26d90f303262ce284ec16705620964455907c8c83385c701832521e61904577494385061f348d182b101fa16dc2d582f905a222ac86b825900ba03248d2909d02f6399403e825922fa37b41718942a2fb059c06080b9044a08840168227079e41841f98e52a13b017412c82b1115603248d290d700fa05d40b380c10172467484e860b07f245f284ed09d22ea089c11051a58182161c2c185310b1246940f750d784b205d40b380c10172365486b86670cd61c8c38986810d360c1c3058d9d0b0616248d48d8501920a128d4c0c1177922ae0ba8d9b040a081c158817b1cc603048ce82e31b4a46a419290f3163e050426a88ab031a2c4a8d4cddd22ca36a28ced19d15f1469e2a68ddea34b402c14247cd8f9a468e07e80c1220238b28d0c395073a01ca8cfc2f1028d1c36393870d0b3d1f3614180fd0b6e16ac17c82d10f9a45fe0bd8e628c8301f412c80c10172017417181411bda0894110916f033e089c69781eb018a00cc04886410cdd450617e89429b2b05ec6cb47cda2260ac48bf8259063603f42d585b509a2467c3e682fd09aa136c57d8af70a0a11ca3e6c1750f9a114c2698d950a0a2d0a3e6c7cd09a203f40ba816700ba18042d585ff0b6a2cdc2398479201e36441f883bd164e468405b910f0c8e0024389866b03d607c48a085311fda0fb28d0d00f02ea030406480c51b0a344c8b78505075a3fbc20585911b39467e8bf919d05fa05040c488baa33b) (ReplayFast.packedGroup 6 0x460c30582dd177e2ee42b38bc107fe2ec42698b9b08f20484237518380ba37647258e091c7e081c01c83a100e5137600d84dd1be50f3618e8089003646040b6807d00ba46941e6806922ce467c84e80b71fc6378c8c183cea34b022400380c521061f321e6c01b05f245f418e8089230205b403e805d016e190c391863b079a2ef426e4da58066025226ec60b003616ac18e900f0b66152c8cf8dc10a6a0b745dc43cd811201f46f98221044a089c01681b1079a36fc1e883df006e025469a431d8972006c8c0816d00fa396c26e8da51bce0c74711826d04c646948e1431d897236946f384dd0492006c72d918102da01f402e82e30c1646d41308dff019202dc32486ff0d3a0c7418251b5803612e472d860b1b4a379c1718dcf236a0be42db85ab160e46e6168811f0591369626e82490176006c25c8e5b230205b403e805d04d244ac12f8e231b9e37fc30580c9016e192437f869d1b4a0c248dac2b12369369626e84b904d20b7471144dd803612e472d918102da01f4003805d1b4a379c12b91c71c460c6415691a5016e191432386490e4a1c4c37f86770cae19ac34e84dd2371469606491a4a38f379c171860b10061ffc0614da5803612e472d918102da01f46d280c9018a37fc8b78d28a387373c6ff8615840e18528dcc257000e373c8e18e2306320c5415691b8a387373c0d2825702da01f4171860b042a0bbc1824da580ba021c89582251b9e007c016819f0362096c6d980b7040a00dc32188ab0e4614c46d290fea373017483182071c220c7c6ff51b5a382463e08f8e10a01718cc33c401b8036398a724c57f0b1208ac82f4e3b840e0a14805906296df0c7c70b44dd858a457c8e0401ba31e09c4716918f04d609bc1328249017612e40b6801b00fa395c80783cb20e60f741e783290d36347426e83ff07fa2dbc72483a11c75137602e857f0a62372c6e68dfd040e13726e5c05d07ea437c6e54d1d8192031468e4dcb80ba1aac33583870742372c6fc81a5040e07b234dc4b902da01f402e87cd1bb618746e08de3018a00cc1fa8207236913760d2857f0a6207b4455866b09ba1c4c5e086790d36085413d8304a36b0e84055c0ab016d1a461d08690a367081c4554b6f96ee13545b751a5a10e37fa8bfc0872107089400f8623810e030a00dc623003602fc138917f1c51006e00d8e292106385a00dc2e322fe37b400f801b0449188e0a0814300fa0174311918f04920994138826b217e377c8c28df7018a00cc11690eb0121463e003918f234302248c9c3cf0042030a8c7c4b91cad428611480ae8c4712e41718623003e006c01080bf044a42828bfc00705c644fc6f6516984e2030a311c00705c6188c8cf913f810e09ac061506b810e09ac5dec225005a0f3a311c2e3097205040a1807d000e01741c083f50506379c3e680890796031401980c307a2024c12490ea850716cc2d58087225609ac100c5470b0d02ae323863300e5001e0608175000e032406280ab1b0a344c8398bbd236502ae00380c501920a0c060817902f602ac6938201043246843118e291ca6399417189428c4746841008007018a02ac69381790c462e845d2906b0c1646e2835c2010c462e940608283000e0324055821902ee35f48358b9108a6135c72f8505173941ae0b381750506459c85a820102ee05e48d080c1000e03240558219238e198438986571afa034402e8e2f889a0402311c17923420b8c71642198b0646342c88dfc840302ac00380c51a4e395c25c917e815705ec0bc8177000e031414191670b5616d41c084790c4602ac8358e2f05c62e845c88ba5227615343058219040235da89dce6508b235f2717c5b50b560e0423c8e291ada38bc691845920e646e4642506b8b6a16ac1c084791bbe35946f68df308b2182c64540ab8c4616d40bd85ab02ee0e0423c8179000e0314064828322ce1f3483590bf05c6080410c84b90156380a100d0d7040236e68398d2e8433396c729860b236902ae1419167000e03140bd87cd02f242fc171817720d6034431180ab02ea42d4060832f09723994697854d043236e489d818b227d42fe7148d2309724692835d1c120e634423e6cded1a3612e48c946238b6a05ec2d58177070211e40bc800701920a0c8b380c10b061f34311859122d2380c6b7c4591721188e00380c90182160c0bd80c50b223474701907320d5086e2c88dda8433017401b81a30c46086a003c28302ea03046b780071b1e403c8c691b2800f35bc00381750506459c85a81670182017410c817702f205ec8de918f016e1914392865f0cee1ad48e4918d2396051c8e190bea397472480791cd238e472c8ba51c79afa471c71751cd9aca472e06882eb029547266b88de51c42471e06891c585c6052a8e1c147029203441718d6ca317001403851759ada35cc6ca83c69af7182c8c542199ade001c0ba828322ce42d40b380c1017a02e402e817702f205ec8db91bd233e463c17180b70c8a192439286ff0cbe19dc34e91751af6403c8df91c1043203440a2421985c60864729860b05e20c1210cc2e30a9a0bdc10c51c19aee12e46b951bf9cca12e482d4d7ba2ce467c1718e4b1c8a12e43058e4106120f3c1568d7aa37b46f412a82571c42463471751bda2ce377c6f2918d21390e4e1ce844d072546ee30e83f31be546b684e91aca31f))) (q (q (ReplayFast.packedGroup 6 0x6c41e91a1215a030c6e78e69010e20fc2a68dc0907b138c00d90ad1cd2098c0038315063e416441e8e0f201e38440618087107e15346ee483d89c6098c0038315063e416400d85b30b560e0471b8e690a9614d441e80c28d0f1a1c05b464184a6418a271c4e30036001c8568e69185e3884035900f1c4635ec061825f0c82377a6bdc087234e20fa617ce691b9216cc2d583810a6a152c41d883d19522e7c65680c30ad2097c6558ddf0512084c50f44e38036001c2718fe7215a460473283f707e646c487d44e39fce138a272c28d0441138e00d8007215a138c6e98dd90c162e94422884701860b8c8b844e382d601f402e90ad22fa02dc32486ff0da6006c82b8381201e365427182e3174235ec5d244e380d6001c8c3806b02d642b400d80070b6616ac30584e5108e138c22680c304be30bc1ce8da2985f006c2d58c2f075a37ac8138485196936560b5807d00ba02dc32287250d6a19dc32f801b0af6416c17181a51b2a0f0c3f48149042a0f440478157044e029469a5057a2fa006c00385b30b56152c87d90570a6a20ec5cf8cad05c6462e30591878c4637b282bc6450e4a19dc32f816b003601f42bd82e3034a415c0a4516f8e4a1ad2895c089079543ee7228e4b0c162e9442282e31bca188e12f8622a1bf017405b86430e4618bc039800311552ce63058b3889cb182c272431d9b820c7468c50d79a460c746ef50bb816e42ec0804201870216cc2d58200a17f459c27584ef0b5616d46ef84fd06320b1423a50b984a2096c6e1457780d215da852cdf3063a34d271bc5b30b5638da82ac65f0cee4152841c26f231941f613280c2a0cf0174298919b115509ee0b5807d04f5393e1d184fd1c9d415e17b8214a0ab0b8c12a816b00fa415271bc265040137e6003805d09de13ac226838507160e8c298858709fa397a348d167065e001c02e84ef09d611341c283a30d213736003805d1b9a43346b190b909dd07460e882ed04fd372e197805d016e191c38986ab000e372a6f1c25f21051c0612e807d02d6017405b86470e261aac0038de71b82378c6f290cd0e0235926f1c00700ba0cbc6e5c5350c97192c1c5401b9fce006a380c4ef01a20ac4226910e8c971134277457b8c861c8c3178df3010e44ac6ec91992329086e0b5807d00ba1c048b3826f231a160c6f2857b0c961aac3898647016e093c10d4701800e05ac8568b1f0e0215ec86687cd1b82376c6b28db9840e2dbe158907c8af715ec1418de48af70e041f7857a963f093c12c8dc28e03001c856816b00fa017405b86470e261aac335864b163e3794380826b232d2c7e277844d02d601f486687cd1b8209ec6b247cd84d645fa380c05d1b9a37946fe808704d60894103819f03d9192e00384ef089a13ac02e864b065e0e2c1c285310746161c135869189fa37aa325c3810af70a0c6f3427b81a20ac488741db9cca09ec12b83f700fa01740d281db0a6a192c45543098af601f40b583088af703146dc43099cca095c8078e4507ee022402e80b70c861c8c31d83091c0641cc26e8d2e8613403c2bd8e651c8a0fdc12b805d016e190c391862f0c8e1c4c35583091cca39141fb805d1ba614d48c583868c97081c701457ba01e39141d08fe31c6d0f3629a8bb4863b097c8b7427b9ba6415c6fa41db800e098c5b783148037398c00d8007063a076c1e6827b0af6031485f826d234115ee0ed801b063a0f3413d8e6904ae02248c0816d00fa017405b86430e4618ec2bd8df51bee137485f457b863a0f34184c007060b09848d0427b82da01f417187cd04c2470c04487cd079e0ccc194802d04c20954108900f230201742ff80b70d22191c324864b0c161c4c37f86d50d561a743808309060a41cc12189e11b9615ec58f827b1bf9372e15680690a6207f258fc05d0af60e1c13d83a11bf11f3603480890d37001c0614691a302095402e80b70c861c8c31d8e090112435c26ec22d230e36921e6c1db063a006c26e83cd0d22031485f826323851a4600d831d03b613741e68e6901120f3c19983290492403c8c0816d00fa017405b86470e261aac34d82630d22372c29a91168d37006c734805d236e372458f8e1e879b02241e78333065209242d5900f0b66152c8c0816d00fa017417183cd016e031469390d70c162ee429a90fa879b09242d585b30a9605b432486ff0d3a0f343058309177225740f48dd6879b192437f869d0c8e1c4c35585ab0b66152c8c0805d1bb2392c71f83cd0742136c1c246919cd238846e686151bf9137618e8089000e464a1e6cbb9061207a44ae41db8036076c1e691671bbe421c6fa43cd8036076c734831d011246040b6807d079a1374124826904be0f3c8db8dc91bee0ccc29a80c9040e1a4470f44dd879a0c740448bbc879b076c18e900f003646040b6807d00ba37cc6e08ddf04b613748d290df0799137600d8df31b82096c0ed8ddf063a022413183cf06661a6a1e6c657000e0c6415690a51aca419c6ee41db863a022400d918102da01f402e85ff079a09241e583cf07a200b400c8329066613748b38261233e378c6ed8039074203243e680b70116190c12187230c761a8c04a8359132a146c0ed44dd863a0f3412484dd04be46d48e1d0731a3946d600d85ab063a403c2d9854b01120f3c19983cb230205b403e805d0b6a02dc32187230c5e) (ReplayFast.packedGroup 6 0x39a46fa8219001237e40a4c05d00da16cc2d58953130a25fc2b782130a9a15a44be900d201e152a052c001000e09c418c80a5028f0aec70d40a59bae3914004824b000e0004005c27106320ab418a831b00ba081c83186670e461a0414285890b050026003800120ae37c2000ce4503b6006c03e800700ba2ce40009167234602dc32287250cbe19dc35a82830da60c240048e691c42403c7118d7b0a9a0f1c1e2800b001a0f440a3821702ae089c11680a51a4500268d18b3900fa0b8c5d087e90296052400480cf01a2055c10a8227045a08a4693870122ea0c142a68943219a3902184c6d305062ce403e805d1c8a076c0009167234602dc32287250d6a190c391863b00360c247348c2f1c46022483984dd1a450c263698283167201f402e8e4503b600048b391a3016e191c38986ab0c8a1c9435a86770cbe006c00382e317422e943f4814b0292002c00480cf02ae0854113822d04521c04182856f0c960c22380cd5b1a6a36fc029809e8da74674000428380024674716826f00d2001600d80071bd5000659c8e45003601f402e828322fa02dc32186450c8e1c8c39287130c5e197c33b86b50cd6321400280011c423724734900f040e388c86a83c70a620cb42bacfed1c3d000600d917d167201f41718ba10296002410a822d1a4e000488c8dd880032ce403e801b05c6052c000805d040e01ba002cc85167201f402e828322fa02dc32486ff0da6191439286b50c861c8c3178e45003600147108dc900d6403c1038e230aea3fb470f8039065a01cc1e1839d074a0f441cc8e27080a113423184f109c238a22bac5b30b56150a002cc85167201f402e828322fa02dc32387130cae076c00d85ff000a37646e68cb11ba500166428b3900fa0174141917d016e190c39186811c8a006c1038575010e32ac6ca80bf0a6200144c2856f0ada2e8417e8284800b3914103807d00ba02dc32187230c5e416c72580051fda01cc71f839d074a0e646d18e5e8aeb321414181db0036001c1398df30c3a37941dd806b0e0215d44a14d95810e02dc32187230d021a1c45582ad033e41bc111822704fd32ae0438cab1c89321659c807d00ba0a0c8be80b70c8e1c4c33586450e4a19dc32f86430e4618bc7228381190a36541718dc91cd2081c29a90d49b2b16ac2d9854b03b6006c03e8ba1174a1fa40a58149173e002406781570ade08546ad9183044e08b402a8d43813e34d2642c5ab050616cc1c0854b22fa2ce4722801b00fa01746428dc91bbe39a410380870a6a32a44558cad033e15a4657c223044e417a642cdd700360a0c2d585b30702152c59c807d00ba45f405b86470e2619ac32187230d0239141038d43010e32142c4905f050a089c8378223055a067c0f54c858b5616cc1c0854b003639a429a8caf1909350e1c08df3224614d45cf8301195932ae1128d4304410a0e59c81db1b42001c14187cd1bbd0a0e59c82831c8a006c03e805d0b6e16ac12780b70c861c8c3408d950c3a37046558207073a41642c48285237241ba82cc07d00ba02dc32287250d6a076c00d857f20ce101c006907685070a0c0ed8da1a322391400d807d00ba02dc32287250cbe19dc82c8dc905c61fa40a581490012055c6d08214a0b3191c389866b0c861c8c340805d040e418c86a82ad0a6215fc2c4828520de38b2141c381050637c26a1c19f044e350a82bc26922fd32c63058595196216cc2d58cb30ace150c6564e4583b6381a707c2e305622be26fcc207222d368e226846704f635f2002c07d00ba02dc32287250d6a197c00d8031000a000400180330786051c6a18d3507a2055c11380a69a8701f402e80b70c8e1c4c335801b040e41846a181ea9b2b001c3e64cafa1da32a2655c07d00ba02dc32387130cd61914392865f0c861c8c340862f003637046ef820721be01cc2988001000615fc0a581eb0b120bec1424c8b9c0611646b34c85996632bc2b78caa89c737dc1828e08843342e473441db8036001c13a84e300d209840ed8c85043239a406188470ae620fa642c2610702468485690e083b7076c8438b399fce05b20edd08703b6138c130916700d209d400d807d000e017410c91bd016e191c38986570d22368c6f5857a8d2339a48d08e0f018515ee6f98ddf0aeb182c42380c2860b0b8c3058ba483b7138c1309167003601f40038381060a0be418c82ad058a42b4734857b01a215d40ed84ef217e113412b910e8aeb0e042d585b509a211e42ba457b860a138c003826106320b148b3801b00fa01746b291a104ae35cc05b8c2f22de19122bac07d01a211646428c8b0aea443a182c4e304c2459c00d807d000e017485691ad016e191432387250e261ad43558b390af6365418484eb060a1a44727832f185e37e22bdc07d00ba138c8b38261215a46b405b80690036001c6f5857a9673377c73491a1185e388a2bdc01b167215ea707cd7b1c45368e130916700d2006c003894309de368c6f5c2e30fd2030a6d1c44d00ba379423690a31ac9250e7228ded1cca403c17189431ca5365632387130d56191439286b50cbe138c8b3801b00fa001c02e830909de113418283850d22002c8e24309803601f47328ded0612394c617c32f078d076e0ed8dec907b116408046918c8e1c4c35591670d22379a0b6c16b02da38a2271c4e304c6001c18a831f20b2)) (q (ReplayFast.packedGroup 6 0x16ac06d83810b6a1374052917d0012080404280db0cce001c0aa80cb0702438402e864b016e191c38986570cbe0294004917d0402036c3258085000e055406585b70b560b44333838121c207841e590c7044e15ea325c5b50b560e0423c85b30a96020472d8d731ca643fc22c88348af7081c1c085ab0b66152c02e864b20c2417c29a90e705f61a1a1e5cdff22f2359c6458081221d078610080db0cce0e04870805d0af6052c0f08dff00fe069487f91b284030e042d585b30a9643840008d9d1b2236041e58535010200046c282070192372c6cb860b131d0296000800704020294034826f2106363c1cac0850185029600083cb1fce375c00482010d22021406d80070cce055400e869b04d6032c0158b1f014a081c35386ab072a1a8c5b78d728d572dbc6b843958b5616d41ca839b075a11ca351c1a500fe0174298906721aa0fc43378d770daa0ac486240a5801237fc6fe91791ace0294040910f0d4611341cd46a796de3592351cddb014a06948334691963e00040038d851b22363c6c080c9040e1a44277846d1aba05bc5b746918002001c3e68d83034a02046c28207019201740028d972186419c7244201800e0acc0428155003a080413780c284030e0415980db0cda00243338b1f040209ac2bd8dff0cef373c6dc8d728cdb000400385ab0b6a13740024667800e425c68e457b865e0fbc0408b1f010a001c0aa80cb01b6017405b86430c8a191c39187250e2618bc30b86570cd6138c2bd865f9ac6442c080457b810a001c0aa80d50196036c02e81a5001e00d46a48d39040e0ac483144e3810a001c0aa80d51bb6351c8818dc089bb13bc32f84ea87973f9c00242b38002366a157d1912346376a004c00102a2001c85682af1b1639a40428155005646bc157800904be377a157d0ad000e0abc8b38261016a138a157c001000e0abc1598089201e0f3c6c7802b02a90ace15790ad22fa00040a88007056602d412f8e690796153472b43cb81b6379c6b2816f0717021400381550196036c000815100ba02041f9854d1b82359415880ff0cb21bfc32480b7018a425c68d41e180020014042800702aa032c06d805d1be639941e2807f2302196437f864903c202da159c001000e363c2ba806b0c450abe856917d0002001c02e84dd09de11342bd83bb01120f2c1e783d1005a00ac19483331faa36346ce8d8121ee00e41d083f707161a9c35486af0e461c9436a86a30c2e19bc1ac8357228e00040a8850b00ba42d46c181a521aa4494007820505660abc20a90f48af7001c26e84ef089a13ac1c090ad22fa16ac2da857b01b6197e24f84748af70e04870800100ba36746c08d910aea14d41979165071635fc35781a1040a1b5433781ec89bb16ac85685b30702152c8be8001000e017400284dd077602241e7802b06520ccc7ea8d8d1b3a365c87b83a107ee182c1c388570d561c4c32380b7018a41cc68944dd8b5642b42d983810a9645f40008151000e16dc2da90e10af6036c05a82d108f2097c0a5807f0c96153487f8e531ae6182c26e464b810a001c0aa80cb01b600040028d7d22763764158910f03c303140f0457b8b5616cc1c0854b0002001c6ce8d811b2e15d43058535010e097c42a80c28aeb00048c444e3800205440038d9d23423fba26ec459192d052e2d585b30702152c6f681db02950f1602e8d7d0506376218ec16f1afa35cc184c54d1ac90a0e15880fe83c3425c69a41db9be614d46e0414b9be637046b2860b05622d320a4c2591b8102d60428155003a030a00dd0890c5d002600080071b16377c04290d102a900160b781731aee036c6cb40018002032470390870002032400d8009000a02d47f384e31c0502d600d80090292001c05a826100d21a420a4c007003602d400282e30fd215da05ac0b51c59051e6e48e690b6616ac2a58e210a6a32a205ac0050422006c00480b50702051c1828fe71285051e0048e68816b006c00282e3001216cc2d5854b173e254c004801b17422e942b78dd90b6e16ac0f48e1d15f202ce08f82d0800b0014003801b000203140048fe721ae02cc034916704c215ec6f640b38002031418e8fe700124294003801b016643ec03591870c16211c061825f1be102ce2d985ab070214d42a5883b231632b2004d0ad000b00040648e068003006c00381db000202d400280091cd237d40a583f7222a415c8dd820702910026002800103b6001c13883150632160c18d82ad0b1200248d08147016a3f9c05280b3213e374a059c05d1c7502966ff83f11c05002613880070f9a46846f383f100110016000801b014a00148c080b305c62e845d2857303c102ce000800523020a12002c0a50002001c0598069210609bc8d080051c420fbc71140b39c8a029400080b3016a001c02e8283061246146e48e291c42081c277846d089a35b406890b70ca6196439186ff0c5e19b403790d5007214c42ba43099fce0c2400d80a505c639146e9820712a50c260008e45213e081c05282e30036254a141ce45014a00041fa8283050b3f9c714428380020fd41f781db00360b8c7f382110bfe394c83982431a5e086e11689d2843341bc87940a5800202948c08e6907ee0fcc7f390b28297432c70440a58002001c3e68ddf014a18741dd83f1043637b2052c3f500133f9c6f6400183b6006c7228001014a) (ReplayFast.packedGroup 6 0x5ec2db85ab02860b440038e3700da057c0c78218828705dc00340a585a235cc1588aff16922d3417182fd0ad2379c58b84e5169501b62d585b30a96375c2da85ab08f201b459d8b2f221244ec725406d89723994884806c800f001c0438de2801343ac04a40078b6616ac00380091b3605ac0b4816d1c4637246ef8e691ada43342a6854b1c42051c29a8143176900260528d8b02de00140048d5c814b05ac0b4816d1ada00268668e36800f42d40008009215a366c0528007011b33dc0998e0c800f16dc2d582d1000e0b8c0468dcf1ae6396c03081a501a20ac45838b010c1615bc72981f109de19bc22686d50cb60422046c2e30b6e16ac1688007011a07845d083090a9a0ac46ec41e1811a057c277844d03c237646b1905500be034439286550201078617182b1061235ac889832516c5076e0af894304320c141928e1c82bf12e48e082b11ba5023617187b50f6e2be458083bf09720c242a683c101a2376473281a509de113413d81090cb2195c37f87130c3e19ec330800f042a0514018808d044e055c6a1415188ea13ba052d0ad1b3616dc2d5800905a2377c6e08d651be60ac405283811fce05266f6919f016b182c59e40a58b6616ac6f2854b03b601b616e8afe801716dc2d582d1000233a46708cf719c6383a004c009215a366c08e80010b6616ac6748cf71a02343c171854d1742338c866854b079a33f2004c001023a33aa003c00704aa094c6e440078292377a001ce110972385a000c2b30006000400380b48003001c052808902be02940448003000200246c182691779002600480011b0a360410380a5201e0eec00181510b6616ac0058e690a9643dc853891d20e6423a005c06d015202c40018007001502960018007014a02140aa8029219e0294042800702aa00540148009000600040a881e10402425c84780af03ae2652140c6ff0ca1078600180db04e24402052c00900da02a405880030002001c02e8d811b0a081c052808720d209a41128227062a0c640cf9094814b000403680a90162000c00385750016360a036c0a5000601b4003826d00d20e540f040b584da02d20f0c00300da001c1368319057600046c4406d800616dc2d5806d03c2036c3339157220a0c7c16641e18192000c000913880db000c036824903c2036c88041e18006001c12483150002360412691291b0901b6001800703c202140aa8029219e0a04004800102a2017403682831cd208041fb83f3222a15c42b585730c3a081c4ae821320190a0e0f08085000e055400e916900050a060f08003050209a4141807f0102379a141c00102a2002400181e1050209a413882011cd2017405b86430e4618bc271854d0c2a373a140c0db2202000a0f0c009000236146c88d8103c20fc47f38d9683c3081c0008d910102000c003805d016e449c32385751b061c4c138866b21f20c62004c0030002001c2db85ab04c60c5418c831f22660b32001c001000e000c6c5808502aa00ac8978001000644dc6c58085000e0554065801d005200243338151010207846e491671bbe0abc2a68e6904de0a14140805d050602da142c3ef21063882141c05d0c8e1c4c32b91a901fd07860008003226e0784140c1710509078600480031bee000489b8d8b010a001c0aa80d51a9e199c881862f0e46194c321824d0102032c02e80b702020fc422684ef1c51000e052800282bf055401583ce814b0004003900100563f546cd400380020544052800322ce15d406d831d014a000c8b38575010a001c0aa80d5019600ac004866701b642740f0805d02be39046b98d531bce00d403f8281016e46047f38e52850301a402e86430c8e1c8c389862f0cae0a020afc0a50006459c2ba8085000e055406a80cb0056002433380db213a078402e80810506057c05b4283800205448b3830900d2017432186470e461c4c31786571cd215346f28d47006a0a0603883930201000e0f080a500120004003917d0796421400191110009000e00480a503c245f41e5866701b6000c33b90c8800702948be800903c20f2c06d85b70b560b441c5800302bf0fcc7344003a18e089c0408085000e0554065908502ae199c06d805d016e190c32387230e2618ec3178657078a0a0c001815f0122346403782390ea9000e040805d016e191c389866b0c861c8c340863b044e00040a88207050241842b3906f115607bc1de800303420ac404a8d6104723442141c05d1ace0a0c6e1438b871639a21e5c001000e36742ba8d851b22363c6c0808107e60f2c0b78005219a35721e5c2070192021c000815100ba02dc32186470e461c4c317866b07963574158868703d6159c0cf8cae8797081c06480010796034c8818d3c879701ac043800100ba46640378d7f006200e40d8802f066236320f0c0a5001200040a881e122ce15d406d8667063a15d4042800702aa035484e838121c201741e584dd1bce354c03f8035016e190c391862f00e2393c27544dd810a001c0aa80cb01b64274000815100ba020418480b70c8e1c4c32b8e2f09dd0f2e2ba8085000e055406580db07024384000815100ba0f2c04080b70c8e1c4c32b830909ba153489d810089bb017441e8dec86130c246be43cb80ba379c6b98e5300fe116485d42019bfe376c2a68e0883c30e04052800922fa080406d866d001202948be8201000e)))) (q (q (q (ReplayFast.packedGroup 6 0x138e134822489bb0184320447781a2112e02f909a889301a435f4447810e407a222c5c10bf5110e0358fe0814f020c05340a38106028a1e7c5c30a5107e603481f883fb01a40fe41fb80d207ea0ffc06903fd08960438224843f021c10f4221810e0882111c08704450f362e28444822f019c08b40a18106028204fc083013d0f2e2e18526878b170c29743c18b8614aa1dfc5c30a590e6e2e2844a8733171422343978b8a110a1c9c5c508910e2e2e085f6863b17042fc414f810a053a0a9c08502a50c260358396860f01ac1cc43058776001a159c087228d0abe2ee9026850b0ce480142838002343a13dc0011a1109ce0008d04843700046804219800233f210ac00119dd08060008cea83270004674418b8002339a0aac00119b9052e0008cd88287032488140db8abe182205bc563048102d625085df0be902360b580610562457a036c06b0735001e8438002800b135c50a400382963844001814b1c19000e00180db029605d409e85b70b560b2c23b800522ce02140aa801d005207e4137818a800b000c09e85b70b56036c0a582cb08ee01b41938219077e0234042817502aa032c8429097010218042d185ff0b6a001c05a8b1f02860fb47f38135076600142fc8473032e35ac07f86590dfe192405b8193018e34820c9ce031c02114c5908b3482b701ec0638231007a02420a5c06d000600040998d0119ee02360408175210a056c0ab909701b600046778ce1223e336466e824f00be05bc01d808d012218f43928645016e0fc47f38d08811b0004113822d218e33aa036c06d00d2000c042817502aa00a48a986be80db000c042817502aa00a48a3806c80ef00ac00a83b306f501b600180db0b6e16ac1688001011a02140ba8155002a00740149085212e04f423b80db0c02168c2d985ab0bfe064c0cf8077032a02d48568fe71fd20ebc29383ed0a86052c0ee806d229236cc72d8d2921fe08bc4e141438286086205ac0b51ad5067e0008cf2832704cc0008d0119d615348568d0e831737742a68e1c8297052c6f2406d84320c241de806d056237042a68dd882870ef403640b58562371a036c06d1615002e0e68fdc800f017c0308d628007366c0018e0d0286000e003800b026604742db85ab059608647f380028017001c0058214800f064c171800b000e459c00085ff19de02d40c5819f12a62d6c13b89d319e609040d78200833f00047ff418b800e0c9c100801722ce067c04180690bfe09bc10081af0482027c0c580c2840300048418cfd04de01a42d585b503f20afc7f38ce119c6342423c8d6e833f000467785ff04863f9c100400b800e16dc2d590ad032609cc08e8133059638740cf800b1c21067e00390ad22ce09cc0cf85ff04360914041818f0aed086e130821b051d09ce8b380b58002343c7f380b4833f04cc0cf421b864a01a42db85ab023a0b2c0c786bf004a15da0f0c1770185076e016837c833f01a42db85ab0e5204741654193a33a001a0afc1af03b905261c78474828f00046864007800e366a0a1c001026633da003c0071c5902ce1358586814b01940248076800f3f9c003406d814a0bf4593400b85c6051a003c0070002050a003c00b000e0004036821b1a1101b62db85ab097201b40598218816b00046758ce3060a3422005c00700020c9c00581331a01002e0038327001600040a4910d02be064c18d8061016a04cc0008ce31a12182c4c2916b223902d61f98193163e05ac03e81330002342488f860b016e192437f869d060e0ab408f80b4832700040998cee8293001c1938149000e0c9c00585b70b5605dc0c94149801616dc2d5814903270b4409980b482930524041800b000e09cc03380c282bf00048364103810e17fc84682208017057c003800b010e09ac11281b1033e00b400f8b1f0b6e16cc2d585b502ee05ec2c382d10a62040c0c98547026a11cc7f0419382f605dc0008ce919c6342488e8ce100c241bc0f680d10562064a0afc7cd0015040e298819f005a007c58f816b000216cc2d58cef1b86359c8bc806101a207c42a3866f1fc21b54226865b0205052600381db02be0522005c0010016050e68081331c21002e00381e10016050c7f384b9043704cc70b421582660c9a005cfe7000e00040058ce3023e01b20afc2e3000e2c7c0b5807d0bfe090c100815f045a031c4e9877113b612e41df8dd3016e069433e42018002338c10d8cd882933f9c0008cef0292380a0f0cfe703b737b425c806d00021a0a0b6c649016d057e69781498972050e099806d8b6e16ac16483270431001e6cd800700020232003c06d000e030405c80010b6e16cc2d590ad028634046e7815f05a235cc158816d1bce0894016814882db396c2d985ab05c62c1c580856f0a862bfa0afd18f0287001c0bd8142828f153484541438b6e16ac0a182d1215a01b41c08007018202e42d98147044a00b405a81498a863f9205ac00119d233846878ce31a120ac405a414782920b8c0ed8146829337cc6e08d65056205220a3cb0115f215348df40a596022be41de8af280db01f400390d91c6e43840368e231b9239a4710911b065e14d40bb8d6d01a202942a68ddf21ae45946d6803d001e185c39286a921a64172052ce37028e12e40bd8e2880db16ac0038e370b66152c06080b90b6e01b46e78e5b21fe05dc052406d800e) (ReplayFast.packedGroup 6 0x20f638182f5108e0b5c2ee883d0bc2177c0ca88c5130a0c9c17c8953165d2616454828d050e234443181ff0ada07a47fa8f428e07211c16b85dd0a6620f42f085df0b8e16bc52f84d7130a181c0ca888d05ee267459e8327051a2c7c53587030ada2d2a59ec88d05ee267426b82f9220e1cc439986270bf22c7c0c784f512a60c6423d848314ba09a452c83990d322cee121836901412c7e13a828d14d626562b6858c930b177c52f84d7108e177441e85c70b4216ac3048985133a0bdc0ca888c908f177441e85e10bbe171c2d085ab1676211c17782f105da26744468a5f147e0bfc4ca8a6309ae441c39985f9130a1824265885714b9265642382ed05e2065c44649858aba265453548479676295c4c2884716b9261617989cb05ea22f42ef8b590bba20f42e385a10b56135c58f860d0e6617e44c286090aba26545b24b1f8ade2d8a4c2c4cb16ae215e23e84f2908f2cf452b45338bbe171c0728847163e261459d853310ae0bd417688bd16b22d9407a856d16ae2dbc5a48b5c96df25f426b86bd16973f4c3064b49963e261442b82ed167b0bd40cb88bc90af14cc58f89851676211c07285e10bbe171c2d085ab14be28fc5358a5705fe15b417782f10c1e2674446872d01ea44c452e897d081e298c21a84c70c12158c2b08a5b06a22992299cb1f130a2cec07285e10bbe16842d5853314be28fc52b82ff05de0bc44ce888d0aba03d43048a5d098e215c5314533963e261459d884701ca17842ef85c70b4216ac17a82f305da22f44e58aef16b203d42ae829916ae182420784c716b62d74269897d08fa1af47e986c70a521834299845a96772da41768a6e930b06544c24b3994de0bcc4f04b2194c60bcc4ea498585ae2c7c07285df16420bd446288d5166a23244c28b2f965e230a59ac2d7164d2c8616b8b1f01ca177c5378a5f164229744c28b2714c52c8616b8b2e963f2c7c16b8b21165f12bc2fe4b21963e0b5c17382eb01ca17842ef8b21114e225c44588950602215c44d8b27896217f2590c195163f0b9c17582e501ca17842ef8a41111e2a1c53b830101ea29d442b8b0b832e29ea50aca83132b15b480e498f91860bc45ab498588fa135c818897c92ff142428f497d881e11f421848ab8a6e15cc3714857881e215a423c5dd1156211a4a9c47d1287135c883891d89ea17e439948ab85ce0bac1728a7f032a227a42bc47d220e10c4360c6c10e5d211e2ee883d94ce0bd417688cd032a2d8241dc4c3072d20d62f0838a8aeb15a430743d98b720f2a1bfc57507b10dd61ba801906fd1fbe313858e87c301441f087cd86660dda3dad1310dca14742cd842e8f4f103c898842e8ee3170c304475582261cae2f384788e53179c165472786ce1c9620e8398866b16e41e783cb00ae0cd41bb4723883a0f3238dc36d077d1c4e2f381130595154e2b485528d6f14441e545758aea1ada388c4d70e1f1b6c279470b8bce044c24c8472897f135425f470984d20c52380c7170be1036e2e180da8dff03e41c946fd8a26144401746fb891613e237ac289018506360c680c28de303d41e646ef8f4e0b9c3f746d18b3e1b421ebc08100f60f5a375c08100fe1b7a373c7190df11b8636787190be11b7e28585548daf104426046d58106030a369c01503ad1b2e02880a08d93006c03946c582f6030a35fc5c303b91aee35d8f75074a3dc235dc3a107463dca35cc04501411ad613285910b011ace2b183ec8d5f05bc15880fe8a3314642df46ab89921aa62e286088d4f020c0b244dd840a137219ec4cb0c110cee19e833b0b7d1a96158808d20fe07aa351c41109751a8617381448d3f06848cc907b03d5060e03381830185024e03891610125078603381e08d3b0f4404945938b26182234dc25721b91a5620284070b263fca348cff308091a3e27f819c8d0f1574122468384c6061c0614681892a107434c467f86560e1233ec4c9079919ee019806e8cef00b40ee41f1a0fe07c2337d007001d19b619883768cd700b41bc458584e21612333c42d01d50a06140800e8ccb0cc40364663847a1822329c4c90c1118fe83d84dc87d30fa430440918122194c31f466187ce028a32fc33106f5196680580728caf13140ce4337866e0cd42df46538c6601ba167c411069610ba163c2c70b620b3a181c67b22f60c0a004c07b0011018603086868ca301fc8ae43c781020f1a325c0632249192603d91628c8f1704771464580d6030a321c07b1b4901ce02e807280df0174037407180ba01c20a2c07d028907ae03081ea812b01ec04a421780fe085a1c4c06307110e1e0318386812301ec048438580c60e120f8c06103e107b603081ec83df01840f7410980be0422080c05f0201041602f8104820f017c08340ff80be03fa1e1c0810785024e03d8092816b170405a46418e361c3a31ec71b0ddd18ee38d86c88c3f1c6c34a461d8e4e1ae230dc7270cfd149e38985268c2f1c8c8d544e58e46139230ac7230df9184e39186b28bf71a8434745f98dc21b7a2fbc6e10d8917d638486fa8b471c24378459f8e121aea2bdc7090dcd14a63958528835b1cac0d645758e561bd22b9c72b0dd515c634f86d68ad71bfc36544ef8e4a13ba297c7250d4914b639286648a571c442cf45298e16167a0d6c6630359003e30f800e8a4f186c00744ef8c2e003a272c613001d)) (q (ReplayFast.packedGroup 6 0x1eac6c4c2f50e9d36061d18d5d1f8535c66b88d809b0b10143a68d529b0302f403584eb1f7535c66c28d8107420e8c6b881311f6135c61d1839d1b023614098840507c61d3472e8d709b0b0e742a483a11aa23b6c202874d07c635c22a4c06b1dc115162a485ad0a89360e26487229aa3008400885c50b860dec6a84d819daa04ac1ce827b00d636047098f8b074210143a68d531f09360603580bd074613ac7c64d7f9f2a0e8c7c74d7d9f120e847c74d7b80d63e3a6bbc5e31a9135ce2e4860c9ae309ec3044d6f804200442ad855906f135b680c85f287870cbc1e1427b817a0194275827a9ad715641e54d6786b214bc3184d658a1214726b1c40f207520ce3c982e70fa9204e14c883289e7073473e431d89e60c744099026902f205c23e84891029205e40b847f105d209e24184890ec2209c3af4d618406081474b4d5d817a13aa645c2f905a120ce284897f0bb241d2413c06b00ce107423a4813817a177c276431d89e63f0c18e80671e090c7618e8455101f01ac7dd47c580d6019c0328eb11cee1154755431d863a0b5c03384f300d611c43d2c80905da1e6218ec4f30f4a019c035847100d23e4c7c68ef31e7e115418e85dd0bc21ee641987bf03d21d823d2c0bd191613b23a6c40b0ab610123a3cf531f7614d47e344f3826e129425784b308f620d468084f30f721f12279cd01106a02f425284ed096611ec05f8d5d09e60c5c7bf87470e9a17641c18d608e9b206c17f88048e8f203c17f885489e702f425284ed1aba12bc23d838b0b8e17746b087470706212441384f30db644c40ca897d0e9a039c3d24747895e12cc23d8813102e13cc36d9131032a25f43a380e70f25358605e84ed00d220e4417883309e61b647e9860d0a6a3d4a6aec06b1f19356e1018e9883bf004400f855f0ac6077a6a9c3e30c11353e3f582e70f411f3e17387ce9a7b081c1028f1c8f8315841e247b98f721f043df8d3d0f75352603580691a8f143c2a34d4380d6019474e82071ed134f6207903b09e61b1c36c46538ab6194a69cc5e7067534d6195839f070934be19983c8821305a406881089a530d042df4d2785da29aa691c2ed14a5348638b86e50a39347620e85e70b7d346e03683b88d3312ac34c4d198b3a0aaa689c34f1a23142c28e4d0f869a1472429c1791079214628783ca8f9b0f3c1e580570f991f262f3846e8977135425d47c78ace14342a747678ac60274121476586b60dac0174763817600940fc876f0e4217ec3b187c90ece33dc42947638ede1c842fd87c70ec602ec3b285810ace3e623e3c76f0e4217ec05d8089010e1f1c7b08f910b0221442a68f988f8f02ec3b787210bf6160405d802503f233dc7cc85670f8d33de0f48f408eeb0394155476f8ede33dc3ba4d0d9ec23b241168f6c9a131b1c22e4d0584623afa680c5dd07151dbe174876e99b314ac5d0c5f7085d1fbe2ac86088f5f0ef45e44785894611ca2fdc2d70f5e34042fd87850edf0b9c3b747858f0a1edc5d082750b9e17bc3f7871c9957020c0098087004a07741224ba18e420b9c3d447b78106021c121823f0ac21f4a3c5c4a7072d1c860418087051a32aa2fdc2d70f5e1edc68087750bf62e843a145fb99b2070c68280e50f160a6415585fb0e4233ba682c083010e02140b283250c0e090a680c2e919ed33f60418085099603d40b24cf785e61e2a679c0e502c933be2e785ee99d7130c249872299d30c041894ce78392338e285851e99c30ef425d4497892e177c81347af8f5e1ff266ec3bd0aa933660418087064a08fa658c013195f00940eb4cad8d7e0912655c55d0485203612180bb0529201e12287d3802600940ee47c38c561c8216fc2df0fa60bac173873c8f7b135425e430f806601c48b0864285bf1f4c01180b9022e048408f8cab05be02e405d8195061d1e16173878485bf0654656902f010e02140cb87bd1eba0b7c78347bd8f86122c40382fb0f791f0e40682fb0f8532b604380851e123d7c1718f7c9957008c05c8121022e1f4c0ca811f19160b9440847af85ce1eba3e9cba10e8606543e982ed0f15322e2ef831c990b039c3c54c2f81760a425dec5df094a0c725d0c2f50f152e7e13381b703f52dbe1308b3c969701440514b49837a06fc2df4b3d835e07ea59dc08107e2185a597c5d10c1d097e12f821e963f42a438a4b0b8a163f7250acfdb0bdd215e0338856932b1b9c2a849858b1a254e313871c90af01ac238484784c60a3a34ec0c500661a3c27f840502ae1a72333c0410ccd15e62a68578907b021c13480c28c9f0e9421680710c9e03aa0a2c169028a45dc080473380ae00ba398c5150bca16fa381c24b034608a410b45338e060bac17385330e62066c0ca889a8e630b9c17582e51616223a299c5e10a661c0c17282eb05ce0ba441e85df0bba171c2d085ab0b5e1cc453f8a77111e29044cf84d70602441c39985f9108e18242ae8a14908f132c42b8a748e630ba417382eb0e620654438473185ae0b9417582e7107a065444f88971116135c18091070e621ccc31385f9108e0c9c0c7895309ea0c6444a847b090609a41cc83cd1122181c2648b3a908f09d41468995114520f65438195114d1c0e423898505ea20f4381819511a92616423819b14de1c0c531483d908e0bd40ca8b3511911c0e423870305ea0bcc41e819510e9) (ReplayFast.packedGroup 6 0x3ac40b883f508b20f9432e81970ae21d24270814f1cf6056425c8e6d1d5e0f7c050406f80ca3a8c1ce806b00de03146be8d7f1d920f9c282840480df01ac6be839d1aee01ac01080111afe01bc7c883dd087901be1ec809501b601a47a081431eda466479280671dea03340358d7f006a01bc032819f073a02041f7832f03ca19543578f810a0a0c8c202840b0cae164a0f2c0671dea01a47a080bf00b613bc6ce81e703ca3d84310823502de0a3c1918f80812b0f6406d8035073a02fc035806900ce016c00f863121fa35f46bf8f411dea1414066840507a20f741f38f911d920cbc04a8d9d044e087c7b043e582e2116408043d980d60f641f28d7d09f6036c03383e500ca039409d43e587b201ac34a8f77026e0e746a88d7701b60f6434e806b00ca08641ce8db907ca1a4234ecda5019a03241ce80bd00d601a402d8ecd1fc63d247da824d028618bc31890ab21fa1abc7cf83210d3a3eec0b88b3a9aa30f64035813704f51a566a88db30d2935461ce8d7107cb0e7403583e504f51a56035806504320e7434a83251aa2195e05e84cd0cad36e61f3827a9b6701ac7234dad85fa11026d2c06700d63bfa6d1c06b0022007c35f8db09b3b01fc0d284ee9a87179c16840eb904a123c415403b8076056407543d980ca01ac756415589920db41ec839281b7036c0aa8d9d00ca350a6cec15500ca3a8a6a1c1311ce91e864a9858a8a93019c0328e7882ab1e840aa8d430a9105560aa806b1af9364611880949ae314143a647a18742055406d806b1afa04c476d415581b60e74010801102aa10f61bb84a90809055621e80db02620e7403281550f41354e0d081ea9a8704c406d45018c5217ca27dc39d1a8614040358065043213ea6a1c39d00ca01ac10c84050f430f8c27d46bb833e182221ec39d087a01940cf84fb87ca35dc304443d873a036c0108011087a0f8c1bb40db873a008400884fb01b61aec3d083e306ee130c20247a180d601943d08e9d074a3e0a3d0c3a3073e3a6a35dc0db09f60e7403580651da63a7c7c58d7107423e1206dc4fb073a008400e801101b6131426384c306ee1aec07d87a08ec317342f846bb803a004407d806b00ca1aec73883a51dad1aee1d1839f1cdd036e27d80db09a2215c1ce840507c6132426687610f421aec16b8ffc8f4301ac0328e731dba0e8476c476189f60e746c884048d770e7440b8d53104113ee03387a10d760e8c78180db09f61e8435d83a31a86134442b87611ef5350e0348f508d7701ac0348f4900d6019c77f84fb0f4200041ce806b1a861aec6fd8d6e9a871e8410380db1a86134442b8d9d00d604a476e4d438f4201ac27d80db09a2215c03480671a863e2c7788f3d1ed61d8622c82070ec1350e03580db09a2215c034806707463bbc79d8d431b3b114c3b047a180ca1e847514d979a0635ee13986088f4304a43d04d5180d6019410c8608901f254c89e47a1873a01ac03281551aa113ee1ce806b00ca1e8427d880f1aa339c466d8e73073e35bc737480f89f61e841ce854907420e8c6a88d6f1db113ee3d0839d00d60194094880f1d3a3a7c678839f0b263a6c27d840a901f01ac6bf44fb87ca3fca24ec2f50e9109ee7d483a51f71077e0a88e43074a38c20a8c3a107463ec206dc39d093a09ec06d8151101e0e841d18d7b03be13ec7d74d7b82a2203c06d839d07420e8c6bd8d859aee38ca6bdc3a3074200041ce860907ca3ec2407c0db00d63ee40a883a504f6203c27d8001073a01ac7d48e471adf18241f2c3e51ade101a34fc2050d3d354e243847f1055110658f913c83bf00840088441098a0dda0a8c27b01b6354c0ef8d971af605441ce8d77080e35bc7f84d7b80d601943a9cd9d1d590fae2ae860883bf09ec06d8d531b0a077c03580651a0633ec1cf8cf883bf019475981df07fe05446d18ff100ca01ac74180691d1602fc00f856307d60a4410f8e6b1d2a35ec10187529b4701946cec39f1d51077e0a88011003e077c35f8ff09b0b09ec06d8d5302a20e741f28d771fe1054605e806b00ce16d42d581509af708b41188e7e9aef008400885c50b860dea6b8c02100220f8c22083769aa7019475a40db84f6127403280db09fa04c47504849a14208023d0c06500424004182c30504351d2e17387f881b709ec24e80db074201ac27e874a81b709ec24e84fd01b51d2e0988f8c81b70e7428084a901b604c47c340db80020084008837b01b60dda13dcd71063a212c3d0827b08f61d2c42483830b9620bc2f687172262354c1d0847b093235da6a9c27b1aa612726bbc43710491d2e13d849d0e96354e03281311d451d2e18e839d00d6008400881311afa10fc25a8d7706f509ee3a58d71063a212c412848d1b2e35c418e884b104a12343d0827b073a00840088d7b06f60ddc2e1855f1aa535ee1d08fb08f4335c418e884b093a1d2c412848d0f4204c46bd47a180d63ee23a5cd71093a03d43a582f50f4112762a4806502aa0e746ce83a1074635447728edb1dce13f46c241a98bbe127481341a78352069c2944da18bda362e29487149ae313c46b88d8b1b3b019473a4d8b89e20c746c58d9c8d1b1a34339820c9b3b35c40328ea3026235c46cbc0651d65365628783ce9b23007400884c9099a03ea6c7c5b90b5a11d26adcd5b1d21363684981ec9b17123c244882b01ea))) (q (q (ReplayFast.packedGroup 6 0x399248cc1cf039a2462732ce651ced21de17682f510ed21fe17a887e9daf0bcc17a88829da729fc17789ac93e70bb44f94ecd80ae0dea75fc2f310f93aa67548a7a9d6b15bc2e8860c9b430a646d04ead86a21ed24f9c2f313e53aae17789b29d530bbc4d44ea594f20bbc4d349f59d4a0bb417989f49d4b26d41778a869d3f16842d28540912b268c17b88949ca7394c3744925839a2492224c01708913a6e17b888a9d33135c3064e9785ee227274ac5730e293a4614c85d90a513a2e2fc8a689d0717941664e7f85da2272540c2ef150139f62f3811308e539e685789b490ef0bcc43b4e7790e20bbc4474d299ce2225219fc33f1a5139d6240848b19190796016801903c939ce286856f0a9d39961788e649ce30bcc43d4e6f85da39b617989e490ff0bcc43f4e6b85ee26ba734c2f313dd399617b899e83cb0d0419981e49cbf013c050489b85da226a72dc2f514f5394e2fb84369c9f0bb4471489391260bc45394dfd9bfa0f22725c2d3064d39262b285949c8b07344324e41996e11f46494e3f86a2405271dc5e30a8138de24088fa9c5f104404a498f931e0bd48b64df981e200ba474c8e91bf1320e26b8c82967738bc59d46ff89920dbc37f4e2f85da0b9c5a94e2d80de2062402c06f100938a61738b64862b05fc18a46fb89161bec2f94e2785ca299a711ca6305ca29ea710c2e716b9387e1738b6696d30b9c5b44e1d85ce2d6a5d2c2e71749385e14c82aa9c27044c3dc4e118baa0bfc3074e0f8312030a706c34120011bee38f85f90df538261758898812b14342e580948aaf14342e885569bfb0d046fe41bf837e06c41e7474d8b961d343e346e18b92122c37084ba9c07227c1788a7e8e331c643974c33891612346194c358916123461a4e0186ca21426ffc34310a137f619983ca91d30bd417688e89bf322941788a849b971c5c2f748258b921be641286f891d723ac6e54d9d8a1e36726fbc2f5120d37ce37b87058e0a162a6f6c50b1011016603a805898eb31d463d44a18bbe12842374d9d8bba1502472c8e51b3931d62b68c7491d70bd417688ea9bd715a42b78c769bcf15a42b78ade983b12142478c1c8977104425d4de5884a16fa395c425022a1caa6f1c7b50e2d377e26a84409bbb0bd44704ddb8966409a6ecc50b0015375e00c81dc817f007c05f82249ba7374c17382ed16ad374e52e82e514e937061728a6e8aaf37042ab4b1f8ace31e22f8cb1f0be1155e286856f0aad29a626b84f4919f233c5344dcf86ca0efa6e6c8a305e22a0a6e5c8a705e22a1a6e3c3711b8707541df47198e3244f26e0c6410df136fe2b68b2e9b730bd417688de9b670b4c163479380de1e4a61dc489091630ea6b7c8bd1add1b9e175888e8aa71b9c2a94da594fa0bc444e4d9d91420bc45404d9784d616526c8ca6b05d6228a616c489091611f46164d8b82ea06725d4cba90ade2ec26c2cd8511930bd417388c89b0b298c175889a9b073604461c2e705ea230a6c0c89505d62972467c2f5119d22f617682f505ce22f2472c2ed05ea23926bfc26b0b0535f62e485cf14a935c653282eb113935be6a88cac9577122c23e8aba9aa30bc4172888c9a430b647094d1d8912122c5494a6994d20bac4504cad911e0bac52b4b3b94e20b9452c498f91220bac52c497f8c0632b2352c2590d4900ee067803a84f700f46c8415182a209ea4a9c5c51a39236e13190b0828b03440a2465184aa19421e3c3f3078d192e12b864a8c9300cc324478b89861e2a347c17b0d1d190e06286429157054c0159085200205fc0014869817e019c010900100d244040014831808a3fda417c2d71779209e07a83928fa30bb417387d0904b1c642f74817835e07e2404c1cd0a3d1eee24a83968f73128c23847a584c207fa3c1c029002a07723afc32503391d660d781fc8e9b1b9c2f8473f8b1e254c2f9438986560e2239bc26b0b011abe0c384ea8d3b263c17282eb11b51a567c88f990a9a3d82348c4c3079919762eb85cd0ba6333a32bc5e50a1e1502048c033012118b62df83370c43145c01743e58b920f922b8c3312005111e0db84468123031404845498a9215c443881cd10fd15c60e381c91139152642f8869039e218227ec4c707d513ee2b6860f0e5e187c31e82b50b3a14da279c50912fe15b445544e984c207ea270c5cb0a1234842f743d987b22094242882087b3122c240882e812b362c2f7406f80ce0f6404a806f0a920e8c781443d89920e4a1f2c62d0c19079e27e84e883cb075c1df4095812a01be09b806e82871d7c39b80e70eb102560a1809502a20f620a1c1430a060e741ec809507460e846c280011add050e1ec806f02860794268845910ae20dc16b87a483cb079c1ec414387b2050c0f281e79b0202520f2c4d108b2215c417414387b202541d180eb8be6036e38f85f909f1025606d809507b2115403780e501d613fc0cd819710ae2024178874881d70e7403480650022007c20280eb102e20bc410848f09920f3441b839b0b5e0b54157836d0f32077441387b909e620c2075c06b00ce11c46c184d1063a03ac244848d109502560328d0300d23a3c139806f07b2036c1ce8095080a1d340a183211d4a182415882d3032a13243dd873f01ce1e0a0a1c06507b2036c04a839d080a195c3a68d96812b033405e8065003a004427884ff10ae) (ReplayFast.packedGroup 6 0xbf45ce4be9954a0b9c5c24b8389aa10bc5c182fd17d137962f38de487c30f84330508b85ce267a4f6c9ed07c9411e151908a8cc301443304dad93fa28a42448a1093db27b46d684689ee3401423a446993b215bc4ed446188d211842df49ef85ce27524f6c9ed13dd387e8238608944b000c3044a1b94521354511484d945628942698a1a908b213470f43e1908a3dc41f0508d9f8a3e943058fc2a1170a940174f6f9ede3a9c1038f4492970bfc180894aa10709bc0fd48458b861564422823b2106421604e8404a10741742ca9047a08e000a787cf651f4a0b8c7874e219c4229ea58ecb6706022c72644c4d7191141b689e83e508821c7c17e85f909ea2ea2422c051013a211275ac3e508822c641808eb496332c642b78b169d6b2d8c2b78b609d1344f4220871505fa0bfc7e98b011d6a2bfa5d4cba91755213610482031d1121162ac85c3079e16cc288833d06ed1f3e426884509a620e23c7c78f05da1f3a81fc2d91f293cce7518f6d040e3d02749c5e7084a0a942df4c8189963f2401780f1079930e661c82e505da24a261ec2e712b930e6836892a985305940c48fd496fb30e45be8c28983f2f2c1768c269817179c81f4bf182260b1a3aac75509692bde17e82ff15ed2f462458af497972f2c5e88bf10912302a5e5cc1f091a122c5e54c39987a32042448cc896fb12342458c3881b340e406c905096232df481c8717226245445888ce916b52db62468b6c9c3f3ccc69e8e92971b2e3417682e514d92e3670f8a84961b2d5c1808b0c960b0bfc17e8b0496fb2c346748b5696eb2e345d18b7d175e3f845ba4b91881e2e425b4cb69150d417e30f872e81b3417c38b82fd22622bd48a88af881af035c06c85bea0ff05ec276507b82560592359c4cd0d650b562f082d48fd71fac26b87e08f1f1e1c172878ea0ef0b9c5d74b2f85fa2cba839ca7b14e229e45398a7509aa3f82837c2fd1251325e2e58c96986f17bc89e8c36a0db0b9c4a5506794820c0452b47198e3235ca831c2ed17cd417e17f9050a0bb131c304505b8bc6150a82cca711a1f142c68750558b92173464c477780de1dda2aac21107761552825c50b0a9d11762e9845c990f10442078c8689370e3c24d83b8862f098c18b500b8b9e2a027bfcf7f201540ee25882ae99171cbc70847058dca1c1262cc48518b1188628a862088bb1b1c7e9841709b6117430880fd1915285e26d8a169fb70d741c94f698e323da2316c5e30c5917c62e485f09a13342438a4ed786863d22320c2990baa1902754c4230a2a3b624dec2f3137936862e78da08bb717b47ed8ce28a57176c14c852a897b105c76b84bc898313047544ee188360a843864925924a0bcc7704925924a26d2519c2f314650b5616a838a9eff0bb47bf500ba0162a0a818c4d509ae321a80fc2ed15b5001626a8004a03b03d425783cc93db15bc4f645518a161542806c56715c5402e17989f09fff14342ec85670a6f07a429b4ffd86c63d2276bced708b939a61de83d4935f39a44d74e6d9cda29d24f1c9e305e629ca7f8c4eb08e53fbe1e5805703ad1be62e586f90f8d1cfe13e873e9fd315b42804fe5884616fa2cfc4890b3d3f861a584891f7740c48a84fb189663d7a7d7c76507953ea62b48e109f17015c82583769f0b0ef43e34f3b86d60f02549c5690baa183214fc34b202d0a062878a9281d30a8414f828101d138ee71d867984de07e2293c1a30a4e19e48964aed8a1e0f02572c2d30e252a4e1c78e3a8e1f15646ca46d18ab20f122cfc4110696167c8a883bd22622b0c38746c388220ef4244859f869610bc1ea859f0d8512ee54e8aed15262b1c57283bd069612ec36883d49d57028c0b24d438226350a737c5690b151b861de86e08f7b10443de4d1d89aa279a4cac9950bdd27ce4f98eaa985b39bc6164c6f8baa183a62bc4cd0abe006404c83711ee930a6638848f1851140613c8f3a89f7175427d44338a0210ca60fcc1f17d530de2e58ae2985b268c1778a74985732942088c6e984f309c5498ad109122ab2613cc271a3a123c5444c27951a12345524c1f891e2f1a60ecc370f25120e60f8c2d183a120a60fcc1f1856309a60fcc5718de121c60f4c2b890212346154c91a006151261bc2ed1009309e61b847f1921120e62e8483184d3a962e485cf0b962d32573c3bd1d492b0e57384d515852d2e26580f516960592545c485151526964d282ef14ed3e0e7c18ac909a62af27c1c4d709aa2ac27bfc9b105de2a0a353c0850d4d3df628981c09eef096434f4f75a0020fb23f7c5c30fdd3dce2af83ca9ee30db46974f698ad235ca7afc2d70bf93bfe2658efe9ebb132c23d8e6a9ea7135c242891d1ae53d2626580f5095a0e6a7a1c5af0872409a79fc4db1ae53cee4c2913c9e1315b42c54f07a006151a700c55f1c013c162af836d07953c0e26d860c89830bcc17689e8827b04f42604eff895e39aa779c55f1fbd3b5e31d86ce969f17242e78b4e9cd30bb47344e6b81ea0e6a450ced71cd62282641c4d519053bc617f91069ddf09842ca4eab9d562a12773c1cf039a248a772c4db09aa3242771c4cb104d323626d8c8c9dc307244a04edd9fb617b2412c8251ce53b6e2ac88509db3178c2df4e778bca18b20f2c55903c939962be818c9503285468849af950226ba5d0cd110dd32e84374487790ee)) (q (ReplayFast.packedGroup 6 0x132c41341bf804203640d285590b860d84202905d226a0f2400141b38a26074c1e74091837e0892010c0d9034a15640488edb1b2a143c0e9802106be06cc121821b22ce2c4210dc57d044906ce0488021099a03640ca81a50b8606cc2668593226a000a0d9c5591b2a02942e180890d760b642f28d4906290086048850f0ab21f3476d80d91b2a07541bb83310042009c19a9013032a06942e1862d032e029435d86b70436120c0d943158512383a10dc2d90bca39dc15c8546837b3b946448b048317086c60d409181b2069439580910d6638346b540918e560ffc2ac872b2092024426685c3096a120c6bd40918e5603640d2855901221acc70683ca81231cac0c580d903a606942ac81bd0486029405f8b9f010e0754113819502ae0d7c802802f084a1adc7a08ec91eda024475141bd8e5613342ac85c3037a0f2c2d98592837b06940ca80d90e56062c2e1855903aa0d7c5b780a50512133435d82d9173a0c540de808500d6411a0dec3150b7a1ada0c5c4cd01b206540d285590b860914123859f173e0a241b88ff7031606f418a86ba8eef44ac001472b832e101218ac2d9062a2e7235bc2d90bce044c09b84748123081c04846638a2627fa32ec2e505fe28fa316c4c708090c5618a8d428b3f15641228247077e0a24289822488d3179c7f243d58cba325a10acf2b1d6608147a8418b848a091c144822481b306544f9821501b211ec51485590b860f5482e818b0b6a20ea1eac0d9032a2d441ea443385ca26721eacb3b091a39b214dcf251d9208bc7b04215832a28a406c821508f6307c1b68e6a843324b42478934842b065406c82151eba307a10ac19501b2307c5a5837306c2021423d8777190200a4100c1751fa9062e2da83cd0aae04a40cf40d981b20ffc0c5414b842a08040a5418ba256170c2ac80d9145206540c580a50d6d062e2ac85c320ba16cc1df84330316417206cc0d9141507961738b7e81b303640ca81e51db60d0c1b689f304320bbc81c87151fa62da417e82e7207a26a426a89a6843340e438b829b16e9079606c8a29034a156410c836d07da07947ba4219832a27cc0ca821905de26bc1798ed307aa209210cc469043227b2234c9ed08d20bf482889e909aa2812219c84714490a6e14d83d5935e278c1798ae68537187414d861d05ce0f54539429b87aa2d5206cc0d9032a27ca139cf571a0a3c620c5d049031503660ca80d913e906ce0018273210241ea06cc1950ab2170c06c8edb1b2a143c331835f06e21b4c0d981d7003e00940d7829b1622159482882f900060d0c316840d17050a6e33183dd1db5036614d8b1d0b3e156451481a507da0d0c0ca8849086612d406c84eb030241ea219cf7b1d9e08c41168f2b04463d9206cc1950ab228a40d2859f05360fb41a188491fda315c06c87c90e56179c20685b90b7a0f3c0eb81af23720be48408cf30865036618880d8909340e438b913113da275442489e68537065414d4a0b832a27d24eac5f30e2a3f4c38b913113da21244e98a1f13d22cba424d15109aa282a234c46913a9062e10a80031092062a5cec12902c92dd684589ca96d30bb44ce4b6785ce2d625b1c0bb051d2d4617682e505de2672590c2fb14a918b673b862d05b212d47ca4b1d832a211c51485c30b3e000c2c94b11a0b632423e4c7550f91198e2ac8edb1f1636522abc04b1fed0a6e4fa8663053627cc836860b0aad2b06060828e9453131c58849ff8ab20f3a2cfc1e52001080683480af045a0802111c1b10445155e2cf8556836716ec0d98fee8da700a436949fb9e963abc1038f78900b015c1e545578aae2c822cfc3e509aa2c742cf82e9134d155e81c871722620ba450589ff13f60b3c50e44bb8792144419983be853712ec2ab8cc3175e28a414d8ad08aaf281482844bb8aae20145a884ba8aaf40e482887151fa640f426a8ac105e627a214dcc2b18a232f465282130536155a4f7c2f313dd2d6e1748d16897712ec5564b5185ce2e8a511c0cd0201286e14682468aaf0ef42ab4805900a13541748b74940b2ea417382e9135120165028a231422286c402459f94ba298452c859f14b52c7617382f308d311a44e984d50e3121268348848834b06540d24b11899a1012582d07715a12b0e80080029443013c05149fd96d20bb46e048279f92209a402cfe113f91dde3bb82ef100927a6510856f143d1ade82e819f026e09ca325c11318161ca41f0c26d03f50a0e16882d884970bb4531414d829a05dc07141a59586013c0d283e10ab2075c28983ca84372f0c17d8b50843334744f441a587c23b6c41885590b86089c04e86b7210a131c82e85b3077e0f2411c823b1c3e086c0018201042a0a0c1888df5049640142a682ad032608640d2864b21e2085a561c3e10da11ade1f085590d6d2b0656184d50ade2b02331d07305ce2d5c5a98b5d16b62d8c3618b5487c3020c2ac85c307c2365458284c70cc208ec331859510d23992582d0850cc12bc62f290470b7d25ae5828b1c92970bf457840d985b203647c049499292257417d896a928b252c8a0894481b3036458282e916cd03666308b110c160362588ce891d69036606c8b10908b21147408d3d1e2110ce220843317062e7426a8be898c729d41738b5698c30bbc5e54b9d98c615bc6304b838be61c5c898831307ca2e0c5f4915117fa) (ReplayFast.packedGroup 6 0x17042e280c312460f6441b49e38b82171461385c31b5a073c4eacc73187632da4cac48d132927066188c3b1841269e30285c30b8a180c009802701060dec7ba8404932b123c634493f8b86171432f41778b42169c0bd817708e5248e48d80c28be317c465c491b8b42169c033806b08e9216e57082e7176d1e663cc8595104315dc2a147998afa030a3a4c5c510421d2407387988a6f176429b46db8db61e942ca48578a1a159c4ca48558ace162a427c2750af50cf62e2833c8f6b1ed4380466b802e19aa425c561079d2106264836d072d0c5618a802e8f870c042e7860d0f8644f2306c1e90c1920e641c8d5b1d0d20e641c8207040a3c8241ccf1704123ce213ec91b04fa283a416c41d1057179c0898474903b13546b9481b8b9a134c80d481989520e6a40ac9d7133a073448b470b883a1c2a3ffcd13091a3b723fccceb0986124c342c055072d19a680a840f204914b620b8ce083a319a4890852d0d0a07423f5c55f07891f861ef804d01451f3e26583928f7710743dd47cb982a2d841808b168f8b00e419683d31ace1efe06280728f6309ac11247ab89920e6a3cecf4d1f6a14d47e04793990a1f7a3c3c39f085a23b23b6c98b127e073c4914769838e072456c47618ec229340e389c08ec307340e4899a858307fc0fd82c103711d5e01383788bf70b4c2fd410181a20402354c4c30d510e1e1d38570865f0cbc1f783868e9f00cc038474b802a1d2a0c0c2e713b9053e0c0814e8e9700ac1bc473b809207740eb82678ac20f2a0c2c18509d506de0db826703f10ce619c806c8e6b0ebc7fb47078ada36fc13e87068de31574120466f856e193c02f866e8db709bc0ff46d984ea163a350c1f503ad193e15a82b702de04022fac56d19d117c65d38301167d0c0e212847485c344f438e86271e1106ae17081ab060644b22bdc50b0af617d44ea851e8bd337cc2a745c787be102227bc481134d13b629a8f8e88af1b948988523055210d21cac175072902ae02e80aa87cb06e40fe43db810e020c11f8756863b05c42298a2284b30fd469a41f1810e099c06140bd87de0cbc1c24093874a0f4c049408d806a193a02dc0c900e5007e6a7801f00b6171c05e87b108f602343b041a786ce158442840bd803e016c2e3847b1a9e1d843ff808d89ae11ec80c405b80b60c743a587aa80b7007c6a787cb09661db200fc5e9017a13b46a7806b00d2019c2f8801f0b92016c81c87151fa6171c26b91071f6e3d3c7808ed10fd6096422b83e5019a05bc07f81a703e1016e00f8d4f090a171a00fcd4f0be201bc05e84ed00b6007c26b847d063a1f1441587ab1c5a210427b86db0d9a456c0468f490e9e05043fc408d89ee1b6c30e834306c620741ed82f305ea192200fc01f0119016e2f885e9017a13b400f805b011b409c41b405b9a9e01ac034806700b6135c2e9831d0f8a3edc7a78f011da21cd401a8457019a210427a86db0db21b347e981a71792456c883832f0cde02322f8c01f0be2409c42d45f19072353c24280db0ec117a62f487ff0f6117a605e84ed1a9e17a42e384d7063a212c0948f928bd317a43df87988bd31f3c05e84ed0bd217c418e87688be317a417a85d31a9e12140348f4f00ce3c040358fb708ae17c42f480bd003a03d40a78f0d02d2034423b865521221a822f4c31d1a9e1eac24285e901ea1cea2f4c79d017a00740ab814f1e1a05043c345c78fc21e6224ec47b0de20f6200fc78f0b8e17a43c9801f1a9e12142d7847b07b21274378c4cb0de11fae03480671e9e0ac478045c78fd6353c00f85c720351f8617387e08fd717a43c988150fd620e240acd4f09ae17a43ffc2e70ffd1fae17387ea8f7f03d424e460d853a0ad222dc40f08b517a66a78793003e1e6424285eb0f321ec426b85e887cb14d41f245f18be20ac46848760803f1e4c6a7801f0f561e6418e84d70f61007e3c9801f0f7e20dc6a7884b10b61f2c2f4c91d0b8e01ac03480670c22183417c85650a8a36cc2f447bf8f26353c3df831c8f9f353c3e784d710351efe7d8876d80de205200fc7931a9e01ac034806700de007c18e85e10bba1efc40a84ab105a135c40c88550eda07a44f18eec905b20e440dc4d510592066035806909ae116422988550eda07a47a34815902a135c40d476981ea362200fc76900de20643c98d4f017a01ac0328011003e12b41dc8367109e07740e684ed0f963cb23eac3671ad51f2e42d84d7106d1efe3df84d70f951e4e05e879309d6215a3c9c7d509461e4a3eac06f05ce128c3ea49e78b7616b416649e388a23baa4eac5510386084412049af8aba0a342ca49a7a0721e9c38b484b889a0f64415847d109521265a4822489e7174427946b3813a1aca423c4cb2039209e2b18dc68e37157c38d482585da354213dc0c704f506ce2b081b28f9b1b94291472b8e5629423e4c141172d1a4625486908e570b9c58046bb9866308c2478c6a8d6f135481a462d810602241f6459f82a23aca2c9c1151ee10cd608a82cc862b411c6f2421b822639f42de8728837f14441b083ca834b0bf452c40d98b7616b416540bf8bca151a010c0d9034a00840df836d0436167c052819f06da167c0e981d50d6602242ac84cb0b8635ac2c985b90a22090c1c980bf1bf1086e26580f5026e0e6a0dfc195183a03640d281bf0b3e074c0108cfd03aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7207fc44300321cd2058c5c302bd02b6016806c80233fdc00c9004801f0a342e08e1905b2004411b8083015a003c2d085a9044e04a408f80b10322065c07f81070aee0b42083c5c5057607840a188da81ff351469b80ff02a634ea07fc1a3055a11dc32a865b21de41c43288106816338642e0828d023e04dc09482d9055a004411b80ad044e02c46aa8d451a6e01dc0d180ff02ae057469d8477028a196c1719071020f353415d84dd1a8103fe3af8d8b02ce05e469d81071a9a19548778650816338642e0828d023e04dc16c82ad002208dc056803700ba089c3418de91aea01fc0d180cd016203fc32a90ef09de04443af8d8b02f2364c3288e2482230ca42e185c5012e02741be8e3306560cb472190111c99042e0b1810a8023048c2ae80ad038609140078289044e0444043812b0252046410b81790022055c0cb86491a5601dc1ec40118b8a03ec0088852842f16842d482cb036e35a468f8e0b1b8a03141588f768223355c2ae80ad038609140888e1883c308146ea41db9cce391c29a8dd482230a342e082d9010e0a2409b811f022219146bc8e5d1c8e05d622a8034822305e48b3811081c7015c1be40ad81c605d411a897f0b8617142ae80ad163a015c1fe837c815b170c0ba87d301c60a2409181db015a164469983f907ee34b46d186c4815b048c0ed80ad051a05d4071823512fe089c187864907a2055c1e485910d1e078472c83f91ca107861f983d31c79076e0718d31044e031418780e31a620f440718175046a25fc14682270b120f2472a83d31bc2164471e854d04ae00cc03d805d00e2192431781570cea184c30a86170d1e085c2bc8e35001a137c1e3417581c60174144828d0aba089c1228d15010e01ec0628033024601c4324862f02ae16443478dbd1b6e0fe40f08d5f02e2185c12e825b1b56367c0bc80691079042e02680fa81c708ec6dd40d592720b9c4ab40d38b86171400b81da803b170c2ae86f50c46020c403400f801e04a4071400f81c6034c06a8d870b861e0c6d3800f003a008c014828911b635a42d085a90596382c0fc8dc5040a068435240e38b52169c34f810b02ea038a34fc01d00461bd2058c2ad016202a40b7869f1c4a0aec6e847558b823482341c03500ef17042e280770d0611f42428aac8d0701dc2e08683143d01de2e185c100ee287c2408cb7039a262203bc5c30b82171423e84850f91003e685828d051200547fb85c3003a008c01485a50b4217142c883af00ee150406181fb02ce042c71c85c30f06032c6dd85a50b42150402184291cce35e47238dd5055a017c07f832b034214d480386ef001d1a0e2408ad0822316842d4811105a1048e0918e390b4a24fc2d085910a820a34214839d0b8617142ae8d7706ea41241f383ff162e2c74043862302220e742d085a90b8217142d382d10d061d545704b1d8b861714122897f1d992c5e5cf8b6f04892b866858e470746397249fc123073a0a242ae8e39127e2b8400b8057044a0912091c123074a2c4672e8b05826e3862091c39d0b4a16842d4828d0aba342c2148591014a20c45828541048a391c5cf839f1cba04e409182cc87bf0f7c80844298b8210a24bfc02d003225fa582c39d1fee011c00c8d572006113401a8ae7826a3972570c051127d15e612b857895b33c947a082051d452a16258902694a30bf417f8afa92970bfc4a54a29965a2e3c17d8bf293db2e6c59b82fb17f5259e495891912cd22fe17882e5117d1b06360915093d3157465549a78176020c0438295048510c620784810861246e1b38aec86db157c1b64141842602240418087010a023c7608eb9077a05043f9436d89920db431648e986ce1eea437c7e90fb60ef43f946878106021c343483f8f6e075a41bc5dd1bb51e662b18fde8ee31fa4109883e8e9310fc1bd468d81760abc2c342ab8d1a0aaa280c5690a011a9e76e8d108c8715843b8449d8ac20dcc6e1432181420912141c3511a2106968b0864282ef1c843b74105804a021c009808312fe1dba01ac105006a3862082c1a508f617042d3891b0e92127441b403594b2069423d80e5006a04140bb8282820b00d419281a50b8a041483181a5020a00d419285c11452069401a832513d104162e085c514a22a8201ac1330f3229642e08d0b1af2381401a80cd01920412141c6050ebe1a9c141410580e218bc85589ed020a38ac156832105b10a0e2d085a90b82236c192857705051e6652c81a508f616942d085c10b8a180c2d3839d00de120c0bb84751c3204cc68583a51c72269c20587991fd91f2663981cd12ed06960d28197033622f2270c909039a21ba214c2d91c31069652c819703362b642d0847b0b4e11cc26885c10b8a069453a8a85150e223c53c8429227a1c5c3e48a56834b170447485a108f6169c23984d10b8a069421684e0834b168423d85a708e613442e281a509c32abc22082fd14b906962d0847b0b4e11cc26884750b8612340d2838f05e2380c270889c834b2a540d2844095b3065c0cd8a7705e2225a52cc11f1c31294655d8ab28cef015c33b837a9453122c1768bf8944b07244d14a1f8b8617146348973039a2a9200dc01b0179101e1ef8406941f41d428e4a0b834207b612681ec940b0f9c36549f5874e38e24f9c5091d2127b60b78a2293d32acc1768bf4924705dc49143d988f6) (ReplayFast.packedGroup 6 0x144c0d783ce8097459c11f40118266110c29f853d0096323408e8135002201940128013010602ec0934065826609f42218135047601940fc81f72162086a0fcc13304fa110c7fb80171062323409a811d0a7a004411d853f08e610940db81f9047e030413685951faa181c1938c3a847704d408e80110a7a13fc11d84048ef323fc47d84db120d049e5768065023a049c09a872515a6021c044823f08be1dfc3be87790ef60d3c62b4ad3805e030c212817b08e527967c18ad3157d09f613e81f700ca27940bc8ff70026030a659c5c5090639724f2c27d03ee04cc03281351fee004c22186c5043509f6099825b04fa0c9c1368cb303f109f612d8831191a06dc02581332006117c11f8ff7008e3db409a8ed51f121c947ca842d04fa2792659c0171fed32ae17389ce98db331461a8c6c87b30f3430083d8845308a475d437786f60ddc2af8d948097012c1d58ff6966f173459b44a7894e130c1cd4ca59f920e4a234c30116c90c562348314992f325c22c84531f35325e7ce84551f45323682481af192e32340d7804900ca1d640fd810d03ba02ec37e873a9933363c39d4c97a09206bc6469049035e1d641f0873b02660362648cb750731272e2e689ca991b01240ee850f0e7511c62758470991317fc8b3824292f31204245897885270c8c14948578b96215a46cc04f03b9224e44982ed11b1321617582e7114922164ee82eb110931ae76f905a8203114c08045218a1207342904ad395a6136c5594c61991a32e262bcfb31ec615347d64c3ba1c621da619c2f505e64192618cf9909da3d0239acabd09022aba0e8c73503a12ede2b08bb703661d92228c45108a63bda615c09d0ac63dd230ac4ad0c29308e20e8499072e3fac12c4c2184f643048744623883a188c24c825916ea0cc41cb4b7792962dda60ec48b20591d5e009875698373c8c7b582031e792fee0e1857697f328141234be7810608fa5dbcbb7079503ee015801901f52f0e8028d8e976f1bf40ea83c4975306cc7d74ba783ee2fc2091c0bb208e048a5d2ca6f11aa039c5c741238bce4264091467b818a19ea1f9c3f3221d20ee20e883a96432c845374ba3852a08fa46cc2f511b121261d88fed1b1d068e17a890c832306440d145b18b6216a42db85bd109123466c882e705ea23425cec48f14852e0e5c18b9794be0bac44b4b8385ea0b9c4624b378b9e172459b46538b8a194a5bfc1bd19692dd607780f7005d2d1e23f8e8a8293178c0a44a1b8ba63a621e1c3ef078521a62568b46861f14f41874217844e085a416c4c91fb5052e847814a8e9f03143a746f1851a1bc23dfc0330f7d096624c882c83e3114412c406980d207c2393c4950e4d0f562f583d48ff3157450d477182c61f22138c41d0ff102be0bc8271234221a42328e57010a366c7f38e630972421c70380830bfe44fc12180af0ee237c21eac5c907a920f60299036820305a4080417f82fe20f25b9c0f901e218823dac35109161ed24b5c96b048d2da66f185f296a32d448a2461f8c3e0ad2306c5d90c192d460ca88ce969b132c3dd4b4b8bba36746a38d9504de205a5a3c0f706d20e624c2c9850bdd2cfe24682ce965f142429b4b1d893e11c239ac735199a15bc66847358ad215b466541d1999e33542b38cd281bf037c0a940ff8406068411880c7007a0742008c3af00ca098439a80ff0022096c00985e311b61b143288472962f0d946b547058ad21c146884b0f89920e5a3a4c0550e912bf62878ed883730b2c166826d03712b86284873293bf0b9c4ef4ac9853a1c32548c63d0a6d287e1c08474939712142ed497f8592150a4b5c1d903ba15748b94955a0560b6249fc2e712b52426173895490832dcc1738a90900f16ec15282a30eca35aa3f5c3650fd508b6045822d04e51f2e19d90028aa315a42a840cf85f60c045e9408d819e0232364c3a1017b1b2405e419d817206723e4c04d0141052625181488f572bdc587475f837a33223aac6fd0781147e372868b1a32147a102cf551e5e081475b473386a21472391c50f1e751a965d28ac88277014c024813a85c73e047b082e31e151a7e1c78d468d1f158c123468381121b1222fc45f1d8e3af41148ec28ceb134c64c465b994640c465946518b5e16f41654649851a0c9a322c41d1081188e24c87228c2b0d8c3d5457986ce0e642dc8d6a8aef15841df44df86860eec35944dd890238fa23bc2e914c50266265809906de0fb2164c5bb0b5a0b22232c2712161117e22f8f5b045e3c8222fc231045a3c6a224c48509162f9a0dcc1b903f50f6629d853f0b7d0f1e2f281f50a850cde103805a83cf061c0f3430f84de1602158c07f04aa437212ec3370e65096e2248ff68477156c2ca422184d2089c110423792120bac5d94235980a122c5f64217820e0ba41778a5683c31f2c5dc82fb1699068e5a38c1105f62eca0c8c191162a0c045af419185fe0bf457e418b8f960bfc17e8afe82cf119422f85be828b25ac0c5414396260c045ae4123a08e1ca2088c5e708e5041e17682f305ce272a00ec02d037627fc1be400f801e041c0888129026e047c66d8d0319be00d422a845319f6341c035801c8223003c6788107851a041c08881350ea9044614685c1020e0b6408e8d69024e352c032803508a6385400ec17b0039041e0998065023a16842d482cb02f2)) (q (ReplayFast.packedGroup 6 0x1ed617a8e44801734441a1850b0b9e257c5a68961001629ec53987b514e925864b1870112c1257e285895f00164164539495f92c2343c4af49199232259c0e4899e94ef29dc53984dd14e92c2e6408a7e92ff0a7452b48ab87423a8a42bcddd14f9213e2ed850b0d4e1dee0e183430aa91ba642b86e90ef500fe062803e905b143c5e146c984c225fa23cc5ad08f11476245851c803b06bc00e43c78a2e0f1a149c26305251ace2888ccc8567107c4164045808a439207fc24705660912022c0151156180402280471851024e12680fe807f00fc049425580721b22116c2750459007600b801c835709540d54555909e155435948f196162d42477c8f109161214477487385d621ca699d13d0b1a1c72636c5eb18d932ae55582e7171508ee30385ff0b7e035c11d49a39956268c1748a5c99570bcc6554d27956a0bb45fb413d868604f2681cd031c522a0a681c2e51a4d318660282ed15952d7e6308b5f05ce29f233cc5e30cf20a02446cd03111a21c2696c935091624ba446c2e91119348617a88669a3f0bd47384d1d85ea3afa68cc48b09022aca678c2f519e221ca68bc86105d624a268acdff09ed232e17a82e71195321e643842e9a13380c17a8e4e97530e3c0d9850f1c76178a470cba91cfe2382641c3670da131666418c589a0b389c53f4c8185ce0bb45b041e18aba3204378418b831607824b9ce7512e532fe8088fe30771220665f888105d6276265fc2f705d223325adcc79091632fa42fc2f505e6217a59ccb3910be0bcc4304b3985ea0bdc4894a6585ee27824ebcb5b167126ae4d582e905ce266a4d5c9b705e628fa219c9d714ca0ba44d54217820e085c219899e9a070bdc679c2eb13391a7e1a88be48bc7178c34f4cf185e63a6a670c5630d5506060c08cde9607294c1738b0299bf26c41748a6a811f0ef4109808f1d81336e4e382e9160533568a88ac49993221466482f71145307e2f58c1e99a324ac17a88648a8b0e1c2a24ccf97da12345e649d785ce0bcc4eb48fb831e23ea483c361120d10e62e18525087133361af8f7296132e7c5844ccb8a1e351c1988f06963b044c58e4593884a164a1b9c36106e533261798884935b26b41748a66998b0bcc17389d883030bcc0c04cc3925e253e173894e946728cc56f4ad38ac22b4a65ec36707820f142dc8607095a0e5a64ec0c1052124fe49f893c961332740fd497984c20a424b8c97912e10dce2878373161107de0fb858298db123c636469191ae2dc43484bf997f20f12624c48b0902312265cc3671e911bd637a8378996f07ec8418eee994b29dc1728a5e993b09841204c97821a179c2518425074e11d2638c73518e20b9c2408b9a970b2e042428b848afb17942be81f70a852d9e5b38a7699230eac6468d4698e331c42428c5e889311245fa848117d523c671b88f08b27179c2c94439887216fa640ce5f048519262f3841d060901962dd85ad00c90b2e4d784650c9101961668065059531a62898b708c8b12643224bc38a222f0a160c2610581019603283e098c30b941768a64977328d41748bb898b3318464e491798b20b9c179891698b324a4174891298af257461dc2e712810c162e285bf0c020f320a5c30502952f1e342802e9613171446b8a2a8f4f1e9c3964121826e0484166497398b231a24b8c971090a25ca560c2ed11b30b9452e435d899223641e6839706ba2dc246cc4c9083e235c5b8836f0735145628b85b90a2a2dc41e6483b84822364121453b801e2b0223cc5b90a7611e2342c6850799124e2e48b0886f3181c2ca427184e2124c1bc883a830f061c0614bb385ce2eca4bfc5e504c609944bf4bb783ea02fa5d4c2f105ea29f2186c30d01852dde07287ce96eb0d445404b25892620ea4a5c94b131d2c2626a901a9297065459d458d8ad2163209ec4cd0279033e4a58b091296033c5a9494b96ee0bec4a58b24929b0b9c4a6459785ce165a4d0ca8b1519224614a824090f321e417a82f7134121e644882f310f1007e00f8ca4862b007c18a4b73803e3242311c01f0c4520f600f883c96e3007c5ba4af1803e2eda091c01f02452b4e00f8ba8951f007c5b9417f803e05fa3aac01f0ea9201e00f88068d07007c3414621803e188212ec01f04b929c600f907c88cb007c2324a2b803e2bc237ec01f0df9273600f8e0e920f007c64048ff803e411a0c6c01f03191d9600f876490a7007c42948db803e236a37ac01f0de91b5600f86d48d8b007c36248fb803e408a061c01f018500be00f802e91af007c7e4487f877a3eaa3b3c8bf11ae0bd4538454b850a152a374c21104ea1d9a2ccc59b0e65165e17989cc8a3b0d443da85970b321ba428e47019d5a1c02409c1cd102504f604e86b302ca0eec09e484f8ac60274122458d8c4e213c2c6483385ce2d4240dc3bd0ace14342f447b996e20b9c547439586a22f1a037c35d161d019e00f809d00ce0a24266839502c9007e00f806e8eff121440d44fb83d213ea00fc77f003d1e3e7898f3504123a323bfc19b0f1d0cde849862f066d1df62b0833c8ef7172c2b3898480d7325c77d4067813a1a3a00fc06b00ce007c6ae87b8815302a4038406f80de20ca29fc2091d1d110e64b8ef884fb21fc74b89aa847f26dc17b88a882ab157c0aa423b81c23aaa10dc4cb073507e62568578824f28ac3e189be80cb) (ReplayFast.packedGroup 6 0x1c5c37b86e5050504fe09f85cf054217ba1a9c499083a2c3a150cd03059e27f2141c50b15021dec671413f842e04fc00585eb199a2f0a09fc00b07fe0a0c074800b027e03a42e785eb11be215c34e848b0ffe149c3b3428381d2002c09f8499083a1a04264839706860ffc2e788df10ae1d9c24786a6827f173c81783ff0bde1c5c09f8bd7180904fe37b85eb109e0ff45e5400b827e21dc0cb800a84af14342b78536846b0bb46e68fa911d504fe11a813f0b9e17bc38a8fd313fa3ea4681413f827e08d400585eb134a209209fc0e9001608d42e785ef0e2e0a8409f8ac105da173c2f787151fa6095c54f8fa91535095e2e785ef0e2a3f4c38b86e50506095c7d48ad685431b948178d34827f08d4005813f032e1a7444985cf0bde1c5c37282831699095e2e785ef0e2e1b94141901e827f157400580e9164a34bc09f423584ae08d4074800b093e1a7444982a110ae0d4c3b3848d0bd640fa1a9cba91a120d4c2e785ef0e3a168c3d743538ac217ac16c86db19ee3342150c69d0b9e2dd212bc00b046a03a42e785eb04ae0a8401085ef0e2e44c41a982cf17ca2fcc6018b3f17a50d4e5f78bcf17c62cfc60043478c4e39ba150c5cf08022ea42f787170e2a0a8437b8fd314e62f945f18bdf0f8e2a4c14c8bd9096e0252150c4010e2e1c7438a86f70c4e0a841a38e6f150630043618c12868f300c60c8f851829095e0058235044e173c12b8bdd14e62f545f285ef1502142c14c87ff0e2e1c743868bc50c4e109c2008e6f13e1095e005823501d2127c2e7825706ea0d1c5f68ccf179a0d2c895887f17fd0d1e540834d0729095e2e7840104ae304460785ef059f15a43d04257942a0a0c1674235801603a45928343205e402c42b856106c20f2409fc6a901df0c44001400b81de21dc077800b01d240bc616848b098103be11a8227001603a4449813f05e20bb4172889b0e7a123c24588bf0d3a095c44e872701de2bc212bc5cf0bde1c5c37b86e50e72142c5408ce306a60d1c3a2413f846a224c00580e90b9e17ac46f848f09161d9c34e841d10d204fc42b872706ce039407782d90bde1c5c3458449077a44ac7c8413f846a173c2f7871704ae04fc540425785ce1b9a09fc893068e1b946718043044e1ed437b86cd111e1e3453c83bd04ae106c09f8fd6846b002c074902f046a0bb41728a5d0916298a11ac00b01d240bc2f58bcb0b9e08d42f78ba90e2a0a842458a7b0e02301a11ac5cf046a17bc28587170dca0b3c245873317b50b3e53a8dd912c5002e167800b1f9a1c7c2fc84f911351d1644c83bd1dc2095a361c50d08223a42167c74500160b9417680e91f9a1c5c89885eb0a4e296c3618abf059e2a32361ca610d862cea3a2c00b01d20bb481788d88017085c2e785ed0e3e17e400584f911bd1c062868e9108222ff2005c5cf0bda1c5c8988715001603a4150897f0bb610448a885290a1a2c2c5d48b3b069629cc1738b548bb7387453c4527894640fa224ca791016385c37e8bfa854340bc631400b842e03a42e782a10016215c34e87011125002e5af85cf0bda1c5c372800a8543089c074902f112623842e786a7068e176c02185ed0e2e1bdc285871508920bd4175878d14f20ef412b841b054214a2224c5cf0d4e0d1c2ed80430bda1c5c37b850b0e8a223c46e82e71b420ef420d82578dd6412c36f82570a4d03a64af88e701d211244f288971532268465c88649533123c2438ab2952f2dac2438b8094ef31042428c3e934b1004010496186861f02075c0eb1549239e22489e512be112417280eb14c50d2665c802081d31124473834905da03a455a8481154d03a62e785ef0e2e1bdc372850b15023f7437583430086070c4b084810e662a5c0748555134925862e785ef0e2a3f4c55084871512225c2008aab1f521cd244bcd1915421214552434991ce11241a4895f1b4a173c2f787170dee142c35385db0dd6010c074c5cf0bde1c5c898871505e21a7439c80e9112d0d264b08b5e81d3103c1a4843101d214a24b0c8e70b9e11242f7871705da176c0e186a706861bdc28582e5042e15544b0495f85da1122473c2170892239c412847b0b9e17bc38a8fd301ea065c10d83431502257a473c44911ce27960cb882491cf112441285cf0bde1c547e988e712bf0bb454c8ab491cf173c2f787170dee1b9442786a706860bb47a4895f13ca406a432c2f11136121444b47af90ca0bd43d78a82889311245e1486590ca239c7ff88e28f5f24ac7ff8a7e8893065c53b87af0892085c6318b670ac2173c2f6871722624054207834310a22b242078a7f12fe0252564c56110a20a64173809516c129de3d78a770b9e11242f6871717d62fd4602840f0a162b245ae4a778b9e1ebc53b8449042e17b438b86f7109e2f5e37d8bec94ef1ebc2248b5f0b9e17b438b91310dca338c53b82a905ce2d5c2f6871722621c042188bd68f5f173c5fb8b231b963d241a186e50d9a34443d74bf79a6e38823d7cffd19722f746028bf70f5e2ffa69bc5cf01b617b269acb25068634445a6489b85e2226a46fce5b11bd25fe14c897e999b0ff40104cad85da249a4f8c5ed0e2e1b94688834319c6070c28586f7195a15544f84cad97de1c045f14bc3917a32b2078c0f901e21bf25a6c2ed1b492a6656d8ef11595258652e870114b5257e5468d0f1531))) (q (q (ReplayFast.packedGroup 6 0x319463b83bd0bde025420c841b03d21c54789903303960714337486b8ef621941a3856101d614fc14c85c310d636543c68873891633046518e2f197521ae82e9049028d21961a388650f8121a66508767193d21961a3853f0ef621943c6c2e70ac236543c64865868e15846ca853f068603ac1a385610b861be482e81b303fa173c2f68717226210dc8a885cf0bda1c7c2fc82a91e2e07a427c8c9e90bf0b9c17d485785ce274a1a3c53f05e614fc3bd85cf030217bc1a3914a8ff3452c2e785ed068f0d1c38e478f9cde275a3bdc0eb0bd61ae4387877b0166002a3bdc70f0a7e1dec14c82f305ce33144e98e2f139d1dee29f874d85e6452a365ccd5155514fe2e7853f0d9617bc38e85a30c4e15845a88d950e9a2bac12b8ade8e9b1d9c7378ae28df316cc42546cb8a7e173c5a885ef0e3a06041a3c34713ad1ae664180208a7f1c3c005853f01671bc405989ae8a7f1c3c5a88c370e3a275c4d685a304ad11de23b89a8843335f452a82cf0bd903ae075853f047e1d3429f80eb1a4235bc10c86cb0ff21ae4146874d0a7e1c3c075866303fa1be489e871d05ea168c47b825711e91be6623870f18f231f40f48c6722560ef43c746cb81d6209429fc2191ade14fc3fc86cb0da114fe29f86f919e114fe37c82190a7e12342458a430802292a29fc6f90432249c3318d6f0a7e1fe435c828d0e1e07f442b46f98df21d366b782190da21b2c3fc888c8df3213c10c8d6f0df2173c2f682f50e3a168c38786d10d961fe417988a110be331412b88888df3122c36886cb0ff2347210cc8d10e9a1dec17a8a4516a20bd410c8a49077a1eec37c8a4e8ef722e444588ad19e222c41de87bb0df222da11fc23f148d1d363a682f501d621942e7877a90cb1d3417a88670e9a173c2f7871705ea0a64179886511062404208c4110e1a141c42548658e9a173c2f782f50e3a168c7ff82e7119a1d3417382f305ea143c42588748ef717bc38e85a311ee34a43bd87bb8ac236523a6cb511a2e1d9c3a6889f1b2a1584446474d85d60bdc5338d950ac2267211fc2f5115d086617b899a827b0bd417388a881d703ac1b3874d047e213c075836719060864576881b10e6121409e86070f7626f209ec367077e04f428885130ede2dc240dca53148a293c5a8881b1491086643280eb06ce2bb464182190e9a22846648767198908661b38aed19061d3410c486581d60d9c3a68b38847f03ac1b3823f0e9b15842bb85b90a22144c434874d10c90e5617a886a847f03ac1b38c83047e2ce41ca860715da08642568397081a3684662850d114114fe74d899a872b03ac6ca85c306ce0efc2dc85b30b5a0f946418b39072a09d42e785ed0e3a189c10c82f30a7d21962568b728a7f163c4424395895a14fc60d812d073108665a88cc90ece26b2075c3950ac235bc43287f9043211ec365877101d521ce17a88b2843308646b7839510ca1fe4378828d106206dc42bc53f026e211210cc21910ae219e173886290af0bd410cc84f043224d4499849312810e5643c886710e60e5442b487399e621c2433c2f311192196427840290af213c17a887c909f066c6b7484398662232412cd1f1129203617b82f5135119ee406848f151506960d2867a819f187c0678383031520365598487151907ce5cf81f31121202e2f385bf08ea0af400147ff8ece27223e3c48d22a11ed63da8a6511a91ed617482eb11111ebe1a88a188f571f0c4dc427784ee3d620ddc1bb0dfa02ec0fd47a1810e020c05d8ba28e9b021c190427989321c920a8d00502a108ce13c82328a3306d428c46e995f22bcc374874d16011e365c38b8917161d9c57a477b90ce23d47ff88ae847f08fc17488728ecf33bc74a8ffe8ebf256c4ac885512ad1d361de874c8e7b1cf462847539c8231ca3a8c41117211d164b8898912f611f44bb473d88fa312a39cc27913091cc61de8c428e031334615414190b21d443fe8781103e050442146e997a22bea17dcb850902122c5c9414385f629440a146c38d8637ac63a42fb9762303417d8b428c3f1ba44f6460f8baa183c30f872e8dd31eac1808af716b11b9e4e0899513a91b0e63f8b1f18f91aa635486c318e51b765148b0d05fa0bfc57a46c386960d3c62946a9869a0d3c62242138f02084c3fe46a7989e122c621469da2b2329a33acf0f211a200a115c22b1e6106f60de875f16fe134c64d46459d4a17ba19dc33b08e9167e7de86451ec905460a8859e88cb00ac1bd437986f21194193453f8a7e358474282071e3d14fe79b853f1e29196e02a837a85971c8416546458a9a3f120a8c1510ea516667e38f670a9a3efa29bc5370b3118864b783bd130518462b986bc8b33323c66384db0cb514de81886750cb5149e26d86108983394c6b2449f986a31b461244498e6218845154395891e0a8627c86dd1f9d002e00582a114820b9c57742a185da08d61728a3e827f020c406413d895a0d9c075c3bf0b720e62005c00b15b903a62cc84568017085c00583950b9e04fc2f787151fa608d2005c13f001603a41508645072a065c2e785ef0e2e0bb436691310bd603ac22486e90df62afc56684111c02309c816915101ca04f2224c6fb159d03ae2f58aab0dd22aa47008c2701d50e56005813f072a17ac6668824884f021c0418244872b085c150c00b027e20942e78b5f0bde) (ReplayFast.packedGroup 6 0xbf62af8fd884ef01740318e9c84272d8c043876b102221743fe878104260bf413b421384262162384c70922aa090a091c36b06b6048c3b240d986ce03641e546b98b8616e42d98511029907ee26a86b8829b179c47f814d005d048e08a8335024607ea350c5b9093a235a348c259071a2dc219ac5e7066912a626184a90d22235c1b0839683f3130c31141bf8ab21f540fc81bf18d105560aa85131e090dc62f28edb0e1e332c02b86a082ab1acc5b8815486bf0d7c1b888fe90ab284407388868bd3073451244df8e0a137c2f441c996a2073442a40f3839203cc49041c98392073c49e485596a2073c48f4335854a0cd219fc33f079120f66428a6d05ea234a414c82913660ba4536482985e6277a3d3c7a71435206e20785d719b10fb626b8668850b0a142b883ec901f2b4455d8aac9013312453b47f98a3624623e3cde716a11946043808304851666089838f0292384c357865081f3139c2cc4097812e03e2013c013004e0dec316478d8182161a3bec08717cd1dee6408d048ebf0844005474d976a0ba4518472b8392245a37cc6c910791bc62ad90208dd307345a846df90be225a364c02d1bad194e0e185f30e2e1b942c6cce316a108460ca821089d3076407844e39f3e14d47a24211842235ba270c2f509c10eee271821884230eec10884e2898f0bd445d43bb843208464678843227a1c7427485630b1a2344263913d0e2e1b944678ce30386210c27486f70de2084436f83bb07fa252c68986c90ca6214c00146c985ea3602263c8cf227a210c38e84e90ac61634263856307a9131e26388a28d73135c47c45cf869e1f1a274c4e905ea13a435381c305d623c42e78a3e89d31ae435381c309d11ae644585cf0d4e070c478443586a210d2353c0f11add1a1e48282f51595072e0c781ca88ef27bc23b45938056164a037c41f00dd198e80780068bdb15845fc43d98b8a0f620f0c28d03c1163e2e08cb28af7327453844e989d217bc38b85778dca14fe67188ce89d3173c09e4419919635c213cc10d1a2d07961758860821b0bd443340f1821a0164078853f09d207945d98c3d039a0b9c20c8bb1139640bc5cd41e58a7e03c408681e504f114fe0cc84e883cb07941738bb10a3a2e3a274c0f1021a138e17a82e711a909e6078810d00b22eca078c195227a1c7c2fc87170dca043402c819b01e2232c17a82e71b0a218c0e685230a3e0d0c07284f9090a09e446244c78b9221b46ec890c81d31b9407440f1919603c417384bb85ea2302078d13d0e2e1b9417a82e71186218c404835101e1115e0e687cc877f173c596410d832a043410cc8a705d629ba086c10d0432065489e871d0c4e2d4422b83bf16a1115e89e84570e39120653382eb113d115e2ae83d5851a39242bd43bf9cde23421a3c2d3059508660ca821885f739bc5a842d185a6386210cc0591ae107ce6738b5083730bcc1748a6e821b065442140f3839a26c2074c35101d103c62cd845681d70d4429140b381d617ba02cc0590a1e07ca04ac2e7152e12045b64059837203c41688561021a02cc04a8059016606e4168856101e20254086836b0f4207cc28980f30df907ce42582d0837303c408682d10d0e2bc433189ff0ac202cc04a80f38b5a16ec2dc8b0901e5053608a81b8821b02cc078810d068e085a086c0b30bd60bec0788021042e307c2f987170e3a44c43138d0313fa25842c586c30ada15a48a88ca880b31e840f985770a2616b42dd85b90ac2016437e80f381da04340a6821880b3025c079805883e707cc58442fb832e03c2168c0b3042d0b26623901518990a4620e849916e5086616884e322aa0902078c0b31add03662dc80f10f9d02ce0ca80b30646025416988430ac20bec12040b3843232f404a80b30a1e212c38782d305220c9a059c19b012a036425d80b305a62fc482284e881b30364287884b1085036604a821905a60b2425d82751086158406c83d50bda1c74313858f11a103661698bf10226411457280d903f60a941df80bb0ec912ee7258094859315644ff8663196e0b22148c6c9052103e6265801501f230a220cd14f16a10f963a68b5085f7459c42581b309c60b2210cc19b0809072e20e84990bce044c7f840eb8e3a189c20c818080cb01941e740d599921ed41708880816723bc17582fa812b03ac2f5809501661ae40cb872b160603541738b07038b203c73740d58432292c65c8b9c816702540e280b301aa2c0c3dd881b05ce1ba457f40b3801602cc06ac9ab012b03ac2f5809507ca035435c81ca88370b9c5bd41cb8ac2106c49f40d580160f940e580950b9e12ec49d85ef0e3a189c2b08d9510aa035220dc5cf0bde1c7431385891b2a106a25dc0b312ea26444cc896d13021b844c340b38e1e02ca20dc0d50ebe17d461d441988320b9c1798cc510aa276a20ccb5110aa26b20e5c0eb0b86131c0e583e48823127448343e5812a245a0e5c5610df2182204ac0eb0a7e02540e281cb068e32e417989ef090a123c81789f8839703ac04a877b0a7e072c1a3c6f90ef9072e17987f9030107160cb80ea812b0d1c29f877b0f1a0d1c2b08d9501d60d1c2b085c30a7e173c04a85ef0df24174432848b0e2e0a642088868812b21941a38561097603ac3bd853f0532173c2e1886b0aee16e42d985ad0a1e41741f286a71fa21134439882918f6)) (q (ReplayFast.packedGroup 6 0x3fcc08780af000e1652087c5c30ab20ffc28186c0821302ec2c340f38b862bf2045c1b1011503463b08927122a073c4a340c5924a263451781c715b501be0378bc68117087c12f8d9680eb15a426f406599be2bac0328aab00ea03142b287c701a20d0c27b808b157212341408840818b2bac89e87151fa629ac562871919d2207479f84d114a62b3c55c80c5201e2c72068caeb00ea158442887c6818b01d42b08aeb0b860c4c17c800320ba2342045c065207218a4365407580ea2b3c0cd8d0280eb0194555848b15ae14742f98a9b0e2e1bdc03a808b06862d4428581810aaa2342045c0651556122c5b48ad680eb0194555848b0ca62b5a032c8d115d644f438f85f900ea0194567848514d101d68178ab880cb130c03a806515ae022c82a8fcb10220d0c03c408b80ca2b5c592834315d6172403cca8116a101d60cc8d9080cb019402c87a911a206647bf81d303aa12a2032c8d115d644f438b86f70dca17245a8806515ae338c14180f280cb1c040c0404f81921c0c01b8658809321446ca8b4b00ae19b2019c3a91695003601980751e820ab4024839d1d46022c0068ec902123d82019c049033e01d40328079066a179c2e1804f0dfa2b4c82681d711fe06d4166846108d619841dc400d8116012475180750bc6019403c8f41055a146c1ce81b122d6048c7648f8900661efc8b287c50c5e18c47b68f91212614bc12681ef03d600341ac83d10406404439b84ec8117044c03a80491e6601e419a85e713ce0b341638ad3100e0a4a03cc0751e820ab4024844d073a02140438079010602247648ea31ec23e4478580c504a60424799811301163bd47cc816901a20fca084c63f0f7d022e03a85e30d6901d60328049089a0e740d780750a620e3c33c82ad04ee022c0428087010602247648ea31ec23e447c78f0b018a0cbc1f786ad21b6401c0848ef5058a3e040b582b08117170c03a850f00ca06bc33c8049033e3a4c700876509363b6c204407580ca1d6459e80bb035e048c8298b6f00ea0f2c2b08327042d01d6032875920a616ec3894065809201d436889ff0e1e15641b5808b021e04fc56c8065022a06ea09fc10f011601d44ff870f0da2012409f8839057e212209fc28b011602d43f5805900ea1c3c42d89ff0b6616e402485c3058204fc05d88590b0e15bc102413f80ea1c3c4ff810f0da20dac09f410f80ea27fc38787eb0da2100402c80b5021e0614424410f8ab2043c0438083017202ec18c824502ee084a087c9ff0da20dac08786fc851701d402487eb0da21c3c1ad8059016a022c4ff851318aa0dfc0fe8ad910720f2414583aa821f16b42dc810f0f090a2e14582d8875707f4669885b0b0e0e9c3ce83bd19690dfe03a86d10e1e27fc1b587eb00b202d442e813f8dfa0454424408b80ea27fc368836b0e1e1fac02c80b50ed61bf4087884880eb1fac02c80b5105202d43f58059009206cc3e0884b0ac20d0c283850f10b62c2403a808b027e0744384413f9326265c4b786210ace0dfc2a740758ac206cc07f4049816a01243f58059027e01d4043808305be158412242df8106021c617845f0f0101d609980750946012416f83c10eaa16b4087880e85bf02d402487eb00b20b7c2f1885b1e8204fc1d5857f09d90b7e024807507660f0457685130d7207f209fc0490da227fc1d5836b076a363c16f810f0df9012609f87f9009217ec37e83b31ad517ee09f82df875e128c8248d6b0b72363c41582de827f0ecc64685e3027e15fc3b6413f809232340128087195e158409f873b0bf616ec60587628edb1fe464685e3009202d43b68409075e323440b8fe71639205e0cd800b05b230c442d40b38b9602ca276c4ed1f311fe61d987f8901f0ebc18147f989460ebc014810f193102a613288208083010433f86ad0d62401c31c80a91445115627f840483e30c7480481f088a3225c40741a5846206920dec1bd0ebe114200dc3a308aa006c3a746f98fa61be23bbcd591aae182226fc50b09bd1c261028ff510710d9623f8d62829716cc413856107960d941f38ff707ba052c00147018d6606240ca809d0ac2170c38487011fc6000c77946c18eee182206cc0d900411ade36086b68887174c2b48f0280d701ac22147cb89ae247450d469b80fe1a6a3b6c6fd1ee51da60ec8dbb0e7b1db439e87691dce26ca39ec98b0ed228b22eac5d5056a417c81a46ff8a1e1774783881704de400c6ce46f1838603c2316c3010c19067667e819c8a2b07540e9802e88771cf4622434187920ccc1a08d6a840735ac28883c883eb018c04083ef21b907b612682031aa5024e0d08093040607b2090c7f912ce29f40e389ea812f3244428401f8ebe179400f406780ae014407f401f8ebe019c07a862d0a36145423d85f30e2e1b944f48097003e0d0c21d401f89960e4c00f85bd03ea048228ac9e9099614542be89cc8c5b146c0ec80f1042d10ee2918d1103862d44078809985da07344b440678de2019c04c855b067902661fe86ff1fee051a033c41f083a16f42da855b0996171428d83fd0f96400404c885f11ae18b421d87d300ce1dba42fcbb70ebd20661768b2288a3114462c8c948e0b0d44382455f8abe373a17ec5c305f9204607a88188d3b142429c445198b21a72060c0c1052901ae228806a8ffb25144a44465802a11923eac8d70731) (ReplayFast.packedGroup 6 0x1ec4144859481270bcc42b405f84e608b41178f1c80773dec1038f5080633fdc2ab80471f123b540188f9700763e3c0a481f1023a3bd201dc0311f2e3fdc02380150aae20c409a805f1f123b547ca842d1d92047477a831d0caa41e401d81531e15017e0188ff7014a00640098831200a400c00881491e4a3b242988f4101263db423d89cd023a099463540319fee011c76a85571f1202947928019002a004c00b883100be00c40978f8f200611b42319005177a0a4477a8f950a622bb400880cd139a065c7a086670492309c37381a10c9a07346c6412f814a20c42ab8ff7002a011c02f80311daa3e24792812f029304d47ca412f88f610b41cf821b039e2a240e381cd13ee1f043dc405f9daa3b240ab8159029100c603d8ff7008e3b542ab8f89014a3c9401880190026005c0978f8f200611b4231900505223bd47ca8aed0022017c066842d0cce23cc7a088ed0c9a06841a284e48293053c785412f9fee005c00985571f12011c76a813508aa3e541ae878681b3084420c408f8abe0162040c55901b101fe5a88a9d114a2b1c536808f136501ee097807b227a052203ec1fb0be501ee03d807d0e2e01fc0c6407d8e2e1b3403e8081033a0b9c09785eb0402001c38b82e704061b3403e80810f6612fc3cf419d8fea200400381b1097e1f9a03dc71700f601fe37b86eb036901ee03d807f16a101ee38b818d05ce186c3ae819d0ee6071c03d419d85ce18740ce82f50e81067638083d70fb101fe0ce814880f701ec03f8232833b04bc040807f0aa644f2097c12f033906d641987f0833b1f443c882e50f1106363f682e70f4505260a48800825f063459a812e831b0814097818d0f3e0b9c3f3418d9ebe12bc25982d7105e063417381b4831b0634367863b0f361e540ce8796836b0634367863b0fba1f8c3eb819d89a60d9468086ee831b01f404086d71792208a0a4c2e70f6504be3d682e70ff5046e53982e514b5045617382ed16a904460dc82f3227a1c5c17486e503e624a207bc30b061902168b9824680a301440798085083a096424c870b01ee04441c881150c02198c56186af072e423c1f38270822b09641c885e7083a17140da87d30f060974148411184b2171461190050c0234e207bc259093240bc089805101e602142f3841d0b8a1a040a4838d0a3216cc3318ac3060a1f24847405184b203dc1d3805081ef044424c902f022602142f3841d0b8a1c941cb80f70c0e18042138321043e2d245b840518222096424c80f3010a1074335874b0eae0cc43118b71005e401430383d900a2350c46d824682231264089841d0d02158c1a9867d06de109c04285e7083a10fc23a81110662401408a8663158609041348186822b10742e2895308922a3c08a40f3810a04bc4a980f30226126441640f381e6021409789530a2610742f3872706ce12543c5811b1fe202e434840f3810a04bc4a98513083a03ca097c4990c0223a42d9849d02961584042841d0b8a19241cb8d2f000604bc40582bd0576044433186af0ca2423c3e4818d082208740e98f7c825f3fdc0cf4085854602140fc82a3010a04bc0e580850b6e0cf47fc86c50e1504be3038622810b16dc670812f033a1edc1918325010904be2db85c519d6130c30486430aba066c15285b70bce10742e286f90f410456015802300522dc408a8c972026119416282c7026204ba163c425054a00a46d480f2858b00540118029058a052c3694115822a05361698d6e825f00ac00a83770b2504560e1812f022903ce079864a822b0a9408a802b002a00a40118b710bce0c0c325838f06ed04be1528029004600ac212801509461d2409785c3033e03cc0a642c58b860d7c292831485832d4417387f2810b0224043808505c621bc7c842bf8e0235ba0dbc1b70f4a0902158c2e712a102de399859b086902861ba837b00a21a3a04fc09f016e02820c9c2e7172903f614c85d9206615cc74882b70a72103407e8a1e808b064c0228ff685270bd417388cc851707a42794277949a039c45a41fb83f6066c12fc1fb032e35ba125c197170507ee36f81fb032a36142428b8283f707ec07a8d6e83f709dc10b847b049618540fd80590ac20d9c2bc81d303aa097a13bc8190cf5097e4d387d48497092c652825385ce0bb45ac424b88f612142e6820305da36e4604821b06862a020fdcc61090a349a002c1fb000a1de417b8a17143907ee42682f70ef223f42698902800b07ec17b800480930c0463740338ab23b6c0198048809f08240274097812e3652122c517176d05561b6815484030194574417d82fa44d4100802b158508ae0428674843f108c19d41ef85a63e520e7c94d125901262ac81ef1db6073c1b0804883db00dc19b81ec84270b9c10141e184260ff40ca828d135e17b472f81e104d6040c267864284271c840df81550809081610182e70361080e71181951b0907be38786b30dfd07ae115914c83af0d6c42841bb83ae11dc1258b5d068e06ec5d68bab038a2ec20d8c1b114c506ee0dd8bae836306c40ca88c883af298c10881b0837706140dd41cf8dfe36520ddca6303630bb45ae418585ae14cc1c541779a16391c1d08e3882d31c6c02c413f8de2338a00dcfa11dfa3a9c7658f9f00363e92012c025002620fa091c0211add043e3c98742815f20141e740078ab20ffc6fe85590b86)))) (q (q (q (ReplayFast.packedGroup 6 0x45c03581fb075a3972035c145022a0a1c03541458b822e3209cc25f1cb904862e185c10379046e19283230e51045e70c83250242045c08d800f04c60a52090c1170b820b64705800b0289046e06085c105b2170c0ec8da70242034418b80c505fe382a060c53b0181045e2d4811704c609846a14117852a003c14741158b8617043b441098b8215fc05dc1d11ccd02260438089017637bc72a85811cce15341604103818e08c413f40ef891a0522057cb5f015e084c0dd40af96be374c28e80a1822a046a048c6a31662316a018c1390061020e26283fb004d017e404843a806709cc02f82291d89008e76680a08037008c00d82d7071616b44ff8cb111f600ca035c18f018500ee035800309c63e9a019c5590b2a0b5481580330212008c16b8379071616ac3f7403380660aba011c2170037001c2e1801b01c216cc2d687991bb6101200dc0e1000e099c0a382d5205615843808025020606cc273834101de1fbc0a582af196e02bc04881890036008c37a856506220d0c82485910486058401d861f1ede0ac4498403b862200ec7b78fa508fa330a01dc7fd0dba11f43d3803b13f61a9475884b91cf5006e048826706b60abc012831102062bc408b80830d1a01b411590490036187c23e86dc829712cc057c701015d051e7a1884680cf14440d985610a2a00bc03383c48207001c10240e1804a35ba03fc07d0c89009616582d700fe26bc1358025051a1c842b085c3004217b411c81030c1203841f180c31db61e32070c025015f001c2024095898e295203fc0250ac20a3412180070b8610140a583e8804b001c0f0400383262ada000c07f015e000404a80af05ce01fc0578003004a000403e871f0e020bcc0ac8597134627444eb8b47012f06640d84025800602bc173802505da06545aa4025815e01f438b82e70006000403f91310bd60bb404b80210049025e173809700fa1c5c173913101c206545a940e186961d44217409780fa1c743138093971e39bc5c4402597162e6414f88408007000403f80af00fa1c5c898802505ce12ec6c1898f0696000a012c00100fe02bc03e871722621c7c17388430296360c4c78b8305fa10c40d88b471749000e6c1898f202e2e0a000c003108602bc1738003004a000426181b105ea2e0c3bf88c6804b01f438b86cd06da1f943f987e90fb614b426d88028003143c0b481d30006070c05785e500fa1c5c34586a1012e16dc000807d05ce07ec38e8673004a08340f1807d05ce1c5417a88c5118e117446a402585ea218a001c4cb0bd601fc04980210a1e05a40e980af00fa1c5c34581c305ce179438e86270ce6009435080970002000c13a80e1041e24fa001c5610a1e051c84782431912000c835854a828f20c40a340978a1e170c2f28373012e16fa070c07d0e3a189c36c4025804a1b643fb409380fe02bc1b8807d05ce1c547e982f3012627444ed89dd0886275a04bc5bd052e1dd41c9407f812e01fc1698216812f02bc03e87170a1e0b9c89881a704ce0d0c0fd80970fca40543ef409783f617942b08097028e143c133834303ae03840d38153015e01f438b82e700fe170c8988a2b081a0b4c2178b5682a70bb4057c0af02a6069c0b6818d133e0bc465c8870831b06340a9416d815e054c177816d031b0b4c03f416d85ee32e4447415382da01940a9818d157a2a545438941090e1cfa0c6cb5102da0194167807c82db054c28780af02d217940038edb1c4619ec6658c8d1f06139c0a38fc31f2e0ae421c4153833619ec0a9820282b30afc10b40af815e38042f581590406120c0a9c07d0e3e17e47c184f4815f01f438e8627015e15642b08b510f1e0192057c07d02b2225c10187172262054c0b680651db60d0c28780af0afa2d440c68f530aca0d0432b83c70cda0ea4112859e831b01f438b913115424544558416d8e3a189c17d415982b2210c0cc821682b301f438b91310ac2054c00380650e2a3f4c12581591a2a2a8a0acc44316a1054e55e8735155e37fc80a40dd96a239bc4fe407d80fa0374028913d205e1ed20a7c48b1ba505262478be881c30754413805881bb0374169819b0be617bc2e5913d0bd62df42cc8b5a81bb44f44fe407b80f619ba055c07b0155035e03d84ee817f01ec0b640a780f6185a030c07b00c1023e03d906080ff380428785c30bca386c04780e1048a02fc06e89ff1a022bb46ca87231236212c1ad844705be1d9447f80d704763b54053833f00fe0a6c42a40dd8a1e038405f8f8f1c020e742988c8d1d4605246978f91065e1ac431c80dd01061d3c76440dd81c23e3c1ce85311c0205246978f91065e1ab4803836b06b6143c1228e1b0b861d9406e8a2a8293143c6b5814881c3023c0708e0120223e4429e8e01073a143c28d83ad075e0e9c2228ea315da099c6b58f8914423b243e283d31e66207c2bd40e1811e380428785e50a86195c80883ad074e111457682671ad625e451084471a1a1a5451c408f811e0a040a9408f829e1594287808f1c0202fc0ac8f950762099c6b58f8912f228842238d0d1d9217cc826871d0792189c7c8858b07a6280a06ec2ad019603740708ef508963c2a0acc00d03f5053e006814e82a7195c0a7c3ad03f63e520a4c5e5017e07dc2a0412f9f1222ac7c7411d8eb206da066c46918310296608869f17e502460d985590122) (ReplayFast.packedGroup 6 0x162400786050b861714301837507ce0cc41c383d1004e196c7668023007200dc0468d2b1842092449140379b6a00dc69f4039841236ea008ce191a16004473083b1075a0e7409281310c0a180c7238e391af21ddc1fa84590081004600485a70b4200e42378e5d08020ee4008806b1b7500e60048a59007227d417c85a10b4e11cc00786030b2a15941fe84010b8617042e28e5d1cc235e403b805f08a60d4462e831318e100e671589f50012342c52c8e6102e616842d3847307fa10041ce805d001e170c2e085c5007239746bc8e0508a601dc02f80c9049e0d440388c5f17d218bc26c80a6806f17042e28483089a00d2017c277165100ae0078e048013014c0078009007a0e7401583ad0762010c71c8d0b1c0a36ec723803f0c5e4224017844d071219fc29883f70b0a399a017c03d073a00ac68580530762010c0078e051b7600fc31790890012079c1d68e47076238e4195839d1cc20fd41c284591af2049470c402b9cba342c01e8053005600bc01b403f8412016a01bc39d001e38146dd83b91c8e0824064803700e618bc844832f1fc63952017c02b1a1600f41ce800900a6003c1d38e051b76010c10480c900e618bc31890ab212643f45058dd5007e37bc027830f005e399c2a68e54807f09b40438187030605fc7308d7902023662017c00f1c0a32fc1ef83d104f634c2015cd0b007a0e740048053001e1814301853100aa0e9c4fa8e051b76010c10480c900e618c4297802f067201b472a8019065200ac3bb842d06ae0f441e98d31014605e482b8240805700ac72a85c501f6055c01f810b1a6100be01e839d00a601541d380431a1636ec0078e050412032403986370c4a18c487e89f50a62017400486050b4a16a4301844d01120e3401a877700c6013403080571caa3754196824d03da068406b82ad019610a4017831b0382088413f40639b76003c70285c30b82180c1238d31042e1cf427483d104f501860078e050192082402b8dd5049a07b41568429063609fc08182270fc234c202bc26d12450156685803d073a014c00786050c0638146dd83b91c8e0824064803700ae113401a80bd0eee395402a808480af00f41dc80531b7614c4004806b07f6034c1f0858503b500f6029803d1a1636ec72e8057015500265828008807b1414205400980a636ec68580831c8e00dc0308083001239741ce8531001e16942d08e051c56151c74f82090192093c1378073007a18bc73090890d060cbc72a403d82e602a2004c08300a6252c0478e5d1296003c2e185c5015633b467a8cfb049e018c1cf8cf906ea0f741f383d119fe335c1f7803d018e08c400481731ff6341a055c94b001e170c2e283a5074638c46fd837507ce08241e881a51a49023e6728db1074636d2041c06100a6020a046c94b0b8a03bc4f140839a1636ec72e805713ea0e3c0358dbb006e003c70280c904120e7403986350ad618c487e86050c0613c41fd8083011e1ddc21684910d4e055c0ad808d1a6205746cc408f89fe046473084531af1020e3028603006a1ddc3b88dbb001e38142e185c50c06091c698823104f61ebc50440578c0a180c4a580b10ae2015c2268055006a1dda030c08f0a0a01840298e611c5605cc6858dbb006e003c7028209049e032472e80a91c8e3fb4058857f010502a61d183f50155023e20580610afe014c1ce8083801e342c7028dbb1c56398473380c9041200dc127817307f202aa030c053001e170c2e085c50c06018405c877d09d6020c0cb86a7028101862688053001e01840218e391a1638146dd8e2b019208241278ffb0d8a13fc204839d07a201cc31786310c66422430990fd0a5e09ec69885c71caa0cb41ab808f08f60eb472381f504aa0cbc1e1816f02d6175c25e408f801e18143018e5d085a1ddc0b18ff902520c9a021c0a919f2010c672406180a6003c6858e051b76032410480371ff613fc1ce840900e60f441f386311a6243f413d405380223864302860300a604a43bb405380a6018470c83ad1cba00d4226811f1af2114c73084ff20fd01860298e19026e0ee2029c94b02ee38644a5800f0b86180c6858e0500ba02c40648e5d03b21b241139005200614c4226846308ce39846bc817100a614f46ea820700c20fc472a84071afe090a030c24d00c2023c156831b12a9014e0b8800f1c0a032402e86050b4a16843018e670a8609441fc8053017e1ddc8038a22810b170c2e2833307ba0df202bc5c30b8a0e9c32f401180ae003c2e185c50c06076436486bf06fa0f9c042400f801e004408480bb020a342c12d82d1018229c2084c0bb001e045c2d285a102123c1c68580191fed042635a80118176003c4a581170022342c2ab8ff71c7200641848e47073e2b9a008c0bb001e16942d085431d3e342c7fb8019002102ee084800f022e17042e2894b070e02c405d4109801e252c08b85c10b8a391c1d180bb9cba141425a40b1874a38e2054c039006e36ba007c105001d014e02980b080ef25cc3a9406b8b8617042e284510e8a01dc0e689731925003e054812100d6045400782870212160c74f40a9824203042d285a10b820454007829504ca02a405d4121822e04841688e19026e04e2090c121028b066c0054121824205142144121822e171459b85c30ebe25cc090901a828b170c70c831f05a638ac3af85f080d7)) (q (ReplayFast.packedGroup 6 0x2b743af807d0e2e1b9401480231a1e344476b894a809b00cc2da833d004500fe0198023083a07ec3af807d0e3e17e438b86e5001e00a467185230b1a0d0c1a6851f05da252c07284a700962d9c60484d309e900ce3af8011009a1a9c01180f5007e008c008804d0d4e00cc03e87170dca1f3c1a18d1101322d42026c03300fa1c5c37280230386148c1a18ee31add00fe03e87170dca148c1a1802319c600cc2c6851f16ee2392019c07d0e2e1b94011801101e2070c291834300661f3c2c680e50a3d00ce03e87170dca0044078802b838614fa014c04d042201f438b86e5002203c40e1802880471d7c28d807d0e2e1b94898803f006600ac05b84dd01d60aa40118a5e805700ac026c0110141012e00880f0806700fc019807d0e2a3f4c38b86f70022012c02685c900a2014c1728be30aea0b6c2a8405385ca2f82028c07d0e2e0d440748078809b012c60b804b002201f438b86e50a36344417280a4809720cc03e87170dca004409f403f806601f438e8627195600fc17d8aae807f01f438e8627006632ac1738092806700ac03e8717226200cc4a5800f0b9e374a019c401002200ac28d80ae80570044078802b032a360a015c1c3002201f438b87cd06a21b94014cce308361632008c02b05ce00ac3af807d0e2e00a4072851f039a007c008805112a200cc01480e50ebe00ac03e87170a16147c00787150b9a105c025403380561d7c03e871700520394019851e80531d7c03e871700561b9401481cd007e00ac01481cd002210f44ac850b005607343af801f00a22544206802b0ebe01f438a85cd00970a9c2944029803e1d7c03e8717005600442bb84c90ac6027402582b318523dd4014834301fe070c3e6404b813a1324372856301ca147c0e180ff005a3dd41a18d11006500fe1a18d1112b100463af807d0e2e44c4008894b001e173c01586f70dca007c5c48b8f0b920a0c461401187fa1d7c008802b00fa1c5c372803f009637b4467404b802200ac3af807d0e2e1b9400f85630a360e546718d3309c100fe008802b0ebe01f438b86e5127e073467181a28023007c2b184cd013a00440b2817d007d0046020802b0ebe01f438b91310a3603940cb819500220bb45b384311ba500ce0e6895880571d7c03e871d003e158c5a8802b07aa1d7c5a8801f0ac60194699807d16a2007c38b86e51a220d0c2c681c30dee142c2aa821880571d7c03e87170dca16340e186f716a2007c2858d11068615546b7401f8096085c108807d0e2e1b9428d8ce3018a04440078217042201f438b86e519c600ac38a8fd30d9a146c40a82eb0a9200cc10282e7103a377c4898e7905ba007c3de85e8806700ac10b821100fa1c5c3728ce303860ffc078402b842e084403e87151fa61c5c37b86e5055a0c6c01580330096142c67189250b9215a47b485510aea412c0b981ab0a5212dc007404b842e084416981c90a36076479240338056277417380648057085c108807d0e2e0bcc372872b0b19008e030884f0023020c025802b00e6008c008818f0096018c01581ef022601aa011c30b174d0046251813508f601cc0c780830096018c015811300c201a417c801109a235b42208df704050046191819f129611ec01980531d0611e402680770022008c0384077801e0c8c4a58077004604ba03bc07d0e3e17e41028077209e08da019c323058603dc36a88530fa600cc42283da80d304ac0c78063005601845728bf101be3b54061806905c6043a041c02b00c20532025c04b00e701846b7404b80e600ac089806105a6020c00b82a31816046c5cf815f013e012a041c02b05a601cc03e871f0bf2044c0308083010a04ec6c2847b09f1021616986a70ac6026c584824706462fc2041c02b05a601cc030864b03ba1a9c2b18b0917e20c2c19185b1107501ce031802b00c201cc007827d00ef01f438b9131022201dc26a8889136a284c0738c1c80ef0444406887c80e7018c015807d0e3e17e4030827d022201dc4068073104901de43d887d00e7122c27a407181de35b410182f50d0e044443e40638056044c2f384990e1610740bd8ff080c306548178063029e0182035c47b01de252c1c7847080c7065c1024061832a35b400784d513f9017e1a5894a80b711fc4a540578ab600fa02acf5f10ed002600483ea80a70024754404f801213f2026c00902cd010e0048798808301041b18eff008500ee188803b0c3e050c0c584d30e8d010e02084ab1ebe1a642da86ab0ac621da020c681001e3ff41fd80411ffa20f2020c2050efe2e0a01ec02b02aa00f201fc0090c1100f60108145080500e60ca800a806f44f41df85ee804300ac01b85eb0042210a01bc02b0bd60094091402b8ebe00ac5af40358926003a015c19501b1003e015800f0bb500ae17282ed14c1003e0ca800e804f0d3c4a540119f0e3a841d08f8c801f003c1738e08801f231c17a8a608013002470c812d14b2003c58880090c0a180c1d78e471af205d43bb400f8012412470c8009025a252c58886050b8617042e286031c721ddc1cf800f006a391c354844d10620a12007c487006900267f380090b8616842e285a71a1600444a58b05001e11bc0ef837507fe163a007cb050022252c68580090b86171400783ff06ea009a007cb050022252c685800f004f02c472e400f80562c140088d0b0012) (ReplayFast.packedGroup 6 0xcc00640dd80662b72067c033019d028601980a0800340ec000401b80360002066c0330199036e019877a81b32a1400040d7964e000206ac8350001034e01987a0819700cc64040c780662d7a062c0331a05030e0198216818300cc7fc40bf8066255205ec033032102ee019818a817300cc08340b7806627f205ac0330db902ce0d48000816300cc58c40af9bb60002055d041000102a67a18000814f128400040a5806622f2051c5330001027e30c8000813b0abc000409b8c8e000204cc4b10001025e8138000812b178400040938bbe0002048c5dd0001023e2558000811b00cc471408b80662d9a044c03317b9021e0198c04810b00cc53f4083806624aa040c03314f901fe0198a8680fb00cc60440798066290203bc033162901ce0198b1a80e300cc4b2406f80662c4a035c033182101a60198aee80cb00cc52b406180662d9202cc03316c1015641b800080a712cc0004051806630e2026c03304a5012e2578000809340ac000404780660c42020c0b5000100fe019865d20cd00f616a800080772ef40004039894a0002015cf2b1d0e00ac7944037806635ba01acdd30067061400040218052116a00cc0270981000e2e885d30005005e68080008027187c36e80cf00b619a2005c001204e16bc01080170032006c00985fd0bc2177430386db000a003c26184cb140a0e1c00585910002139c7af811f007500460088000804300042658054803313242618408802f0e6409480158bfa0002009c001000a006400982af06d20e64023800680271a142618017002600540108404800b40bc24b800480570e8c4a540298706252a012c4891295008e2ec902880431324037401f88fa1f2a008c011076e14cc8134011806204cc2fe400d96c22b845aa40079a3600fa000c0070001002e2ae896a800f0654002400180022e32002c83d0003001c00680110016001400080f300fa1c547e98205001e275c40e85650502410c4a5400b8022003400f800b0bd6008404080250edd008600780050022003400382050efe014417382f3004203cc05989d88043000c5cc82e11735007e1dd800f000a01f438f85f9001a001c008884301e607ec8278204800b002c008801f000a0084012804d00fe1c74313819505ea014c487890b00c22442010c011001a00f465c8011001a00f4002800b0ec606fc06a40058022003401e804100b2001c0d3802903f600e400284e7095a3f0a006c007006e0b9c0d88011000e003401180210066012489e871d0c4e39bc0088007001600340118021009244f438b86cd226200cc2b08025006a2ea4700885103f60d0c0078537190e00aa01ac011000e002c006802300420124012849f00690126019856100922ea4700885103f60d0c2f987170c3a44c41648e69001d01262f5894b16fa0a8201bc00704061bec0038011004217ac0058025040200340118033155e0b3c01b403380662d3c2f7871f0bf22d4417384f9036100ce0fd8ba90d7500861f2802113ad00a633c81af0bc500860e289d70052060400880070362008c287800d0ab2008458b870f011637f489e87151fa6003c26a881d0aca0a0407c40298022008c287800d000e0ba40c08021162e00cc4df89bb005226e2019cedb227a1c5481985c9060233a414e8565056a0a040f185448047003400f804b00660194011807f0e2a1d345dc8fd3146614042b489d90092270a032c03300960044380806385261202019c04b001a002c008801f0066009438088d100c2233a019cea5004601fc38e87150b4640cc0318065006601c44e3862d1479019651b8a3b138a17d44ed406380c60ba45dd8fe9177d018e03f871d0b463a940198cdb05d2018a025c00d000e002c008801f00b2070c3ac804b004a088c032807f0e2a3f4c034806b00e60ba41798a6f0ade2074007407385d22c045df81e903d501ae0358a3b138a1f0c4ed406b80fe1c742d1807100d61eac503407193c2095c4db406b8a1a01fc38a90330e2e1bdc00783bd19ba39cc16d860d139101a60348a0d146228040148a3480d30ba43a68bb9170e00a45bc4065836201941748a2680cb0ba4093404b80fe1c74313804d05ce06c4025848b01b601fa031c257178101362f5807f0e3a189c026406185c21d9c04a403380660b843ff405391a239bc467400d80160b4c006405180fa1c7431385eb009b08045a8858b1cde4032006c04d03f6004400380ef001a252a026c00700fa1c7c2fc84f90409012e65586c30b15002e00585eb000e004402582170e0227f4050820515ba0d240148dd28097002c00880e1042d002e681800b00fa1c7431380dd001601f438e862713fa39bc8a14007800e0eec003819913f900fe0a8894a8067159c39c4007833635bc00880070332340c0cc81c515b900ae3988090802300ac0088418805706540088b5e803f004401589090056043400f8033005600fc245894e807f007c01582e7006a2572019ccb9003e252c01e848f01b601f2015c033005617ac3ad8d17010224fc4a0913d0e3a189c737893a8067004449b402b9282007c2788d2d006900a6370800e80470ff4010401f9872007c10189290332079200fcc3905ce025c08640118ebe01f438b86e50022007c01586a6803f1d7c03e87170dca008c0198421003e132c02680290b1a147c072803f047a30a2014c1c30096))) (q (q (ReplayFast.packedGroup 5 0xf406380470f76212c2bf80dd00ce15a40768fa71e5e3ba4154803e8027370403f401198ae41bc041400b8096005a001c00b0022024404e8001015e000c23d804b0026006417f82ed0406250c55080270d6e003a00cc08b006a009c20790150bee44c400c8ba116a10066295850b0e2201f2009c0110002027423d80030016004c04580bd1286021a009c09d08f60bfc176820312862ad2008c00501b5002e0038009846a01e2003c2ed0065001601e8029000a32b402b801b000a15bc298800900a6001c00586c90135002e0058049015a014c200801116562ccc5a0847d0429002e029806c800f014c00b801b0a62002c003802f0dd22d12003c05307fa012400d86c901c6001a005c05307fa01240fe802d003a001e00880068013015c024801b000a14c418380470012002c0ec80d11e52033c793400b808e14c402b8307003617442ae86db09c6182c0448012801314c402b8049060e006c002804b0016025c2d785ab079a006400481d901a200aa02bc03d000a15b46918028805f3c5c29a8f28805314c4006802900920c1a014c0050ada015c017800d000a012400d80350ba2022c014805b1f7200d402d803d013201dc037802707d9015e01e8072805f012c0028531012e0254058400d814602ba002c0050ade2d42002c00503d20142002c2ed005e0a64156800d000a00d401d8003011500ee013850900b6206a002c02f001a142414c85d10a62001404580290a721bb4379870d0c560adc227830700963ee2006c02f0a120a642b685d100760c04066804107fa015c4f986e3001a00d405585af00c10036298800c80c3023c00583970686283a01dc5d1056a1a4c34b870d0b46103429c83810076015e0458417001d00ee05384d10ba900c6020808a805f15b417680c700360b9c03040178016005c0544003817e000a010c09f000500660968002802f04a40014015800604dc04e400381aa005402980d7080a005c00184cd0022015a00bc0d70815000e00a804b01ae000c05a801b0815000e06b8017016a00ec01782790032360c001804d081e018c40984188007005423d82030062000c6b88027086e1af47e986c7172e005423d8ef109ae0084042403195c62af456d81e90bb200a44be86110d39006600a847b047e04f45278019149900be05a8017018209e47a08015011a08fc017802700623e2433b8ad8811b07a424082ed0119030606b80c103fd02d6029801480af067c02b40ad815a07f201fc03f164201fa046c03501ce0232054c3cd01520e6a044c0b5004e02f202fc035004e017c044406d801600140368665083e0e5a019c2e700d1004e0198012801b) (ReplayFast.packedGroup 4 0x7344098b2f001a10ac28f86ec800700242848001002e0104001840f0099000e02080050bb20a6438680030e5a022c2008a1b00e10026000800900920132006c4570dda2cba004c001053200ea001c0050c82322a000c017000200240598931001600044978003003624dc013805b202a1af47e98c570ba6003c00885268013005c0058001125e000c101802518ae006c49b80270032003a001c001002e315c02a8939000a1004005800118ae0104498892f003e080a000c0170002000c00d801515a900060018001001a006c56d8009007a2932006c01d00022bac004803d14a5002600281e905fe3844307872f0b3a2a42001c013007a002c28d80030002003400a80091c221cb439786e50c7a2cbc55480271a222d4200cc4d51f75000603f8029010200ac042803d00fe01e40058091013a0004057847b00720062015c0810106001401e8079165e1bcc315862d00c900a600d8016803b162400bc029003a029405c80170e02102200bc0b7002e031400e803d038600ac17382ed00d2014405e8015051602ea015c2e705da00f4034805109f6005406540298146036200ec0c5016e00f4028803f003a005406d401d8e0e13ec03c4017818a030c00b80b7006e007403a80dc803b002c00b8035016e028438280dc802f030c01b80d3016e)) (q (ReplayFast.packedGroup 3 0x2c043853100ee07a4008803508fa00c2009c04f002d003e002800d000e0024001802900ee07a429880170022014c2ae800f08020104035811d010e139c26a8f4e8023002c01a80170aba003c035811d008a013c021808700be009400c400d8052000c20c400985da0002003c0030002005c00d8908800b000c01484328007002c01a8001000600f4003400380020024029800318ae142440981e9081e001429086e305da022c04980fc800b204c2078413082a07a40e685d9053214241aa842b1c2e0aac28f868900ba19c434986ed0416008c32782b700f62cbc34e80c9217a05bc0d683f70d35000e00080050006) (ReplayFast.packedGroup 1 0x41768015000600041738058800700f401480050012001c001853100ee07a400585ff004202f408e8dc8801700240078029000600140068013000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28170 : (runProg 6 (evenMask 217) (s28170,get4 s28170 0) p28170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h80 h84 h90 h93 h103 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s28170 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4419 u93 93) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z5263,Z969,Z969⟩,⟨(R u104 Z2073 104),(R Z5629 u109 109),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 Z3198 126),Z6520,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4932,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,(R (R Z5348 u90 90) u117 117),Z1205,Z1205⟩,⟨Z2245,(R Z5788 u127 127),Z2245,Z2245⟩,⟨Z3545,(R Z6796 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5032 u109 109) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1566,(R (R Z5427 u93 93) u117 117),Z1566,Z1566⟩,⟨(R u104 Z2491 104),Z6008,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3824,Z7287,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5169 u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5542 u93 93),Z1765,Z1765⟩,⟨(R (R Z2874 u103 103) u117 117),Z6244,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z4248,(R (R (R Z7739 u28 28) u52 52) u116 116),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4554,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5288 u109 109) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z5666,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3324,Z6576,Z3324,Z3324⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4948 u90 90) u117 117),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u57 Z1251 57),(R Z5373 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2276,(R (R Z5819 u109 109) u117 117),Z2276,Z2276⟩,⟨Z3620,(R Z6845 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5070 u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u80 Z1638 80),Z5445,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6064 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3864,(R (R Z7520 u52 52) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u1 Z814 1),(R Z5196 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6352,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4286 u90 90),(R (R Z7785 u52 52) u116 116),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4642 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u94 94),(R Z5314 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,Z5710,Z2180,Z2180⟩,⟨Z3378,Z6632,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z330 71),(R Z4968 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R (R Z5392 u90 90) u109 109),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5847 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3710,Z6976,Z3710,Z3710⟩⟩,⟨⟨Z609,(R (R (R Z5087 u84 84) u90 90) u127 127),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z5490 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),Z6118,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4067 u93 93),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z859,Z5216,Z859,Z859⟩,⟨Z1888,(R (R Z5585 u93 93) u127 127),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6404,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4342,(R (R Z7842 u52 52) u116 116),Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,(R Z5763 u109 109),Z2219,Z2219⟩,⟨Z3445,(R (R Z6702 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z431 65),Z4985,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1458,(R Z5410 u90 90),Z1458,Z1458⟩,⟨Z2423,Z5964,Z2423,Z2423⟩,⟨Z3763,(R (R Z7156 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z687,(R Z5116 u84 84),Z687,Z687⟩,⟨Z1746,(R Z5516 u93 93),Z1746,Z1746⟩,⟨(R u126 Z2816 126),Z6180,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4154 u84 84),(R (R (R Z7650 u28 28) u52 52) u116 116),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5234 u93 93) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R Z5604 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3048 121),Z6462,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4434,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z5268,Z982,Z982⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z5634 u117 117),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6532,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4936 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R Z5353 u90 90),Z1212,Z1212⟩,⟨Z2253,(R Z5794 u109 109),Z2253,Z2253⟩,⟨Z3563,(R Z6808 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z519,(R Z5046 u127 127),Z519,Z519⟩,⟨Z1579,Z5431,Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z6020,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3830,(R Z7358 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5176 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1789,(R (R Z5547 u93 93) u117 117),Z1789,Z1789⟩,⟨Z2878,(R Z6256 u28 28),Z2878,Z2878⟩,⟨(R (R Z4259 u90 90) u93 93),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨Z2140,(R Z5671 u127 127),Z2140,Z2140⟩,⟨Z3337,Z6592,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z304 7),(R Z4952 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1305 30),(R Z5377 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2281 76),(R (R Z5828 u109 109) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3644,(R (R Z6861 u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1659,Z5467,Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z6080,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3880,(R (R Z7550 u52 52) u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u1 Z827 1),(R Z5201 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,(R Z5567 u93 93),Z1846,Z1846⟩,⟨(R u121 Z2953 121),(R Z6364 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4304 u90 90),(R (R Z7801 u52 52) u116 116),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R (R Z5319 u90 90) u109 109),Z1129,Z1129⟩,⟨Z2187,Z5718,Z2187,Z2187⟩,⟨Z3386,(R (R Z6648 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R Z4972 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1389,Z1389⟩,⟨(R u126 Z2391 126),(R Z5852 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3719,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z623,(R (R Z5101 u84 84) u127 127),Z623,Z623⟩,⟨Z1720,(R Z5499 u117 117),Z1720,Z1720⟩,⟨(R Z2664 u116 116),Z6128,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4086,(R (R Z7616 u52 52) u116 116),Z4086,Z4086⟩⟩,⟨⟨Z877,(R Z5221 u127 127),Z877,Z877⟩,⟨(R (R Z1919 u103 103) u109 109),Z5589,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z3019 57),Z6416,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4360⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2225,Z5768,Z2225,Z2225⟩,⟨Z3500,(R (R Z6712 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z461 u12 12),Z4989,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2449 u103 103) u109 109),Z5980,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3782,(R (R Z7172 u52 52) u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5123 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R (R Z5520 u93 93) u127 127),Z1753,Z1753⟩,⟨Z2827,(R Z6194 u28 28),Z2827,Z2827⟩,⟨(R Z4182 u84 84),(R Z7690 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨Z926,Z5240,Z926,Z926⟩,⟨(R u104 Z1965 104),(R Z5609 u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z3069 u127 127),Z6478,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5642 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6548 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z268,(R Z4940 u90 90),Z268,Z268⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5360 u90 90),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z2268 u12 12),Z5800,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3572,(R (R Z6816 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z525 76),(R Z5055 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5435 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6036,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3840,(R Z7491 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5187 u84 84) u117 117),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1805,(R (R Z5551 u93 93) u109 109),Z1805,Z1805⟩,⟨(R u104 Z2914 104),Z6272,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4263 u90 90),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨Z35,Z4598,Z35,Z35⟩,⟨Z1088,(R Z5303 u117 117),Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),Z5687,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3352,Z6602,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z314 7),(R Z4958 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R (R Z5382 u90 90) u109 109),Z1358,Z1358⟩,⟨(R u76 Z2287 76),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3651,Z6878,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5079 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1689 65),Z5474,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z6094 u52 52) u116 116),Z2613,Z2613⟩,⟨Z3884,(R (R Z7576 u52 52) u116 116),Z3884,Z3884⟩⟩,⟨⟨(R u65 Z843 65),(R Z5205 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1855 104),(R (R Z5571 u93 93) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2957 121),Z6374,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4310 u90 90) u127 127),(R (R Z7813 u52 52) u116 116),(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4696 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z5736,Z2194,Z2194⟩,⟨Z3417,Z6662,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z398 1),(R Z4976 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5401 u90 90),Z1393,Z1393⟩,⟨Z2401,(R Z5869 u117 117),Z2401,Z2401⟩,⟨Z3738,Z7050,Z3738,Z3738⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5106 u84 84) u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1729,(R Z5508 u127 127),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),Z6138,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4116,(R (R Z7628 u52 52) u116 116),Z4116,Z4116⟩⟩,⟨⟨Z885,(R Z5226 u93 93),Z885,Z885⟩,⟨Z1924,Z5596,Z1924,Z1924⟩,⟨(R u57 Z3029 57),Z6434,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4921 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1175 71),(R Z5340 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2237,(R Z5773 u127 127),Z2237,Z2237⟩,⟨Z3509,Z6741,Z3509,Z3509⟩⟩,⟨⟨Z473,Z5014,Z473,Z473⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5419 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2454,(R Z5990 u28 28),Z2454,Z2454⟩,⟨Z3789,(R Z7253 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z723 7),(R Z5148 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5526 u93 93),Z1757,Z1757⟩,⟨Z2837,Z6208,Z2837,Z2837⟩,⟨(R Z4197 u93 93),Z7705,(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨Z943,Z5244,Z943,Z943⟩,⟨(R u7 Z1992 7),Z5615,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6488 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,Z5279,Z1047,Z1047⟩,⟨(R u57 Z2100 57),(R Z5651 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3320,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z291,(R (R Z4944 u90 90) u109 109),Z291,Z291⟩,⟨(R u57 Z1239 57),(R Z5366 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2272 76),(R Z5815 u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3579,(R (R Z6837 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5060 u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5439 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6052,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3860,(R Z7502 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5191 u84 84) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1816 u103 103),(R Z5556 u93 93),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 Z2940 57),(R (R Z6286 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4278 u90 90),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4618 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨Z2164,(R Z5692 u127 127),Z2164,Z2164⟩,⟨Z3359,(R (R Z6622 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z324 71),(R Z4962 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R Z5387 u90 90),Z1369,Z1369⟩,⟨Z2310,(R Z5842 u127 127),Z2310,Z2310⟩,⟨Z3672,Z6920,Z3672,Z3672⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5083 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1698 65),(R Z5481 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),Z6104,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4057 u90 90),(R (R Z7586 u52 52) u116 116),(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩,⟨⟨(R u65 Z851 65),Z5211,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u116 116),(R (R Z5580 u93 93) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4322,(R (R Z7828 u52 52) u116 116),Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z87,(R Z4716 u117 117),Z87,Z87⟩,⟨(R u7 Z1146 7),(R (R Z5328 u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z5755,Z2207,Z2207⟩,⟨Z3427,Z6670,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),Z4980,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5406 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2409,Z5956,Z2409,Z2409⟩,⟨Z3758,Z7148,Z3758,Z3758⟩⟩,⟨⟨Z657,(R (R (R Z5111 u84 84) u93 93) u117 117),Z657,Z657⟩,⟨Z1735,(R Z5512 u93 93),Z1735,Z1735⟩,⟨(R u126 Z2809 126),(R (R Z6164 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7634,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5230 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5600 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z6448,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨Z194,Z4925,Z194,Z194⟩,⟨Z1195,(R (R Z5344 u90 90) u109 109),Z1195,Z1195⟩,⟨Z2241,(R Z5782 u127 127),Z2241,Z2241⟩,⟨Z3521,(R (R Z6762 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z484,(R Z5021 u109 109),Z484,Z484⟩,⟨Z1553,(R (R Z5423 u93 93) u109 109),Z1553,Z1553⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z5998,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3805,Z7261,Z3805,Z3805⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5158 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1761,(R Z5537 u93 93),Z1761,Z1761⟩,⟨Z2849,(R (R Z6226 u52 52) u116 116),Z2849,Z2849⟩,⟨Z4208,Z7719,Z4208,Z4208⟩⟩,⟨⟨(R Z964 u84 84),Z5249,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z5623,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u128 128),Z6504,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4414 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4420 u93 93) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z5265,Z971,Z971⟩,⟨(R u104 (R Z2077 u103 103) 104),(R (R Z5631 u109 109) u127 127),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u126 Z3204 126),Z6524,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4933 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1206,(R Z5349 u90 90),Z1206,Z1206⟩,⟨Z2247,(R Z5790 u109 109),Z2247,Z2247⟩,⟨Z3546,Z6799,Z3546,Z3546⟩⟩,⟨⟨(R Z516 u12 12),(R (R Z5035 u109 109) u127 127),(R Z516 u12 12),(R Z516 u12 12)⟩,⟨Z1574,(R Z5428 u93 93),Z1574,Z1574⟩,⟨(R u104 (R u80 Z2495 80) 104),Z6014,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3826,(R (R Z7288 u52 52) u116 116),Z3826,Z3826⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5170 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,(R (R Z5543 u93 93) u109 109),Z1773,Z1773⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6248,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨(R Z4254 u90 90),(R Z7741 u28 28),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5290 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z5668 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3325,Z6580,Z3325,Z3325⟩⟩,⟨⟨(R Z296 u72 72),(R Z4949 u90 90),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1276 121),(R (R Z5374 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2277 76),(R Z5820 u109 109),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3632,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u76 Z581 76),(R Z5071 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u80 Z1640 80),Z5447,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6068,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3866,(R Z7527 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z817 1),(R Z5198 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R (R Z5564 u93 93) u109 109),Z1827,Z1827⟩,⟨(R u121 Z2950 121),Z6356,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4291 u90 90),Z7791,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4644 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1126 u94 94),(R Z5315 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,Z5714,Z2183,Z2183⟩,⟨Z3382,Z6638,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4969 u93 93),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1378,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1378,Z1378⟩,⟨(R u126 Z2386 126),(R Z5848 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3712,(R (R Z6980 u52 52) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z615,(R (R Z5088 u84 84) u93 93),Z615,Z615⟩,⟨Z1712,(R Z5493 u127 127),Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6120,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4068 u93 93),(R Z7596 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z864,Z5217,Z864,Z864⟩,⟨Z1893,(R (R Z5586 u93 93) u127 127),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6408,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4344,(R (R Z7849 u52 52) u116 116),Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4907 u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5333 u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,(R (R Z5764 u109 109) u117 117),Z2220,Z2220⟩,⟨Z3477,(R (R Z6704 u52 52) u116 116),Z3477,Z3477⟩⟩,⟨⟨Z436,Z4986,Z436,Z436⟩,⟨Z1461,(R (R Z5411 u90 90) u127 127),Z1461,Z1461⟩,⟨Z2425,Z5968,Z2425,Z2425⟩,⟨Z3775,Z7167,Z3775,Z3775⟩⟩,⟨⟨(R u80 Z689 80),(R Z5117 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1749,(R (R Z5517 u93 93) u117 117),Z1749,Z1749⟩,⟨(R u126 Z2818 126),Z6184,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4172 u84 84),(R (R Z7665 u52 52) u116 116),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨Z917,Z5236,Z917,Z917⟩,⟨(R u104 Z1961 104),Z5605,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3058 121),Z6464,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4440 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5270,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 (R (R Z2081 u72 72) u103 103) 104),Z5636,(R u104 (R (R Z2081 u72 72) u103 103) 104),(R u104 (R (R Z2081 u72 72) u103 103) 104)⟩,⟨Z3231,(R Z6534 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z247,(R Z4937 u90 90),Z247,Z247⟩,⟨Z1217,(R Z5354 u90 90),Z1217,Z1217⟩,⟨Z2254,(R (R Z5795 u109 109) u127 127),Z2254,Z2254⟩,⟨Z3564,Z6811,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z520 76),(R Z5050 u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1584,Z5432,Z1584,Z1584⟩,⟨(R u57 Z2512 57),(R (R Z6022 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3833,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u80 Z787 80),(R Z5181 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1791,(R Z5548 u93 93),Z1791,Z1791⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6260,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7750 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1078 30),(R Z5297 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2145,Z5673,Z2145,Z2145⟩,⟨Z3339,(R (R Z6594 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z305 7),Z4953,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5379 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2282,(R Z5829 u109 109),Z2282,Z2282⟩,⟨Z3645,Z6866,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5075 u84 84) u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5469 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),Z6086,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3881,(R (R Z7562 u52 52) u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u1 Z828 1),(R Z5202 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1848,(R (R Z5568 u93 93) u117 117),Z1848,Z1848⟩,⟨(R u121 Z2954 121),Z6366,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4306 u90 90),Z7804,(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z5320 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,Z5723,Z2188,Z2188⟩,⟨Z3388,Z6652,Z3388,Z3388⟩⟩,⟨⟨Z387,(R Z4973 u93 93),Z387,Z387⟩,⟨Z1390,(R Z5397 u90 90),Z1390,Z1390⟩,⟨(R u126 Z2393 126),(R Z5864 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3729,(R (R Z7007 u52 52) u116 116),Z3729,Z3729⟩⟩,⟨⟨Z625,(R (R Z5102 u84 84) u93 93),Z625,Z625⟩,⟨Z1723,Z5500,Z1723,Z1723⟩,⟨Z2665,(R Z6130 u28 28),Z2665,Z2665⟩,⟨Z4094,Z7619,Z4094,Z4094⟩⟩,⟨⟨Z878,(R Z5222 u93 93),Z878,Z878⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5591,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z6420,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4917 u84 84) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5337 u90 90) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,(R Z5770 u117 117),Z2230,Z2230⟩,⟨Z3501,Z6724,Z3501,Z3501⟩⟩,⟨⟨(R Z462 u12 12),(R Z4990 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5416 u90 90) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z5984,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3784,Z7220,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5126 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R Z5522 u93 93),Z1754,Z1754⟩,⟨Z2828,(R Z6196 u28 28),Z2828,Z2828⟩,⟨(R Z4184 u84 84),(R Z7693 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨Z938,Z5241,Z938,Z938⟩,⟨(R u104 Z1966 104),Z5610,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3071,Z6480,Z3071,Z3071⟩,(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4474,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R Z5276 u127 127),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z5644,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3317,(R Z6554 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z269,(R Z4941 u90 90),Z269,Z269⟩,⟨(R Z1232 u72 72),(R Z5361 u90 90),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2269,Z5805,Z2269,Z2269⟩,⟨Z3574,(R Z6829 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5057 u84 84) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5436,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6040,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3854,Z7495,Z3854,Z3854⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5188 u84 84) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1813 u103 103),(R Z5552 u93 93),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u104 Z2920 104),Z6278,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4266 u90 90),(R Z7763 u28 28),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1099 u54 54),Z5304,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2160 u58 58),(R Z5689 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3353,Z6614,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z315 7),Z4959,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,(R Z5383 u90 90),Z1359,Z1359⟩,⟨(R u76 Z2288 76),(R (R Z5836 u109 109) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3661,(R (R Z6879 u52 52) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5477 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z6098,Z2625,Z2625⟩,⟨Z3885,(R Z7578 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R u65 Z845 65),(R Z5206 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1857 104),(R (R Z5576 u93 93) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4311 u90 90) u127 127),(R (R Z7817 u52 52) u116 116),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4700,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R Z5324 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z5741,Z2196,Z2196⟩,⟨Z3422,Z6664,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),(R Z4977 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1426 76),(R (R Z5402 u90 90) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2402,(R (R Z5871 u117 117) u127 127),Z2402,Z2402⟩,⟨Z3754,(R Z7133 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1731,(R Z5509 u93 93),Z1731,Z1731⟩,⟨(R (R Z2743 u54 54) u61 61),Z6148,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4122 u84 84),(R (R Z7630 u52 52) u116 116),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨Z897,(R (R Z5227 u93 93) u109 109),Z897,Z897⟩,⟨Z1931,(R Z5597 u127 127),Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z6440,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨Z164,Z4922,Z164,Z164⟩,⟨Z1177,(R Z5341 u90 90),Z1177,Z1177⟩,⟨Z2238,Z5777,Z2238,Z2238⟩,⟨Z3512,Z6744,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z477 76),Z5015,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5420 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5992 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3792,(R Z7254 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R u7 Z725 7),(R Z5150 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5529 u93 93),Z1758,Z1758⟩,⟨Z2839,Z6212,Z2839,Z2839⟩,⟨(R Z4199 u93 93),Z7708,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨Z954,Z5245,Z954,Z954⟩,⟨(R u7 Z1993 7),(R Z5616 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6492,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4510 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R Z5284 u127 127),Z1049,Z1049⟩,⟨(R u57 Z2102 57),(R Z5652 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z292,(R Z4945 u90 90),Z292,Z292⟩,⟨(R u57 Z1242 57),(R Z5370 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2273,(R Z5816 u127 127),Z2273,Z2273⟩,⟨Z3609,(R Z6840 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z575 76),(R Z5063 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨Z2560,Z6056,Z2560,Z2560⟩,⟨Z3861,(R (R Z7510 u52 52) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5193 u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1817 u103 103),(R (R Z5558 u93 93) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2945 57),(R (R Z6288 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4279 u90 90),Z7778,(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4630 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R (R Z5309 u117 117) u127 127),Z1114,Z1114⟩,⟨Z2171,Z5696,Z2171,Z2171⟩,⟨Z3372,(R (R Z6624 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z325 71),(R Z4965 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z5388 u90 90),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z5844,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3675,(R Z6949 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1700 65),(R Z5483 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6106,Z2655,Z2655⟩,⟨(R Z4058 u90 90),(R Z7590 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R u65 Z853 65),Z5212,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R (R Z5581 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R (R Z6394 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4330,(R (R Z7830 u52 52) u116 116),Z4330,Z4330⟩⟩⟩,⟨⟨⟨Z88,(R Z4730 u127 127),Z88,Z88⟩,⟨(R u7 Z1148 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z5758,Z2210,Z2210⟩,⟨Z3428,Z6672,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),Z4981,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1449 30),(R (R Z5407 u90 90) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2413,Z5958,Z2413,Z2413⟩,⟨Z3759,(R (R Z7150 u52 52) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5112 u84 84) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1741,(R (R Z5513 u93 93) u109 109),Z1741,Z1741⟩,⟨(R u126 Z2812 126),Z6168,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4128 u84 84) u90 90),(R (R Z7641 u52 52) u116 116),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5231 u93 93) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5601,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z6452,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4927,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z5345 u90 90),Z1197,Z1197⟩,⟨Z2242,(R Z5783 u117 117),Z2242,Z2242⟩,⟨Z3522,Z6775,Z3522,Z3522⟩⟩,⟨⟨(R Z491 u90 90),Z5022,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1554,(R Z5424 u93 93),Z1554,Z1554⟩,⟨(R u104 Z2482 104),Z6002,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3806,Z7262,Z3806,Z3806⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5163 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1762,(R (R Z5538 u93 93) u117 117),Z1762,Z1762⟩,⟨Z2850,(R (R Z6228 u52 52) u116 116),Z2850,Z2850⟩,⟨Z4216,(R (R Z7728 u52 52) u116 116),Z4216,Z4216⟩⟩,⟨⟨(R Z966 u84 84),Z5251,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2067 104),(R Z5624 u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z3121 u116 116),Z6506,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4415 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z5266,Z973,Z973⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z5632,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u126 Z3205 126),(R (R Z6526 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4934,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,(R Z5350 u90 90),Z1207,Z1207⟩,⟨Z2248,(R (R Z5792 u109 109) u117 117),Z2248,Z2248⟩,⟨Z3547,Z6802,Z3547,Z3547⟩⟩,⟨⟨(R Z517 u12 12),Z5036,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1577,(R Z5429 u93 93),Z1577,Z1577⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6016,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3827,(R (R Z7290 u52 52) u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,(R Z5544 u93 93),Z1787,Z1787⟩,⟨(R (R Z2876 u103 103) u127 127),Z6252,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨(R Z4256 u90 90),(R Z7744 u28 28),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5291 u109 109) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z5669,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,Z6586,Z3326,Z3326⟩⟩,⟨⟨(R Z297 u72 72),(R Z4950 u90 90),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 Z1277 121),(R Z5375 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2278 76),(R Z5821 u109 109),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3633,Z6852,Z3633,Z3633⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5072 u84 84) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u80 Z1649 80),(R Z5453 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2596,Z6074,Z2596,Z2596⟩,⟨Z3868,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z823 1),(R Z5199 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1833,Z1833⟩,⟨(R u121 Z2951 121),Z6360,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4294 u90 90),(R (R Z7792 u52 52) u116 116),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4646 u109 109) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),(R Z5316 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,Z5715,Z2185,Z2185⟩,⟨Z3384,Z6644,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z335 7),(R Z4970 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R (R Z5394 u90 90) u109 109),Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z5850,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3713,(R Z6982 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z620,(R Z5089 u84 84),Z620,Z620⟩,⟨Z1715,(R Z5495 u117 117),Z1715,Z1715⟩,⟨(R Z2662 u116 116),Z6122,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4069,(R (R Z7603 u52 52) u116 116),Z4069,Z4069⟩⟩,⟨⟨Z866,(R Z5218 u117 117),Z866,Z866⟩,⟨Z1895,Z5587,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4350,(R (R Z7851 u52 52) u116 116),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5334 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2223,(R Z5765 u109 109),Z2223,Z2223⟩,⟨Z3489,Z6708,Z3489,Z3489⟩⟩,⟨⟨Z440,(R Z4987 u117 117),Z440,Z440⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5413 u90 90) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2427,Z5974,Z2427,Z2427⟩,⟨Z3776,(R (R Z7168 u52 52) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z703 u94 94),(R Z5120 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1750,(R Z5518 u93 93),Z1750,Z1750⟩,⟨Z2825,Z6188,Z2825,Z2825⟩,⟨(R (R Z4176 u84 84) u117 117),(R (R Z7683 u52 52) u116 116),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨Z918,Z5237,Z918,Z918⟩,⟨(R u104 Z1962 104),(R Z5607 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3059 121),Z6468,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4444,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5272,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2083,(R Z5637 u127 127),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6536 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z259,(R (R Z4938 u90 90) u93 93),Z259,Z259⟩,⟨Z1223,(R Z5356 u90 90),Z1223,Z1223⟩,⟨Z2256,Z5796,Z2256,Z2256⟩,⟨Z3568,Z6812,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z522 76),(R Z5051 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1585,Z5433,Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R (R Z6024 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3835,Z7392,Z3835,Z3835⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5182 u84 84) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1793,(R Z5549 u93 93),Z1793,Z1793⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6264,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4261 u90 90),(R Z7751 u28 28),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4590 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5301,Z1079,Z1079⟩,⟨Z2151,Z5678,Z2151,Z2151⟩,⟨Z3341,(R (R Z6596 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z306 7),Z4955,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R Z5380 u90 90),Z1341,Z1341⟩,⟨(R u76 Z2283 76),(R (R Z5831 u109 109) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3647,(R (R Z6867 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5076 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1666 1),(R Z5472 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z6090,Z2611,Z2611⟩,⟨Z3882,(R (R Z7564 u52 52) u116 116),Z3882,Z3882⟩⟩,⟨⟨Z833,(R Z5203 u90 90),Z833,Z833⟩,⟨(R u104 Z1849 104),(R Z5569 u93 93),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2955 121),Z6368,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4307 u90 90),(R (R Z7806 u52 52) u116 116),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4670 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z5321 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,(R Z5724 u127 127),Z2189,Z2189⟩,⟨Z3412,Z6658,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z389 1),(R Z4974 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5398 u90 90),Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z5866,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3735,(R (R Z7020 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z626,(R (R Z5103 u84 84) u93 93),Z626,Z626⟩,⟨Z1724,(R Z5502 u127 127),Z1724,Z1724⟩,⟨Z2735,Z6134,Z2735,Z2735⟩,⟨Z4102,(R (R Z7621 u52 52) u116 116),Z4102,Z4102⟩⟩,⟨⟨Z879,(R Z5223 u93 93),Z879,Z879⟩,⟨(R (R Z1922 u109 109) u117 117),Z5592,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3021 57),Z6424,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4918 u84 84),Z141,Z141⟩,⟨(R u71 Z1172 71),(R (R Z5338 u90 90) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2233,Z5771,Z2233,Z2233⟩,⟨Z3503,Z6727,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z467 76),Z4992,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5417 u90 90) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5986,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3786,Z7223,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z720 7),(R Z5145 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z5523 u93 93),Z1755,Z1755⟩,⟨Z2830,Z6200,Z2830,Z2830⟩,⟨(R (R Z4186 u84 84) u127 127),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨Z940,Z5242,Z940,Z940⟩,⟨Z1975,Z5611,Z1975,Z1975⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6484,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4478,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5277 u109 109),Z1044,Z1044⟩,⟨(R u57 Z2093 57),(R Z5646 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3318,(R Z6558 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z270,(R Z4942 u90 90),Z270,Z270⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R Z5362 u90 90) u127 127),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2270,(R Z5806 u127 127),Z2270,Z2270⟩,⟨Z3575,Z6832,Z3575,Z3575⟩⟩,⟨⟨Z535,(R Z5058 u84 84),Z535,Z535⟩,⟨(R (R Z1603 u93 93) u127 127),Z5437,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3858,Z7497,Z3858,Z3858⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1814 u103 103),(R Z5554 u93 93),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6280,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4267 u90 90),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4603,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R Z5306 u127 127),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z5690,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3355,Z6618,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z316 7),Z4960,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R Z5384 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2289,(R (R Z5837 u109 109) u127 127),Z2289,Z2289⟩,⟨Z3663,(R (R Z6881 u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1694 65),Z5479,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6100,Z2632,Z2632⟩,⟨Z3967,Z7582,Z3967,Z3967⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5207 u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1859,(R (R Z5577 u93 93) u117 117),Z1859,Z1859⟩,⟨(R u121 Z2959 121),Z6386,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4313 u93 93),(R (R Z7821 u52 52) u116 116),(R Z4313 u93 93),(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4706 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R (R Z5326 u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R Z5752 u127 127),Z2198,Z2198⟩,⟨Z3424,(R (R Z6666 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4978 u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),(R Z5403 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2404,(R Z5872 u127 127),Z2404,Z2404⟩,⟨Z3756,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5109 u84 84) u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1732,(R Z5510 u93 93),Z1732,Z1732⟩,⟨(R (R Z2744 u54 54) u61 61),Z6154,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4123 u84 84),(R (R Z7632 u52 52) u116 116),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z909,(R Z5228 u93 93),Z909,Z909⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5598,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3031 57),(R (R Z6442 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4923 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1182,(R Z5342 u90 90),Z1182,Z1182⟩,⟨Z2239,(R Z5779 u117 117),Z2239,Z2239⟩,⟨Z3517,(R (R Z6746 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z479 76),Z5016,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5421 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5994,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3801,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5154 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1759,(R Z5530 u93 93),Z1759,Z1759⟩,⟨Z2840,Z6218,Z2840,Z2840⟩,⟨(R Z4200 u93 93),Z7714,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z958,(R Z5246 u127 127),Z958,Z958⟩,⟨(R u7 Z1995 7),Z5618,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6496 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1050,(R Z5285 u109 109),Z1050,Z1050⟩,⟨(R u121 Z2112 121),Z5663,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,(R Z6568 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z293,(R Z4946 u90 90),Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5371 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,(R Z5817 u109 109),Z2274,Z2274⟩,⟨Z3610,(R Z6841 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5068 u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u30 Z1608 30),Z5441,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6060,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3862,(R Z7512 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R (R Z5194 u90 90) u93 93),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1818,(R (R Z5559 u93 93) u109 109),Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z6292,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4282 u90 90) u109 109),Z7779,(R (R Z4282 u90 90) u109 109),(R (R Z4282 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4632 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,(R Z5311 u127 127),Z1121,Z1121⟩,⟨Z2173,(R Z5707 u127 127),Z2173,Z2173⟩,⟨Z3373,Z6626,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),(R Z4966 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R (R Z5389 u90 90) u127 127),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z5845,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3707,(R (R Z6957 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z599,(R (R Z5085 u84 84) u90 90),Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z5487 u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6108,Z2658,Z2658⟩,⟨(R Z4060 u90 90),(R Z7593 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u65 Z854 65),Z5213,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R Z5582 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2963 121),Z6398,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4332,(R (R Z7838 u52 52) u116 116),Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,Z5759,Z2212,Z2212⟩,⟨Z3430,(R (R Z6694 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R Z4983 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1450 30),(R (R Z5408 u90 90) u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2415,Z5960,Z2415,Z2415⟩,⟨Z3760,Z7154,Z3760,Z3760⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1743,(R Z5514 u93 93),Z1743,Z1743⟩,⟨(R u126 Z2813 126),Z6172,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7643 u28 28),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5232 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1951 104),Z5602,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3046 121),(R Z6456 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4930,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R Z5346 u90 90),Z1200,Z1200⟩,⟨Z2243,(R (R Z5785 u117 117) u127 127),Z2243,Z2243⟩,⟨Z3524,Z6793,Z3524,Z3524⟩⟩,⟨⟨Z493,(R Z5028 u127 127),Z493,Z493⟩,⟨Z1557,(R Z5425 u93 93),Z1557,Z1557⟩,⟨(R u104 Z2485 104),Z6004,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3818,(R (R Z7263 u52 52) u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5167 u84 84) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z5540 u93 93),Z1763,Z1763⟩,⟨Z2858,Z6232,Z2858,Z2858⟩,⟨Z4232,(R Z7737 u28 28),Z4232,Z4232⟩⟩,⟨⟨(R Z967 u84 84),Z5256,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2068 104),(R Z5625 u109 109),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6508,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4432,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z976,(R Z5267 u127 127),Z976,Z976⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),Z5633,(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,⟨(R u126 Z3207 126),(R (R Z6528 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4935,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R Z5351 u90 90) u127 127),Z1210,Z1210⟩,⟨Z2250,(R Z5793 u109 109),Z2250,Z2250⟩,⟨Z3550,(R (R Z6804 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z518 u12 12),(R Z5041 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1578,(R (R Z5430 u93 93) u127 127),Z1578,Z1578⟩,⟨Z2507,Z6018,Z2507,Z2507⟩,⟨Z3829,(R Z7353 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u71 Z751 71),(R Z5175 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z5546 u93 93),Z1788,Z1788⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6254 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R (R Z4258 u90 90) u93 93),(R Z7745 u28 28),(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨Z2138,Z5670,Z2138,Z2138⟩,⟨Z3335,Z6588,Z3335,Z3335⟩⟩,⟨⟨Z298,(R (R Z4951 u90 90) u127 127),Z298,Z298⟩,⟨(R u30 Z1293 30),(R Z5376 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2279,(R (R Z5827 u109 109) u127 127),Z2279,Z2279⟩,⟨Z3642,(R (R Z6854 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5073 u84 84) u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5463 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2607 u116 116),Z6076,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3875,(R (R Z7537 u52 52) u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5200 u90 90) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1845 104),(R Z5566 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2952 121),(R Z6362 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4295 u90 90),(R (R Z7796 u52 52) u116 116),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4648 u109 109) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1128 u94 94),(R Z5317 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,(R Z5716 u127 127),Z2186,Z2186⟩,⟨Z3385,(R (R Z6646 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4971 u93 93) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R (R Z5395 u90 90) u109 109),Z1388,Z1388⟩,⟨(R u126 Z2390 126),(R Z5851 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3716,(R (R Z6990 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z621,(R Z5096 u84 84),Z621,Z621⟩,⟨Z1718,(R Z5498 u127 127),Z1718,Z1718⟩,⟨(R Z2663 u116 116),Z6124,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4074,Z7614,Z4074,Z4074⟩⟩,⟨⟨Z875,Z5219,Z875,Z875⟩,⟨Z1897,Z5588,Z1897,Z1897⟩,⟨Z3018,(R Z6412 u28 28),Z3018,Z3018⟩,⟨(R Z4356 u117 117),(R (R Z7852 u52 52) u116 116),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4911 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5335 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2224,(R (R Z5767 u109 109) u127 127),Z2224,Z2224⟩,⟨Z3498,(R (R Z6710 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z459,Z4988,Z459,Z459⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5976,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3780,(R (R Z7170 u52 52) u116 116),Z3780,Z3780⟩⟩,⟨⟨Z705,(R Z5121 u84 84),Z705,Z705⟩,⟨Z1752,(R Z5519 u93 93),Z1752,Z1752⟩,⟨Z2826,Z6192,Z2826,Z2826⟩,⟨(R Z4180 u84 84),(R (R Z7685 u52 52) u116 116),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨Z919,(R Z5239 u109 109),Z919,Z919⟩,⟨(R u104 Z1963 104),Z5608,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3060 121),Z6472,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4450,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5274,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z5640,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6544 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z267,(R Z4939 u90 90),Z267,Z267⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5357 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2259,Z5799,Z2259,Z2259⟩,⟨Z3570,Z6814,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5053 u117 117) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1600 u93 93),Z5434,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2535 121),Z6028,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3837,(R (R Z7393 u52 52) u116 116),Z3837,Z3837⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5186 u84 84) u127 127),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1799,(R (R Z5550 u93 93) u127 127),Z1799,Z1799⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6268,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4262 u90 90),(R (R (R Z7752 u28 28) u52 52) u116 116),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5302 u127 127),Z1082,Z1082⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5686 u109 109) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3351,Z6600,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z308 7),Z4956,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1352,(R (R Z5381 u90 90) u127 127),Z1352,Z1352⟩,⟨(R u76 Z2284 76),(R (R Z5832 u109 109) u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3649,Z6870,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5078 u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1672 1),(R Z5473 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u116 116),Z6092,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3883,(R (R Z7566 u52 52) u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5204 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1851 104),(R Z5570 u93 93),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2956 121),Z6370,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4308 u90 90),Z7812,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4686,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R Z5322 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2193,Z5735,Z2193,Z2193⟩,⟨Z3413,Z6660,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4975 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5400 u90 90),Z1392,Z1392⟩,⟨(R Z2396 u109 109),(R Z5868 u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3737,(R (R Z7032 u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5105 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,(R (R Z5505 u117 117) u127 127),Z1726,Z1726⟩,⟨(R (R Z2740 u54 54) u61 61),Z6136,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4114,Z7627,Z4114,Z4114⟩⟩,⟨⟨Z882,(R Z5225 u93 93),Z882,Z882⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5595,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3022 57),Z6428,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4920 u84 84) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1174 71),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2236,Z5772,Z2236,Z2236⟩,⟨Z3505,Z6740,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z470 76),Z5012,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5418 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z5988,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3787,(R Z7250 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z722 7),(R Z5146 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z5525 u93 93),Z1756,Z1756⟩,⟨Z2836,Z6204,Z2836,Z2836⟩,⟨(R Z4192 u90 90),(R (R Z7703 u52 52) u116 116),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨Z942,(R Z5243 u117 117),Z942,Z942⟩,⟨(R u7 Z1990 7),Z5614,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6486 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4486,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z5278,Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R (R Z5649 u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z6560 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z290,(R Z4943 u90 90),Z290,Z290⟩,⟨Z1235,(R Z5364 u90 90),Z1235,Z1235⟩,⟨Z2271,(R Z5810 u127 127),Z2271,Z2271⟩,⟨Z3577,Z6835,Z3577,Z3577⟩⟩,⟨⟨Z545,(R (R Z5059 u84 84) u93 93),Z545,Z545⟩,⟨(R Z1604 u127 127),Z5438,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2548 121),Z6048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3859,(R (R Z7499 u52 52) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5190 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1815,(R (R Z5555 u93 93) u117 117),Z1815,Z1815⟩,⟨(R u57 Z2939 57),Z6284,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4275 u90 90),(R (R (R Z7766 u28 28) u52 52) u116 116),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5307 u117 117),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z5691,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3357,Z6620,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z317 7),Z4961,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R Z5385 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,Z5841,Z2306,Z2306⟩,⟨Z3671,(R (R Z6883 u52 52) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5082 u84 84) u90 90),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5480 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z6102,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z4050 u84 84),Z7584,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5208 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1862 104),(R Z5579 u93 93),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2960 121),Z6390,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4316 u93 93),Z7827,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4707 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z5754,Z2204,Z2204⟩,⟨Z3425,(R (R Z6668 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),Z4979,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),(R Z5405 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2407,Z5954,Z2407,Z2407⟩,⟨Z3757,Z7145,Z3757,Z3757⟩⟩,⟨⟨Z652,(R (R Z5110 u84 84) u93 93),Z652,Z652⟩,⟨Z1734,(R Z5511 u93 93),Z1734,Z1734⟩,⟨(R Z2745 u61 61),(R (R Z6162 u52 52) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4124 u84 84),(R Z7633 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5229 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5599,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3032 57),(R (R Z6444 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4924,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1193,(R Z5343 u90 90),Z1193,Z1193⟩,⟨Z2240,Z5780,Z2240,Z2240⟩,⟨Z3519,Z6761,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z481 76),(R Z5017 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5422 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z5996,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3803,Z7258,Z3803,Z3803⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5155 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1760,(R (R Z5531 u93 93) u127 127),Z1760,Z1760⟩,⟨Z2842,Z6224,Z2842,Z2842⟩,⟨Z4206,(R (R Z7716 u52 52) u116 116),Z4206,Z4206⟩⟩,⟨⟨Z961,Z5248,Z961,Z961⟩,⟨(R u7 Z1996 7),Z5619,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6500,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R Z5287 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),Z5665,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z6572,Z3323,Z3323⟩⟩,⟨⟨(R Z294 u72 72),(R Z4947 u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 Z1250 57),(R (R Z5372 u90 90) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2275 76),(R Z5818 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3613,(R Z6844 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5069 u84 84) u117 117),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1637,(R Z5442 u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6062 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3863,Z7518,Z3863,Z3863⟩⟩,⟨⟨Z811,(R Z5195 u90 90),Z811,Z811⟩,⟨Z1820,(R (R Z5561 u93 93) u109 109),Z1820,Z1820⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6350,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4283 u90 90) u109 109),(R (R Z7780 u52 52) u116 116),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4636 u109 109) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),(R (R Z5313 u90 90) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z5708,Z2177,Z2177⟩,⟨Z3375,Z6628,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z328 71),(R Z4967 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R (R Z5390 u90 90) u109 109),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5846 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3708,(R Z6972 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z606,(R (R Z5086 u84 84) u90 90),Z606,Z606⟩,⟨(R u65 Z1703 65),Z5488,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6114,Z2659,Z2659⟩,⟨Z4062,(R Z7594 u28 28),Z4062,Z4062⟩⟩,⟨⟨(R u65 Z856 65),Z5215,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4334,(R (R Z7840 u52 52) u116 116),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5331 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2217,(R Z5760 u127 127),Z2217,Z2217⟩,⟨Z3443,Z6700,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z430 65),Z4984,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1455 30),(R Z5409 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2417,Z5962,Z2417,Z2417⟩,⟨Z3762,Z7155,Z3762,Z3762⟩⟩,⟨⟨Z683,(R Z5115 u84 84),Z683,Z683⟩,⟨Z1744,(R Z5515 u93 93),Z1744,Z1744⟩,⟨(R u126 Z2815 126),Z6178,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4150 u84 84),(R Z7648 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5233 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1954 104),Z5603,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3047 121),Z6460,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4931,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z5347 u90 90),Z1203,Z1203⟩,⟨Z2244,(R Z5787 u127 127),Z2244,Z2244⟩,⟨Z3528,Z6794,Z3528,Z3528⟩⟩,⟨⟨(R Z514 u12 12),(R Z5029 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1560,(R Z5426 u93 93),Z1560,Z1560⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6006,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3823,(R (R Z7276 u52 52) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R (R Z5541 u93 93) u127 127),Z1764,Z1764⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6240,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z4240 u117 117),(R Z7738 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R Z968 u84 84),Z5261,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z2070 104),(R Z5626 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3197 126),Z6512,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28170 ok28170)
