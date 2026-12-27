import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s25142 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950455947288) (lf 7305703380186586021930) (lf 155653)) (node (lf 106113677910173) (lf 6641602571436743295004) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 1144039663368699980) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 936849886958714892) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 139650057429044) (lf 936857581124190278) (lf 1155211)) (node (lf 1400875) (lf 102266124795948) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 10067181590) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114783927) (lf 972878684514615316) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 17046339595) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 8412634130898297126964) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395977) (lf 5903651732698609958920) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195173) (lf 8781505945485701529622) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 100061195714584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 125356808634452) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 7969885227341442498568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424599) (lf 7305649331493499338784) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335431) (lf 918820095219302428) (lf 972874283515314224) (lf 1335431)) (node (lf 11476967587) (lf 8486322014807327686684) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 139653412601940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621357445551784008) (lf 6124994653782087483412) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 112711552835717) (lf 109963646165064) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 1026940573351444524) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698537163) (lf 111063828348996) (lf 14698537163) (lf 14698537163)) (node (lf 3195139) (lf 909808495569223700) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626131) (lf 1080987063388209163) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 1026940573888315444) (lf 169328347742228) (lf 169328347742228)) (node (lf 132505178546321) (lf 720650714149552136) (lf 132505178546321) (lf 132505178546321)) (node (lf 3522861) (lf 972859989864153110) (lf 3522861) (lf 3522861))) (node (node (lf 103914654638235) (lf 105558753935384) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405487) (lf 105558888316992) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621479630) (lf 5682263784414951669772) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211625) (lf 1071957877122252832) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9463472261) (lf 139648446849052) (lf 972891881070067792) (lf 9463472261)) (node (lf 12148121765) (lf 1144024266984456220) (lf 12148121765) (lf 12148121765)) (node (lf 927851487757353094) (lf 1080990369036763238) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 140203907735783) (lf 7453178241490100633620) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302663) (lf 105562445103168) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 1144014372990271540) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 7453115184498247565320) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178765) (lf 7010483406417541988374) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 102265050595352) (lf 86871553228934) (lf 86871553228934)) (node (lf 170428463505430) (lf 139650460467254) (lf 170428463505430) (lf 170428463505430)) (node (lf 1531272257522401300) (lf 7969759126551875895304) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3408193) (lf 7305649328194964455450) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615890572) (lf 119860458258456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 139652608032832) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 7305586270103599759372) (lf 123710025212065) (lf 123710025212065)) (node (lf 9060401163) (lf 882806693040783396) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1237127) (lf 900818886352863243) (lf 7969885260326791331908) (lf 1237127)) (node (lf 15503581351) (lf 8486529180390187106332) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 108861046964236) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175186128) (lf 7453223277486374420500) (lf 16175186128) (lf 16175186128))) (node (node (lf 5436088337) (lf 139651399606344) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8412580087702768582708) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8191020976244990836744) (lf 7449731147) (lf 7449731147)) (node (lf 3408153) (lf 7305676347593705472022) (lf 3408153) (lf 3408153))) (node (node (lf 10330573015638421438472) (lf 94563637493784) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953526453) (lf 1080983769551077430) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332377) (lf 1071957875511640072) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244363) (lf 891813891624452122) (lf 3244363) (lf 3244363))) (node (node (lf 10671579287) (lf 17046355992) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118368) (lf 1008916274136924232) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789603) (lf 7010483400919983849484) (lf 15369789603) (lf 15369789603)) (node (lf 112159514787864) (lf 882796793409601574) (lf 112159514787864) (lf 112159514787864))))) (node (node (node (node (lf 286731) (lf 17045848075) (lf 7969885246033140170794) (lf 286731)) (node (lf 123708011454621) (lf 7084360458003596869660) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 123151745466452) (lf 55530505183301) (lf 55530505183301)) (node (lf 1612349146718330950) (lf 882782499758440460) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 1155085) (lf 864791193341919286) (lf 999907975907491910) (lf 1155085)) (node (lf 11745468587) (lf 981890283426283564) (lf 11745468587) (lf 11745468587)) (node (lf 972888033719779464) (lf 12349341728) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2015416) (lf 855765300040679444) (lf 2015416) (lf 2015416))) (node (node (lf 10403111059) (lf 125353654517846) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 1008905279020630068) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487312) (lf 7305604282303086018568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227943) (lf 8191237156723686408214) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 105565599039512) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 17047175254) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 7969903241739952013320) (lf 15101305037) (lf 15101305037)) (node (lf 3408225) (lf 747685506053357600) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 85770967367708) (lf 936856486981271620) (lf 1597579)) (node (lf 15235080355) (lf 864776896133988380) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 126458467762262) (lf 1630279) (lf 1630279)) (node (lf 15235375275) (lf 7305586274501646270484) (lf 15235375275) (lf 15235375275))) (node (node (lf 7527046280383705464964) (lf 14631256075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 1144039661221216300) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 13154189380) (lf 44535388921925) (lf 44535388921925)) (node (lf 3260675) (lf 999880488116797460) (lf 3260675) (lf 3260675))) (node (node (lf 98966516703378) (lf 1035953267949748324) (lf 98966516703378) (lf 98966516703378)) (node (lf 103916265447573) (lf 8412724202890844700724) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855378520966094717072) (lf 7969732104954111623176) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3391797) (lf 6051252716781923729434) (lf 3391797) (lf 3391797))) (node (node (lf 103914386186381) (lf 1026926274868150296) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 1080969471202066496) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144037465621381278) (lf 828743704692031500) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342703) (lf 8191237162221244547104) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000375941) (lf 1008900883591462956) (lf 122058139566174) (lf 10000375941)) (node (lf 15369412773) (lf 1008892084881096732) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 1144039664710877280) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718415) (lf 6125039689778361270292) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695903) (lf 1026926274868150283) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 102266661683252) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301325) (lf 5534689829625983565832) (lf 121510062301325) (lf 121510062301325)) (node (lf 3162383) (lf 720658410730946582) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 85767544340504) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 900819986669961270) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 7305703361494888349704) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522881) (lf 7453232287984164061210) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 5772050456) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 1144039662563393600) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961617) (lf 6125012663782550487052) (lf 123709890961617) (lf 123709890961617)) (node (lf 85771235328024) (lf 8191246171619522560036) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9739988966106397196292) (lf 98965375320116) (lf 7969930296323065118788) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 1144040759659118620) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 87970862596116) (lf 48933166948361) (lf 48933166948361)) (node (lf 16174940336) (lf 7969741118750436147220) (lf 16174940336) (lf 16174940336))) (node (node (lf 14026940557) (lf 112159514869836) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 7527172400960118521908) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448523) (lf 6124994647185017716744) (lf 14027448523) (lf 14027448523)) (node (lf 3195163) (lf 855785094336987158) (lf 3195163) (lf 3195163))) (node (node (lf 1270031589472165898) (lf 102266661404696) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 105016045559979) (lf 105565599219776) (lf 105016045559979) (lf 105016045559979)) (node (lf 15034163400) (lf 7674701293364533772296) (lf 15034163400) (lf 15034163400)) (node (lf 3440973) (lf 8191210137324945391642) (lf 3440973) (lf 3440973))) (node (node (lf 14966579351) (lf 131956025983000) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8486511190180933402696) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 7969714092754625363980) (lf 1859747) (lf 1859747)) (node (lf 9060401176) (lf 8191246172719034187814) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733703893778460) (lf 882806693846089776) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 810733700605444124) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907571876035) (lf 123159932829780) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 891789699013197836) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000833945388945089052676) (lf 1008906381149601846) (lf 1071967769371410506) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 918828887621337132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175202411205714526218) (lf 12349390886) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1802428) (lf 7969876226739257507860) (lf 1802428) (lf 1802428))) (node (node (lf 14161240211) (lf 17046757462) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 139650057011252) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353743) (lf 6125039683181291503624) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162411) (lf 7969885235038023893014) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 12482953240) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 139653279072356) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 8191291192222633558024) (lf 1826911) (lf 1826911)) (node (lf 3539297) (lf 855785095008075808) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 119857237549084) (lf 936857586492899398) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 1144019868937879580) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 139653009899606) (lf 56630687948871) (lf 56630687948871)) (node (lf 15168258218) (lf 675621314945531924) (lf 15168258218) (lf 15168258218))) (node (node (lf 1187979) (lf 17047175307) (lf 1187979) (lf 1187979)) (node (lf 103915728511141) (lf 7084369478396991160372) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495239061920104516) (lf 14496366680) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3482023) (lf 828747003898052630) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1080990363735162982) (lf 1237015) (lf 1237015)) (node (lf 846777897163571348) (lf 8486529193584326639668) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569923) (lf 7453232278088559411208) (lf 14698569923) (lf 14698569923)) (node (lf 3522869) (lf 828750302701420570) (lf 3522869) (lf 3522869))) (node (node (lf 103914654638221) (lf 109956934729752) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866527) (lf 1026926274868330560) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689952801) (lf 7453151215494289850380) (lf 53332689952801) (lf 53332689952801)) (node (lf 3482023) (lf 891800694129475616) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 1035922479140667403) (lf 7969885257028256448574) (lf 13221666949)) (node (lf 1368103) (lf 139648446398492) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 108860778528776) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913489) (lf 7010483405318030360596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140957193) (lf 139650862735424) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1035930180957028404) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769868) (lf 6493920521460625080328) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3293455) (lf 738672809240461334) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 1026906483658555416) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 1008906378532257846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 855785093397463048) (lf 1777753) (lf 1777753)) (node (lf 3227975) (lf 7305676349792728727578) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 126450682986520) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 109956934828104) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976714764496) (lf 7231817308207136849932) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 98965375057944) (lf 7305676356389798494246) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 9731907717) (lf 119858848129076) (lf 972885278631592004) (lf 9731907717)) (node (lf 11879620745) (lf 810742496564248620) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874249) (lf 107762072190996) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859795) (lf 828759098391920660) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1080976070084001868) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 8265042163909842763828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13893198023) (lf 7010438362724686807048) (lf 13893198023) (lf 13893198023)) (node (lf 3326235) (lf 972878684648833046) (lf 3326235) (lf 3326235))) (node (node (lf 120407194837147) (lf 98961684070424) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 1008916280176803912) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 7305793433487435923464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375445) (lf 7674737332057157451802) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293663) (lf 1080987063388209176) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 1144046260170129480) (lf 13356277955) (lf 13356277955)) (node (lf 195720049893412) (lf 828755799320117260) (lf 195720049893412) (lf 195720049893412)) (node (lf 14629928971) (lf 8781559997477323096102) (lf 14629928971) (lf 14629928971))))) (node (node (node (node (lf 1335429) (lf 102265051504668) (lf 7969876242132420296752) (lf 1335429)) (node (lf 2617548835) (lf 8486313007608072929308) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 1080987063388209236) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 972854492306014220) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112710479126669) (lf 1080963975456096310) (lf 1071975465952804952) (lf 112710479126669)) (node (lf 24741897609229) (lf 1008900880974118956) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 111062486171696) (lf 13758980291) (lf 13758980291)) (node (lf 140204243140798) (lf 7969885233938512265236) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 29139004497941) (lf 17047437447) (lf 29139004497941) (lf 29139004497941)) (node (lf 6863008549520194945170) (lf 1035926877187522612) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556881) (lf 7231844327605877866504) (lf 123709085556881) (lf 123709085556881)) (node (lf 3391789) (lf 8191264178321450680342) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305635340) (lf 126456320278552) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 1144024269400375360) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 8781623031379431981064) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506533) (lf 936849888300892192) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 1071965575314260038) (lf 2483101701)) (node (lf 12148056227) (lf 8265042150715703230492) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 1026943874973335648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 828747003763834900) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695889) (lf 105562176651328) (lf 1695889) (lf 1695889)) (node (lf 846773498580123812) (lf 8264961099116549947444) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1495239061920055308) (lf 5903588682303826657288) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3227913) (lf 8191048005539336503318) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 139654083960944) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1144040761269731380) (lf 1499191) (lf 1499191)) (node (lf 186922882998340) (lf 747672311913824264) (lf 186922882998340) (lf 186922882998340)) (node (lf 3506487) (lf 7453205266386399789082) (lf 3506487) (lf 3506487))) (node (node (lf 8117288054694580748428) (lf 1035937872303685656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9371810785588751548574) (lf 1008926176184107072) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12986944728738332016672) (lf 5903633720499123699724) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3219847) (lf 972865487422292000) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 864790093561856052) (lf 8191327250706466537534) (lf 188423)) (node (lf 10847144907794593103878) (lf 139652607737884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 87970325725196) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792662138928) (lf 7969714097152671875092) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214731785) (lf 109960223178824) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 864790090139303988) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 7305577260705321746440) (lf 5436465223) (lf 5436465223)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))) (node (node (lf 48929945329673) (lf 810742494416699416) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 139650191245366) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 936849886690279432) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424585) (lf 765696606027989018) (lf 3424585) (lf 3424585))) (node (node (lf 10805829787) (lf 123151745466392) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171361) (lf 1035937872303784008) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013430876934635680) (lf 6051252709085342334988) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 105557411430411) (lf 101166210678822) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 106507) (lf 1008905281906409524) (lf 909835983359918150) (lf 106507)) (node (lf 96768164659336) (lf 7379517379178834346028) (lf 96768164659336) (lf 96768164659336)) (node (lf 119310502125765) (lf 96767089967126) (lf 119310502125765) (lf 119310502125765)) (node (lf 2089207) (lf 882806691967041556) (lf 2089207) (lf 2089207))) (node (node (lf 1204243) (lf 123154362794068) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 1144024268595068980) (lf 12953460909) (lf 12953460909)) (node (lf 16040714439) (lf 7674521149379438624776) (lf 16040714439) (lf 16040714439)) (node (lf 3522845) (lf 7305766419586253045782) (lf 3522845) (lf 3522845))) (node (node (lf 102815008776339) (lf 1026919677798285336) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 139651668459596) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867210) (lf 8191237149027105013768) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490133) (lf 936833391868379162) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293657) (lf 139653278367768) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 139651667640396) (lf 13624729795) (lf 13624729795)) (node (lf 15369781412) (lf 828759097855049740) (lf 15369781412) (lf 15369781412)) (node (lf 125351036649483) (lf 972868785957175334) (lf 125351036649483) (lf 125351036649483)))))) (node (node (node (node (node (lf 286725) (lf 131948911722507) (lf 891813892698193962) (lf 286725)) (node (lf 123705863954589) (lf 7379472334386467536924) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 1144040762880344140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 101164465848332) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 139650056749067) (lf 8191327255104513048646) (lf 1269899)) (node (lf 10994466657705893576714) (lf 139650460385324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502109321) (lf 93468823470106) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781943) (lf 101165002719252) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 14630838358) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1144026467618357300) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 6125012661583527231496) (lf 62127843418185) (lf 62127843418185)) (node (lf 3309861) (lf 7305793441184017317910) (lf 3309861) (lf 3309861))) (node (node (lf 8043492070650799079562) (lf 100061329932312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 131953878499412) (lf 12953559227) (lf 12953559227)) (node (lf 15101305051) (lf 8191246156226359771144) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 7969732118148251156512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 85770967351324) (lf 104465953521726) (lf 1597575)) (node (lf 12013838499) (lf 102265051054108) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 139654083772500) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040878283) (lf 6272568606372032331796) (lf 16040878283) (lf 16040878283))) (node (node (lf 112711552966797) (lf 12483354708) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 1035947772606201900) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698504387) (lf 114362363281476) (lf 14698504387) (lf 14698504387)) (node (lf 3219847) (lf 7969930269934786052116) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 139653010219104) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 1035947773143072820) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353681) (lf 828752500516749320) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178801) (lf 8781623039076013375510) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 105558888153112) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 119859653017664) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708908190) (lf 5903624713299868942348) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3228009) (lf 7305793446681575456800) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000343173) (lf 810742494416699403) (lf 114361558171728) (lf 10000343173)) (node (lf 11611185285) (lf 8412634117704157593628) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 139653413552230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 7969687075554907602964) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433735) (lf 119859652853771) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 864793395116638260) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 7969624018563054534664) (lf 121509793849485) (lf 121509793849485)) (node (lf 3195149) (lf 7305631311597431685142) (lf 3195149) (lf 3195149))) (node (node (lf 100065692762246) (lf 864776894657298456) (lf 100065692762246) (lf 100065692762246)) (node (lf 170427993604118) (lf 864791189650931766) (lf 170427993604118) (lf 170427993604118)) (node (lf 52232775721031) (lf 8191120055436793167880) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440961) (lf 7453223280784909303834) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 1026932871938015256) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 8412724209487914467392) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 7969669056758351577100) (lf 123710025179345) (lf 123710025179345)) (node (lf 123154362793995) (lf 891813892295540772) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1368199) (lf 918833289358835764) (lf 8191246189211708604484) (lf 1368199)) (node (lf 15503646887) (lf 8855464061865049227292) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 111060070252556) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175186096) (lf 7674584206371291693076) (lf 16175186096) (lf 16175186096))) (node (node (lf 9731940489) (lf 139651399090187) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8486367063997741006900) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 666607518621007880) (lf 6375989319) (lf 6375989319)) (node (lf 3490073) (lf 7305703369191469744150) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 119858310512664) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1144040761403949110) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 7231979435594699227144) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260747) (lf 999900282681540634) (lf 3260747) (lf 3260747))) (node (node (lf 12819095707) (lf 123159932829720) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305052832) (lf 1035937872303800392) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892579) (lf 7231844329804901122060) (lf 1892579) (lf 1892579)) (node (lf 9060384792) (lf 7453376409769309945894) (lf 9060384792) (lf 9060384792))))) (node (node (node (node (lf 286739) (lf 17046790168) (lf 891806191687614506) (lf 286739)) (node (lf 123708011454609) (lf 7379508363183486566428) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 125351037157460) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7453376395475658784780) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 24740957921293) (lf 900819990092513334) (lf 8781650087062056714310) (lf 24740957921293)) (node (lf 12550774955) (lf 900814489111822380) (lf 12550774955) (lf 12550774955)) (node (lf 972891882211819656) (lf 108862389141536) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16510550200) (lf 7305793440084505690132) (lf 16510550200) (lf 16510550200))) (node (node (lf 12013723795) (lf 126452897726550) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1026919677798547508) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 7969687068957837836296) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260711) (lf 882787997316579350) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 109963645616152) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559221) (lf 131956026589296) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 8191264170624869285896) (lf 15101304989) (lf 15101304989)) (node (lf 3440993) (lf 7674638256163890004000) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 85767678558219) (lf 972885284000301124) (lf 1335443)) (node (lf 12013887651) (lf 981890282352541724) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 131956025983062) (lf 47833655337027) (lf 47833655337027)) (node (lf 15973761226) (lf 7453160227091591118868) (lf 15973761226) (lf 15973761226))) (node (node (lf 7527046286980976582794) (lf 126456320278539) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 1144040760732860460) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 114362497499206) (lf 44535388921869) (lf 44535388921869)) (node (lf 3318163) (lf 1071938082557460500) (lf 3318163) (lf 3318163))) (node (node (lf 98966046916740) (lf 139653278654564) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973625493) (lf 8486511179185817124916) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966672) (lf 8191093033839028895752) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3424565) (lf 6125039693076896153626) (lf 3424565) (lf 3424565))) (node (node (lf 121506572230797) (lf 139650862153752) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309471) (lf 139650862317632) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144036915530023070) (lf 7010429357724455305228) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408241) (lf 882793494874718240) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074117765) (lf 1008900880973791243) (lf 130854232637544) (lf 11074117765)) (node (lf 15369281669) (lf 1026906483659014172) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 1144040764222521440) (lf 1646665) (lf 1646665)) (node (lf 17114718383) (lf 6272613642368306118676) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695919) (lf 1035933476472012864) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 119859251150900) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 5682263782215928414216) (lf 121509793800333) (lf 121509793800333)) (node (lf 3211535) (lf 8781370837496880168982) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 85767678558232) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 1144024268729286710) (lf 100617327796375) (lf 100617327796375)) (node (lf 1540282755513507910) (lf 7453277314084833198088) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3547567) (lf 6494019610548032061466) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 14630420504) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 918844280784126024) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 6272586616372495335436) (lf 123709890961569) (lf 123709890961569)) (node (lf 94567060045848) (lf 891802893152731172) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 79791760533807327459983364) (lf 98965106901044) (lf 8191291225207982391364) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 1144046257217339420) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 90169885884436) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 8191102047635353419796) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 1008918476045942860) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672337) (lf 900818887158333492) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448519) (lf 6272568599774962565128) (lf 14027448519) (lf 14027448519)) (node (lf 3244315) (lf 882806692101259286) (lf 3244315) (lf 3244315))) (node (node (lf 1270031589404983306) (lf 864790088797028376) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105016045559963) (lf 109963645714504) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 7969849198544423469064) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457357) (lf 7305793443383040573466) (lf 3457357) (lf 3457357))) (node (node (lf 14966841503) (lf 17047437336) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 1144037464076976200) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 720652913172807692) (lf 1876069) (lf 1876069)) (node (lf 5771558923) (lf 891803992664358950) (lf 5771558923) (lf 5771558923))))) (node (node (node (node (lf 1106053) (lf 810733698323546123) (lf 891813893100847152) (lf 1106053)) (node (lf 8265006124671624773776) (lf 981883685282676764) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311491) (lf 125358956118100) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 909804097522712588) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95117487743109) (lf 1026920779927552054) (lf 972891875701358672) (lf 95117487743109)) (node (lf 1417261) (lf 918828887755554860) (lf 1417261) (lf 1417261)) (node (lf 1486230763019452426) (lf 107763280150566) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 140203773386943) (lf 882786897804951572) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7748434236364146507923) (lf 17046355979) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 119858847727668) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 6493974564656153624584) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195179) (lf 8191246163922941165590) (lf 3195179) (lf 3195179))) (node (node (lf 10477894764999764770828) (lf 14631256088) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12685058205) (lf 139653413290086) (lf 12685058205) (lf 12685058205)) (node (lf 53332690001951) (lf 936823496263729160) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391845) (lf 882806692772347936) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 1008892087498440732) (lf 972886383511928902) (lf 1089541)) (node (lf 55528894341157) (lf 7527172387765978988572) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 139653278367830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857051963562) (lf 5903651739295679725588) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187975) (lf 900825487650652224) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 819754093865517108) (lf 97318390243469) (lf 97318390243469)) (node (lf 12248998395249496195084) (lf 5460866824533992112136) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 139653412872294) (lf 30238650343447) (lf 30238650343447)) (node (lf 828761849185206420) (lf 8855464075059188760628) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 7674593206973476683784) (lf 14698569875) (lf 14698569875)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))) (node (node (lf 121506840682637) (lf 119860189790232) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551833759) (lf 1035933474257289280) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332287299617) (lf 7674512144379207122956) (lf 53332287299617) (lf 53332287299617)) (node (lf 3252619) (lf 936836690403262496) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 819754097288069172) (lf 8191246185913173721150) (lf 13221798021)) (node (lf 30239724199971) (lf 119857237114908) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 9127657480) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913457) (lf 7231844334202947633172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731789) (lf 918844284475113544) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1080966177230815284) (lf 11879702699) (lf 11879702699)) (node (lf 990904631520952460) (lf 828743704423596040) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 1035913683047514136) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 1026920777310175286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 882806691161735176) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260743) (lf 7453250302382673575962) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 131948912214040) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 119860189888584) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764448) (lf 7305604284502109274124) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 100064618266648) (lf 936849888703545382) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 13490069641) (lf 119858847449099) (lf 8781623064364780814404) (lf 13490069641)) (node (lf 12416491657) (lf 981883686356418604) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745161) (lf 114359142055956) (lf 57730333745161) (lf 57730333745161)) (node (lf 1859763) (lf 7305703368091958116372) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 9060401236) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 8412616116499787612212) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 7231799291609604079624) (lf 14966972619) (lf 14966972619)) (node (lf 3440925) (lf 999900282413105174) (lf 3440925) (lf 3440925))) (node (node (lf 102814874558611) (lf 98961818288152) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 1080973874214862920) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 7453367386077380771848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391829) (lf 7969885237237047148570) (lf 3391829) (lf 3391829))) (node (node (lf 35736342732825) (lf 139653009899544) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 119860458324044) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 7305676342096147333132) (lf 195719848296484) (lf 195719848296484)) (node (lf 123154362794008) (lf 8191291208715307974694) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1597573) (lf 864776894657298443) (lf 7674737344151785357360) (lf 1597573)) (node (lf 2885984291) (lf 8855247889082935050268) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 139653009899604) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243913) (lf 5682272796012252938260) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552868493) (lf 139650191646774) (lf 1071978764487688286) (lf 112711552868493)) (node (lf 26941055082509) (lf 139649520140332) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 13960151120) (lf 14698520779) (lf 14698520779)) (node (lf 140203706269886) (lf 8191246162823429537812) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 46731190542357) (lf 17047437323) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 1080962874132316212) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 7305631303900850290696) (lf 132505178579089) (lf 132505178579089)) (node (lf 3440941) (lf 8191291199919214952470) (lf 3440941) (lf 3440941))) (node (node (lf 1279038238836817932) (lf 131953878499352) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211759) (lf 918839882871832640) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 999873891047030792) (lf 123710025195679) (lf 123710025195679)) (node (lf 3539301) (lf 972878685319921696) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 1035913685262712860) (lf 936859785516154954) (lf 4630585349)) (node (lf 15369281699) (lf 8412616103305648078876) (lf 15369281699) (lf 15369281699)) (node (lf 113812943986883) (lf 1080987070501879904) (lf 113812943986883) (lf 113812943986883)) (node (lf 17114734831) (lf 7010456383720266088468) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302667) (lf 105558753935371) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 8412535051706494795828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 828739306377019400) (lf 114912724082885) (lf 114912724082885)) (node (lf 3260681) (lf 6125039690877872898070) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 774704900767711256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 1144046258827952180) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922882998292) (lf 828755799051681800) (lf 186922882998292) (lf 186922882998292)) (node (lf 3309887) (lf 7969714100451206758426) (lf 3309887) (lf 3309887))) (node (node (lf 8117414157133615939732) (lf 1080973869248479256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9371810785588751483038) (lf 1026940574693621824) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585320401054597152) (lf 6272568601973985820684) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 1071944679627227168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 864790088797028363) (lf 972881980096708670) (lf 319495)) (node (lf 10847144912192639614982) (lf 8412724189696705167388) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 91268860657676) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657386792661942320) (lf 8191075026037589147668) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 864790090273521716) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 7453151213295266594824) (lf 6376005711) (lf 6376005711)) (node (lf 3277079) (lf 7969741119849947774998) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233353) (lf 102266124468248) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526455) (lf 1008926175513018422) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348761) (lf 972878683709308936) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490121) (lf 8781415875692177211418) (lf 3490121) (lf 3490121))) (node (node (lf 10805829783) (lf 125351037157400) (lf 10805829783) (lf 10805829783)) (node (lf 106115557105825) (lf 1080973869248577608) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 6125039685380314759180) (lf 15504023779) (lf 15504023779)) (node (lf 105562444922904) (lf 1071957877524906022) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 221195) (lf 1035926879402246196) (lf 8781560015069509140550) (lf 221195)) (node (lf 101166211170440) (lf 7527091331768779194412) (lf 101166211170440) (lf 101166211170440)) (node (lf 119311039013063) (lf 12349259798) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023655) (lf 891813891221798932) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 123154631229524) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 918833285667848244) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 7969669054559328321544) (lf 16040845519) (lf 16040845519)) (node (lf 3211553) (lf 7969849206241004863510) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820755) (lf 1035926877187244056) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 12482953300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867162) (lf 882780300735184904) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3539285) (lf 8191327230915257237530) (lf 3539285) (lf 3539285))) (node (node (lf 53330676293649) (lf 1080990361923141656) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 1008926176989413452) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 882806691430170636) (lf 125909249589412) (lf 125909249589412)) (node (lf 125353654517784) (lf 999890383721447462) (lf 125353654517784) (lf 125353654517784)))))) (node (node (node (node (node (lf 548869) (lf 131950724382744) (lf 7969876238833885413418) (lf 548869)) (node (lf 123708011454623) (lf 774704903452196892) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 1144046260438564940) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7305766414088694906892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 102266796302390) (lf 972886378143219782) (lf 1400971)) (node (lf 10994466657705893576714) (lf 7379562415175108132908) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311039013001) (lf 108861986488346) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577667257) (lf 7305766418486741418004) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013707411) (lf 14630436875) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 98961818550324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192781) (lf 6272586614173472079880) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162407) (lf 7674728322658879438870) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539944263818) (lf 119858981683224) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 17047175252) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 891787499989942280) (lf 14832853197) (lf 14832853197)) (node (lf 3342687) (lf 828753601639006240) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1204363) (lf 85767544340491) (lf 891820490707484740) (lf 1204363)) (node (lf 11476983971) (lf 139650460254236) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 123159932829782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040878251) (lf 6493929535256949604372) (lf 16040878251) (lf 16040878251))) (node (node (lf 6346382602072256233604) (lf 12482936843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1080983768879988780) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 118760409858116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3227907) (lf 936830093333495828) (lf 3227907) (lf 3227907))) (node (node (lf 810733704834072708) (lf 139653009899531) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 1080983769416859700) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966728) (lf 7305649318299359805448) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3309873) (lf 999881587628425238) (lf 3309873) (lf 3309873))) (node (node (lf 103914386186389) (lf 119859652853784) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200686117051) (lf 1008911876090396736) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621479582) (lf 6124985642184786214924) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3342697) (lf 7674728328156437577760) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074084997) (lf 864785690750451723) (lf 999917876880851032) (lf 11074084997)) (node (lf 15369347237) (lf 85767679016988) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 139654084640880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911055) (lf 693635713455046676) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 1008911876090232843) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 900822192135667764) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 8190984947447971807240) (lf 121510062301381) (lf 121510062301381)) (node (lf 3244301) (lf 7969714098252183502870) (lf 3244301) (lf 3244301))) (node (node (lf 100066162565254) (lf 900805692213133336) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015777091751) (lf 981890284097372214) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 765686710423339016) (lf 52232775720983) (lf 52232775720983)) (node (lf 3473729) (lf 6272640667264605274138) (lf 3473729) (lf 3473729))) (node (node (lf 2214846491) (lf 1080976068271767576) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 8486511185782886891584) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179297) (lf 675616916899020812) (lf 123710025179297) (lf 123710025179297)) (node (lf 85770966892568) (lf 7674737337554715590692) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1630343) (lf 98965106884660) (lf 891820485338775620) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1144039660147474460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 114358605185036) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507124760752) (lf 7969732111551181389844) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805715085) (lf 139651399639112) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 8855301945472603127860) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 5682272789415183171592) (lf 7449731143) (lf 7449731143)) (node (lf 3522841) (lf 7969786155846221561878) (lf 3522841) (lf 3522841))) (node (node (lf 10404098780955983101962) (lf 139649519812632) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1515701) (lf 900825491073204288) (lf 1515701) (lf 1515701)) (node (lf 53332287234073) (lf 7305766411889671651336) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293515) (lf 101165405372442) (lf 3293515) (lf 3293515))) (node (node (lf 14966579355) (lf 125358956118040) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 139651399204936) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007331) (lf 7305631306099873546252) (lf 15504007331) (lf 15504007331)) (node (lf 5637341195) (lf 7674737338654227218470) (lf 5637341195) (lf 5637341195))))) (node (node (node (node (lf 548883) (lf 774704900767711243) (lf 8781541985277836836906) (lf 548883)) (node (lf 864779649745649808) (lf 7527082315773431414812) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042086981) (lf 126450683002964) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 7674737324360576057356) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42334217805837) (lf 918834388870463542) (lf 1071965570348154950) (lf 42334217805837)) (node (lf 12550791339) (lf 900814489246040108) (lf 12550791339) (lf 12550791339)) (node (lf 972891882211803272) (lf 10738270240) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1769656) (lf 7453367392674450538516) (lf 1769656) (lf 1769656))) (node (node (lf 14161207443) (lf 126453166162006) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1035926877187506228) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 8191047997842755108872) (lf 132505178595533) (lf 132505178595533)) (node (lf 3309863) (lf 7453376400973216923670) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 112162668904472) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 17047437498) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 909801898499457032) (lf 14832738461) (lf 14832738461)) (node (lf 3490145) (lf 792721502327144480) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 85771235803164) (lf 999906881764573252) (lf 1597587)) (node (lf 15235113123) (lf 8412580074508629049372) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 17047437398) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973761194) (lf 7969669061156398088212) (lf 15973761194) (lf 15973761194))) (node (node (lf 7527046286980775231620) (lf 17047175303) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 1144046258291081260) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 13288407110) (lf 42336231399437) (lf 42336231399437)) (node (lf 3350935) (lf 5903651740395191353366) (lf 3350935) (lf 3350935))) (node (node (lf 810733704834072708) (lf 1080990363466727526) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103915996881045) (lf 8855446060660679245876) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906933904) (lf 828753600028393480) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3473717) (lf 6272613645666841002010) (lf 3473717) (lf 3473717))) (node (node (lf 103914654638229) (lf 918844280247222296) (lf 103914654638229) (lf 103914654638229)) (node (lf 140200551866551) (lf 119859653034048) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (node (lf 3441009) (lf 7674737335355692335136) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221601413) (lf 1026915282369413164) (lf 7969876249829001691198) (lf 13221601413)) (node (lf 125906229436549) (lf 1035913683047972892) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1144040764490956900) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762097385646) (lf 6493974571253223391252) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7600842271574581133446) (lf 1035933474257109003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1008908583192756276) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769924) (lf 5903624711100845686792) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 119857236639768) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 918834385313693750) (lf 105015642742935) (lf 105015642742935)) (node (lf 1540282755513507862) (lf 7969786148149640167432) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3162439) (lf 828755800259641370) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 123151745450008) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 8412634141893413404744) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 828747003226963980) (lf 123709890896033) (lf 123709890896033)) (node (lf 94560952975371) (lf 936838889426518052) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 9740205138888510980100) (lf 98961818288139) (lf 936856481612562500) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 7379508371979579588652) (lf 12416508041) (lf 12416508041)) (node (lf 57730333810761) (lf 96766955749396) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023635) (lf 747678908983590932) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 1026932874555457612) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 900818887292551220) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966989007) (lf 6493929528659879837704) (lf 14966989007) (lf 14966989007)) (node (lf 3277083) (lf 891813891356016662) (lf 3277083) (lf 3277083))) (node (node (lf 87421711769747) (lf 900818886352863256) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399648939) (lf 109963645730888) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610379350171) (lf 8191210127429340741640) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490125) (lf 7969876230037792391194) (lf 3490125) (lf 3490125))) (node (node (lf 8191210140627843104918) (lf 1026943867054456856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 1144039663100264520) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 7305658327697637818380) (lf 57731139018789) (lf 57731139018789)) (node (lf 9328836632) (lf 8781541983078813581350) (lf 9328836632) (lf 9328836632))))) (node (node (node (node (lf 1138821) (lf 810733704162213916) (lf 7305766433879904206896) (lf 1138821)) (node (lf 1008911880453079184) (lf 8264952078723155656732) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840344261) (lf 131956025983060) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 8781559983183671934988) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112709673787525) (lf 1035927978913873974) (lf 999913473465630800) (lf 112709673787525)) (node (lf 26941055131685) (lf 1144026467081486380) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 107763548586026) (lf 13893214411) (lf 13893214411)) (node (lf 140204243271902) (lf 7453376399873705295892) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1220629) (lf 123159932829707) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1008905279020646452) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579145) (lf 828750301493461000) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244331) (lf 891795196571336726) (lf 3244331) (lf 3244331))) (node (node (lf 10477894764999764770828) (lf 123157785346072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12684992669) (lf 900825484228100160) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393488019486) (lf 8191327221019652587528) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424613) (lf 891813892027105312) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 1008892084880637963) (lf 999907981276201030) (lf 872488965)) (node (lf 10773348923200854310916) (lf 900805693018800156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 139653412601942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 6125012668180596998164) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 900825487919087680) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 819754093999734836) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495239061920104460) (lf 5534653800828964536328) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3178761) (lf 7305604289999667413014) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 139653412601867) (lf 47832447000599) (lf 47832447000599)) (node (lf 846776247694688404) (lf 1144039661758087220) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119860928987282) (lf 7969741112153366380552) (lf 119860928987282) (lf 119860928987282)) (node (lf 3408183) (lf 7231844337501482516506) (lf 3408183) (lf 3408183))) (node (node (lf 103914386137229) (lf 1008916274136809496) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084410014100092207262) (lf 1080969471202082880) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457315920) (lf 7969660049559096819724) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3449251) (lf 8781587015776552484896) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 819754097556504628) (lf 891817186803892286) (lf 1105927)) (node (lf 56628540203047) (lf 139648446414876) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 81373255860236) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454063665) (lf 7305631310497920057364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 109960223162440) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 139650460450868) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989720716) (lf 7010429355525432049672) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3162391) (lf 7010510428015306260502) (lf 3162391) (lf 3162391))) (node (node (lf 18143619751945) (lf 1080949679992307736) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 139650191228982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 891813890416492552) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293511) (lf 7674611231267590848538) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 17046339608) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 1008916274136907848) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 7453178237092054122508) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 12483354648) (lf 972878685722574886) (lf 12483354648) (lf 12483354648)))) (node (node (node (lf 900799099506311300) (lf 119858848161844) (lf 999906876395864132) (lf 900799099506311300)) (node (lf 12416589961) (lf 8264952087519248678956) (lf 12416589961) (lf 12416589961)) (node (lf 99135754527527676485877828) (lf 9932963860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1728691) (lf 7969786154746709934100) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 14630838356) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 8486403092794760036404) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 7305586267904576503816) (lf 16040714443) (lf 16040714443)) (node (lf 3473693) (lf 101165136936982) (lf 3473693) (lf 3473693))) (node (node (lf 120407060603027) (lf 119858847449112) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 139651400024136) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 7674728314962298044424) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424597) (lf 891797395594592282) (lf 3424597) (lf 3424597))) (node (node (lf 53328528777241) (lf 1035953265466703896) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 139651667624012) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 7453250294686092181516) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 123151744958475) (lf 936839988938145830) (lf 123151744958475) (lf 123151744958475))))) (node (node (node (node (lf 1138823) (lf 864776899690758172) (lf 7969885249331675054128) (lf 1138823)) (node (lf 2886000675) (lf 1144013271868014620) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878649893058) (lf 1080989262411497556) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129454227529) (lf 5903633724897170210836) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95118293049477) (lf 105565599621184) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 119858310856748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416439491) (lf 130854635290686) (lf 120410416439491) (lf 120410416439491)) (node (lf 3162371) (lf 891794097059708948) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 1035951068658057312) (lf 46732801155093) (lf 46732801155093)) (node (lf 20669964324) (lf 139650057027636) (lf 20669964324) (lf 20669964324)) (node (lf 132506252353737) (lf 7969714090555602108424) (lf 132506252353737) (lf 132506252353737)) (node (lf 3457325) (lf 936831192845123606) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305586188) (lf 17047175192) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893667069982) (lf 981896881838325824) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202699612367) (lf 1071931485487693832) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457383) (lf 999900283084193824) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 1035913683047514123) (lf 972888582535184458) (lf 1409392645)) (node (lf 125905692565667) (lf 8486403079600620503068) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 139653010899040) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175194319) (lf 7231817312605183361044) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433739) (lf 105562445086784) (lf 1433739) (lf 1433739)) (node (lf 846773498580123788) (lf 8486322028001467220020) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724082829) (lf 7010393326728413020168) (lf 114912724082829) (lf 114912724082829)) (node (lf 3293449) (lf 6493974572352735019030) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 810733698323546136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1396149973036613654) (lf 900822192269885494) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1531272257522401300) (lf 7305676339897124077576) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3350935) (lf 8191075029336124031002) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 139651399090200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9371810785588483047582) (lf 1035947773948379200) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025212121) (lf 6493929530858903093260) (lf 123710025212121) (lf 123710025212121)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 864790093830291508) (lf 7453376426261984362564) (lf 581639)) (node (lf 10847144912193109417990) (lf 8486511165991677591580) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 104463000387596) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792259289136) (lf 720657311219318804) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5435957257) (lf 1035937874518523976) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 981890283963154484) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 7674512142180183867400) (lf 5302214727) (lf 5302214727)) (node (lf 3293463) (lf 8191102048734865047574) (lf 3293463) (lf 3293463))) (node (node (lf 10330573015638421454868) (lf 900814488306286616) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953526455) (lf 1026940574022533174) (lf 12953526455) (lf 12953526455)) (node (lf 48934106505241) (lf 999900281473581064) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162443) (lf 7453277323980437848090) (lf 3162443) (lf 3162443))) (node (node (lf 12819112095) (lf 126450683002904) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 139651399188552) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876195) (lf 6272613637970259607564) (lf 1876195) (lf 1876195)) (node (lf 109960223064088) (lf 7969849215037097885734) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 352267) (lf 1035926877187244043) (lf 7969930297422576746566) (lf 352267)) (node (lf 101166882275464) (lf 981884785868062764) (lf 101166882275464) (lf 101166882275464)) (node (lf 119310502125705) (lf 107762206408726) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023607) (lf 909828289731313684) (lf 2023607) (lf 2023607))) (node (node (lf 1812111379) (lf 126452897726548) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 981896881033019444) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 8191029983444245594120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244321) (lf 8191210135125922136086) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 1080962874132037656) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 14631256148) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 7453376393276635529224) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3359063) (lf 972862188887408666) (lf 3359063) (lf 3359063))) (node (node (lf 87045020344130017658339344) (lf 139653412601880) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 139652608131148) (lf 15235342531) (lf 15235342531)) (node (lf 15369535652) (lf 891813890684928012) (lf 15369535652) (lf 15369535652)) (node (lf 126452897726488) (lf 8781650069469870669862) (lf 126452897726488) (lf 126452897726488)))))) (node (node (node (node (node (lf 155659) (lf 17046757400) (lf 7674737340853250474026) (lf 155659)) (node (lf 123705863938193) (lf 6715425576528734748700) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 14630436948) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 7305793435686459179020) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 864791193073483830) (lf 8781623065464292442182) (lf 1663115)) (node (lf 1342097980609806346) (lf 864785692227010604) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 936859236700815496) (lf 111061009776666) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2015448) (lf 7969849205141493235732) (lf 2015448) (lf 2015448))) (node (node (lf 14161191059) (lf 123154362794070) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 119858847711284) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 828747002958528520) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211559) (lf 7969876227838769135638) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 139650190983192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 123157785346134) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 8781541966586139164680) (lf 14832853149) (lf 14832853149)) (node (lf 3375457) (lf 8191102054232423186464) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 85771235786780) (lf 909834889216999492) (lf 1335435)) (node (lf 12013854883) (lf 864776895999770652) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 125358956118102) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040681643) (lf 828744804740546580) (lf 16040681643) (lf 16040681643))) (node (node (lf 7526974222789667537028) (lf 12483354710) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 139652607868972) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 122058944790596) (lf 1679437) (lf 1679437)) (node (lf 3252619) (lf 972858890352525332) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 1035953265466703883) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916265447589) (lf 139652607934516) (lf 103916265447589) (lf 103916265447589)) (node (lf 8265082710607389065360) (lf 7453223270889304653832) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3375413) (lf 1071939182069088278) (lf 3375413) (lf 3375413))) (node (node (lf 121506572230805) (lf 1008911876090232856) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200686117047) (lf 1035933474257272896) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371954918371161129118) (lf 6272559594774731063308) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3285391) (lf 7969876233336327274528) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 94567060389932) (lf 118759604682840) (lf 13221568645)) (node (lf 12148056197) (lf 119857237098524) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177416278150) (lf 8486529217773582450784) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911023) (lf 6051252713483388846100) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 1008911878976176192) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 102266661666868) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 630578721601978376) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260685) (lf 8191075027137100775446) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 918820090991050776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 1144019870682710070) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 828759097586614280) (lf 48934106488855) (lf 48934106488855)) (node (lf 3506497) (lf 7305658335394219212826) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 139651667558424) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 1144037463540105280) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 5903651734897633214476) (lf 123710025113761) (lf 123710025113761)) (node (lf 85763786211339) (lf 7969885242734605287460) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1122313) (lf 98961684070411) (lf 8781541999571487998020) (lf 1122313)) (node (lf 11879637157) (lf 8855473069064303984668) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745221) (lf 82473304375316) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507124760752) (lf 7305658332095684329492) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456909) (lf 112159246434380) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1144019870548492340) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 5903633718300100444168) (lf 7449862223) (lf 7449862223)) (node (lf 3162395) (lf 792716004769005590) (lf 3162395) (lf 3162395))) (node (node (lf 10404098780955983101962) (lf 819754091852234776) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1581241) (lf 105565599203392) (lf 1581241) (lf 1581241)) (node (lf 15101272265) (lf 7453340364479616499720) (lf 15101272265) (lf 15101272265)) (node (lf 3342667) (lf 7453340374375221149722) (lf 3342667) (lf 3342667))) (node (node (lf 12819095703) (lf 126458467762200) (lf 12819095703) (lf 12819095703)) (node (lf 869298094524989600) (lf 139652608098376) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859779) (lf 7453205258689818394636) (lf 1859779) (lf 1859779)) (node (lf 9328820248) (lf 7969885243834116915238) (lf 9328820248) (lf 9328820248))))) (node (node (node (node (lf 548899) (lf 774704907143184412) (lf 972870984980430890) (lf 548899)) (node (lf 1008894837821505680) (lf 810733700471226396) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713432342723) (lf 17046356052) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 7969885229540465754124) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 80999653353768227677749252) (lf 100064618512438) (lf 972888577166475338) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 1144024268058198060) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 12349374500) (lf 1663051) (lf 1663051)) (node (lf 1810621) (lf 7674728321559367811092) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 131950724382806) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 1080962874132299828) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595529) (lf 693629116385280008) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 12482936856) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 139653010636896) (lf 12953559197) (lf 12953559197)) (node (lf 1008927827197264028) (lf 7969930263337716285448) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3514795) (lf 8781442900588476366880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 119857236639755) (lf 107764488405060) (lf 1597603)) (node (lf 1351717) (lf 8486367050803601473564) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1035951066443415638) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973564586) (lf 8191029990041315360788) (lf 15973564586) (lf 15973564586))) (node (node (lf 81605370723245044590002182) (lf 17047175179) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 837769598329077812) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 118761215164496) (lf 44535388872717) (lf 44535388872717)) (node (lf 3449251) (lf 6272586621870053474326) (lf 3449251) (lf 3449251))) (node (node (lf 98966516703364) (lf 1080990361923141643) (lf 98966516703364) (lf 98966516703364)) (node (lf 846777897163571364) (lf 1144037462734798900) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8855446076609772716176) (lf 7305658325498614562824) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3506485) (lf 6493974574551758274586) (lf 3506485) (lf 3506485))) (node (node (lf 121506840682645) (lf 109956800512024) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200551866543) (lf 1008911876090413120) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018337) (lf 7305577262904345001996) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457393) (lf 7969885240535582031904) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074183301) (lf 1035922481355735084) (lf 7674737351848366751806) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1080949679992766492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 82472499068936) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 828750302298767380) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 139650862153735) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1026922981702271028) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 6124985639985762959368) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260687) (lf 7969732112650693017622) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 1008892084880637976) (lf 18143619768329) (lf 18143619768329)) (node (lf 135801968320663) (lf 119858981929014) (lf 135801968320663) (lf 135801968320663)) (node (lf 1540279456911376406) (lf 792708308187611144) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3211591) (lf 7010528444612839030810) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 125351037141016) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 1144026468960534600) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709622460577) (lf 7010456379322219577356) (lf 123709622460577) (lf 123709622460577)) (node (lf 98965106622488) (lf 972867686445547556) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 9740205143287027277830) (lf 98965375336500) (lf 8191327254005001420868) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 7527082324569524437036) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852041) (lf 12349243412) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 7674611227969055965204) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 1035940071326973963) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 981894682009731124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040730831) (lf 828744803935240200) (lf 16040730831) (lf 16040730831)) (node (lf 3293467) (lf 936849887629803542) (lf 3293467) (lf 3293467))) (node (node (lf 102815008792731) (lf 918833285130780696) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 119860190724168) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 855758702970912776) (lf 121510733373595) (lf 121510733373595)) (node (lf 3342673) (lf 7453376403172240179226) (lf 3342673) (lf 3342673))) (node (node (lf 1318945) (lf 1035951066443415576) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1144040762611908680) (lf 5033746499) (lf 5033746499)) (node (lf 195720049893444) (lf 7969741114352389636108) (lf 195720049893444) (lf 195720049893444)) (node (lf 14630838296) (lf 909818391173873702) (lf 14630838296) (lf 14630838296))))) (node (node (node (node (lf 1204357) (lf 819740903416971292) (lf 7969849220534656024624) (lf 1204357)) (node (lf 1008911880453062800) (lf 8412526031313100505116) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 112713432342661) (lf 17047437396) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454243941) (lf 8191327223218675843084) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 1035927979182309430) (lf 999917871512141912) (lf 95118293082253)) (node (lf 26941055131661) (lf 119858310840364) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 108863462883376) (lf 120410282221763) (lf 120410282221763)) (node (lf 140204243271870) (lf 7674737328758622568468) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46732801122323) (lf 126458467762187) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 1026919677798563892) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 7010483398720960593928) (lf 132506252353741) (lf 132506252353741)) (node (lf 3309867) (lf 8781541974282720559126) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 125356808634392) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7084401006900703232156) (lf 900825484362317888) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025195727) (lf 972852293282758664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457381) (lf 909828290536620064) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 1026906483658555403) (lf 108864000032838) (lf 1409359877)) (node (lf 11611185315) (lf 900805693153017884) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 139654083772502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503521126143398363182) (lf 6272586620770541846548) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433745) (lf 918839886428602432) (lf 1433745) (lf 1433745)) (node (lf 103915460010125) (lf 981884786404933684) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 5682227753418909384712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3211529) (lf 7969687076654419230742) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 139653412905062) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163456660) (lf 8855473082258443518004) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48933972254741) (lf 8191102041038283653128) (lf 48933972254741) (lf 48933972254741)) (node (lf 3424567) (lf 7305631313796454940698) (lf 3424567) (lf 3424567))) (node (node (lf 6936696433977169445004) (lf 1026930672914726936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9371810785588751548590) (lf 139650862334016) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1585320401457315872) (lf 666609717644263436) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3187075) (lf 8191327234213792120864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 102266662084660) (lf 936853183077679166) (lf 73735)) (node (lf 10846928735012479320070) (lf 1008926173768187932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 82472767504396) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792662138960) (lf 7453205263087864905748) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5435957261) (lf 109960491597896) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 7379562419573154644020) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 7231790284410349322248) (lf 5436465227) (lf 5436465227)) (node (lf 3211543) (lf 7231871356900223533078) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233365) (lf 139648445939736) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288719541) (lf 119858981945398) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 909828288926007304) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408201) (lf 8191120065332397817882) (lf 3408201) (lf 3408201))) (node (node (lf 6375858207) (lf 14630436888) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 1026930672914825288) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976446263456) (lf 7969687071156861091852) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 105562176487448) (lf 999900283486847014) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 1138699) (lf 1008905281637974068) (lf 7969903275824812474438) (lf 1138699)) (node (lf 101166882275492) (lf 1144013272941756460) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455614661) (lf 87970996813846) (lf 114912455614661) (lf 114912455614661)) (node (lf 135255098540210) (lf 792714905257377812) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7674638256168252833928) (lf 14630420491) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 7453160220494521352200) (lf 14966972615) (lf 14966972615)) (node (lf 3490077) (lf 1071957876451164182) (lf 3490077) (lf 3490077))) (node (node (lf 120409073885339) (lf 1008905279020367896) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 112162668970060) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 7969876220142187741192) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473749) (lf 909811794104107034) (lf 3473749) (lf 3473749))) (node (node (lf 53330676293661) (lf 1080989262411497496) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 119860458340428) (lf 15235326147) (lf 15235326147)) (node (lf 15369781444) (lf 8191120057635816423436) (lf 15369781444) (lf 15369781444)) (node (lf 123154631229464) (lf 8191327237512327004198) (lf 123154631229464) (lf 123154631229464))))) (node (node (node (node (lf 1204359) (lf 900805696709787676) (lf 891809490222497840) (lf 1204359)) (node (lf 11208532131) (lf 819740899725983772) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 139653278367828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1621357445551800392) (lf 6051207677487115059220) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112710479093893) (lf 105565599039499) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 139649520156716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13893198019) (lf 108864805060676) (lf 13893198019) (lf 13893198019)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 1035951066443415563) (lf 46732801187861) (lf 46732801187861)) (node (lf 20669964308) (lf 1008926175378800692) (lf 20669964308) (lf 20669964308)) (node (lf 123709085524113) (lf 8191075019440519381000) (lf 123709085524113) (lf 123709085524113)) (node (lf 3506477) (lf 8191327228716233981974) (lf 3506477) (lf 3506477))) (node (node (lf 88521223397525) (lf 900825483422728216) (lf 88521223397525) (lf 88521223397525)) (node (lf 1432179870104141854) (lf 1144026468423663680) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 140202699612319) (lf 5534689831825006821388) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178857) (lf 101165808025632) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483134469) (lf 139648445939723) (lf 111063023288394) (lf 2483134469)) (node (lf 125906229436579) (lf 8855337961075482624028) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 139653279334500) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194287) (lf 7305604288900155785236) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695883) (lf 105562176667712) (lf 1695883) (lf 1695883)) (node (lf 846771849111306380) (lf 8855256909476329340980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849541) (lf 7305541231908302716936) (lf 121509793849541) (lf 121509793849541)) (node (lf 3326217) (lf 828750302432985110) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 819740897712504856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 170428463505446) (lf 102266795884598) (lf 170428463505446) (lf 170428463505446)) (node (lf 186922681532436) (lf 7453250292487068925960) (lf 186922681532436) (lf 186922681532436)) (node (lf 3375425) (lf 720660609754202138) (lf 3375425) (lf 3375425))) (node (node (lf 8117414155484147122316) (lf 112155823800344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9371806279240076607646) (lf 1080983770222166080) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025212113) (lf 828744804203675660) (lf 123710025212113) (lf 123710025212113)) (node (lf 9059893259) (lf 828755800930730020) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1122439) (lf 900818890580885556) (lf 7674737355146901635140) (lf 1122439)) (node (lf 15503515811) (lf 1144037461124186140) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 107761535320076) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507191877809) (lf 828752501322055700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 139651399090183) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8265006135112823734324) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 7969660047360073564168) (lf 6375989323) (lf 6375989323)) (node (lf 3326231) (lf 747680008495218710) (lf 3326231) (lf 3326231))) (node (node (lf 10330573011789929414664) (lf 918828887084204056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1515703) (lf 1035947773277290550) (lf 1515703) (lf 1515703)) (node (lf 53332287332425) (lf 101164197412872) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195211) (lf 882806692369694746) (lf 3195211) (lf 3195211))) (node (node (lf 14966595743) (lf 131948912230424) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305118384) (lf 119860189904968) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789635) (lf 828750301761896460) (lf 15369789635) (lf 15369789635)) (node (lf 109960491499544) (lf 7969876236634862157862) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 614411) (lf 1080962874132037643) (lf 8191291226307494019142) (lf 614411)) (node (lf 101166882259080) (lf 900822191598796844) (lf 101166882259080) (lf 101166882259080)) (node (lf 119311039013061) (lf 114359276273686) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114783975) (lf 936849887495585812) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 17046757460) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 8265060178308352278580) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 675614717875765256) (lf 1712209) (lf 1712209)) (node (lf 3277089) (lf 855766399552307222) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 139650056749080) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 123157785346132) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 990912328639266970) (lf 7674737322161552801800) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408215) (lf 7231862355198526914592) (lf 3408215) (lf 3408215))) (node (node (lf 87046200935750735069642768) (lf 139654083772440) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 1144037464345411660) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 909828289194442764) (lf 1892455) (lf 1892455)) (node (lf 126453166161944) (lf 828759099868315690) (lf 126453166161944) (lf 126453166161944)))))))
set_option maxRecDepth 524288 in
private def p25142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c036406980ae01a2035c05700d5095e02d825682cf01ec0b3416b80f605aa21ac05d0869023e03c808e88670174219443980ba10e221bc05d086d05a603d816884b7016c12d425d80b6097209cc059027104ee02c813a826f016409b449180fe1242048c07901211e7628284b0850f01f4143449380fe124a3c0c7b50f011d663da87588e6f1ed439b47958f6a1e5238cc7bb0e311a963d986a48f1f1ecc3d1475d8f6e451234ec7b70d391d2e3db875c8e931d2c3a447318e961cc2390c74b0e411be63a586f88dcb1d2c372478d8f1e1e323bcc78f0ef11db63c7876c8eb71e3c3ad46f78f1e1bda3cbc7b10f391dae3d8876a8f0b1ec43cb473d8e7a1ea23c1c73d0f491c0e39e87848e031e0c38146ff8f4e1bfa350c7b90d411aa63dc870080231aa400846a58d4a0042350c6a100211a7634e801083fb036402b81fca223016c888512181fe01648904165838a0592876c08521d9439e04290e6894b021c25240ad810202b2054c081015109960318264852302141484225810a0892221c0650885051e030814680eb017c03a40a78102029a052c081014902ae04080aa828301840a041838106060a0c0c083030111160328444888f019422351698cf61a1a868c3f921a1430e02390c2a143018c85041fd83fa01a2385c0610e15059603d80fd031605928b3c5e700611c8e080814380c2050a38ec7b10e3906e606d8722828b01840a241b783721a3c0db4de79bce06340c58db09bcf379c0c78e56a2cb01840ed8144a267073c02d833b2265458e2e7821088930194224516183be16a28afd0dd0b51457631d869a8e771e0c39d515b8cda1a623b3c73d0ecd1b9e3db86e6807f01e406a829b007e023a8acc0fb029204da8abc02d084942be0ed80cc8d971b2c14346cf808e42ba12cc05b04b102be36780aea2ab03d427680cca2a70bdc06651518e9a1ad28a7c6e90e9d449689280aea2230b24888514d8e9e1d7e3dc875ea25302bc8948138827b073c03d813ca2970cec36e413d81fe0cec09e51498d721c52353c0db09c6181435346d38da602ba364c0af0d921edc35a806ca28f015c0a781388d4f117c02b86a6a28b1b240575113a2260962897c04f2199446602b911880df015c0375119807201a2386c14f01b20b1436e42f187860bc236ec0570dba1e0c38682570016000c88c46dd80ae1af436e912ea24b449412e47178f061c5a8a1c2d90cc107f689f81fca2831ae4362513381fe04da141c07d05051dbe04080e7056644ca355c6ab0edd1b4636880ae8ee71eec3b9510d89de0332356c0e30d591c4e05a80bb221904fe03081e7068e04fa142c2850d9702bc36587128e231edc38847098f661c2289fc6fd0d731ecc35c472380b61c8a09ec059015e44a409e513d81e6173c10a513b81920efa89cc04321b11c8e01b80688d871ee436142ef8e460bba899c04b01491c1e03e805b043a44cc1428707224f1ee43895125a24e1c223a8c20907cd1c1602d91328d5b020402080a48d5702bc35686d28d3f1c14386869f0d561ad43aa91248d9b1b3405746a7815e1b24366869f0d4e1ad43a89125a24a01b289bc7b30ea144d638687830ea944ce10e8258a2630fbc2a48438a25f01a40008136a25b021c27480cca25744a405746d98f661b62894c6d9224f1ecc36647258d561c92892c00508691b563db86d48d470164351512380b200e406c814f221f01a4057910f0d691bb63d386eca243073409b511f8f6e1c12374c7b90dd1447627985aa8e9b1edc3a646cb8f721b2a88dc6ed0f4e1d8a0c2c08303091a8e07f80af0d961a8c37481668e17040409f46db8db61e9c3855119826e01a488bc6d50f6e1ad288ac6ab0e19444e38680af0d561b420c3c083030d444610e8256830f04240c34723815e1c8c887c7b70d91443602480a48f5f02dc1df46b18d621eba1dcc083030d0ede1dc80c7076d442e3208696a213089c11486769e2f3c5c76c86031e29441e33c910586ce1a22394c7bb0e51440e06585a8a20316dc359c78d0d661d1c1e347bd83f20f1a39fc3410e7e1cce3de8732a1ff1dcc3dd87888e5707dc1e346af8e560f1c3578742a1fb04d41a050fb8de61dd63da8774a1f319e434b46e38d661b8a87bc54b21eb1dc43bec7bd0ef943ce37990f18f6a1caa877c55b026a1532876c2dd052114be2c2849b0999149629280b90a5d43ae2aa8538a1d3005c016841ea1cf08841558290a16f0fe485b50e587160cba871d0e31b1e115c6c050e3a1b6364c22d8d7ea1c30e1c1bf50df871a1a4286ec0b90192083a86dc46d08aa3612220c0650881436602f80eb00e9435e3d386daa1ab0e14184832ea1a702fc0628030a1a301942788440a19f19e42d050cd86560492865c0650d0e19ec22450c98cc219a416c90c789f60332862c58909a1430e075805f090601d2860c32b025d42fe0808126842f02cc06082128423085c05a8210a17b159c34650bb8cf21a2a85cc2d90c9942de04384f1094942d62e68690a16716fc34850b1849217f2126c08707e609322d2c4eb00ca11dc1f884428b43169406485a0a15f017c077848100e9093625d84e9094908fe126823f006142b62c690ab872a1a42854c38f214f16343484225844a0a423c9c7bb0f2542962c48690a1470ba432e50a1844a0b6c132509f85d20a7284ec42f08e9) (q (ReplayFast.packedGroup 6 0x7140fe52638cf61a22930c1351de537762c48ddca4bf08cc190525d8a26176292dc40d0bdd49663bc8538a4af16342685255881a14e2929c3010cd138e631c86629b53393c71c818d1b51369e2c18da69c6f046418f4ddd810e020428b84d09b4f021c04185990af921a60428e3710d206340c78e4a90d338dc04080851b4e062c6ee4827904e21a43e8811f0fcd21a608d811910d1209e3e48815023a209a6cfce1b1b3e063470e52518aae14ea927c1350aae046c2a690f50a75475629d91a9863e1cc43bd4f338102009400a8083025606da71bc081010a020c6e58f2d032238da728c0351bc313748ea4dcf810e02148d44dab9b9e36ac728818f1bc1373e6e78f328f771eec1a0524d804a02ec0a34dcf9c7606446e74dab831606346d54de9831e37a2925c04d01514926115822d0ced491e8fb8395014d491626e83ef0872490e8a684928d3b016c10c869ca48313841f78607087148fe07f91289b2301fc26f875c83af0b3c0eb86cc8b6716bc2d98d90a47b012407382a9015148ee0f18375030148e6078923783ba033291ac0f12467077c06652319cfe119473c522f89f2111a916c2d3054a0884148522b808a01d2914d0991ff2181c8425227a43e0334041837e9b5b12ac2548daca39f473c2195225809e04aa911c60b04c9469e0e691a6a4430b5c1da51a5a2461b128d1c0d1006a468c2e385270312469290fc08505ba03322e0c5c10366084a90ec10f077144a602c9128a4370874141421b84360a6414142c38586086c14a8282a43307840848146884f13c4213512b838e44ac09d521783c60dd416e83b4a42b0dd4876521381ce02a2908d0f10e85483e0d78690a41b163405181c0a4170b5c1df52098aa614ea903c7930be148161b3868ca407090419752018cfa1a22097c103030104a60978017025147fe20a85f6a3fb0b741de51fb85be439a8fcc0e90a55109e1fc8442883b107400d8426a3ef03a405451f587e6107a8f9c6870cd617e28f8c77b23df1cc418e51ed86120dfa8f5c7930bdd47a63b98538a3cf05dc0df43f58ce217e42fb805307ea107a8f2c38b0d2124d61c58330896b12d449a50e1851643828f1c5dd0c5523362c288cca3bb161c8ee51e18f1216d28eec1770af547662f08030a22b0c041f3492f83f216ea2efc5e10bbe00c248fc4ff0b75245e336857891570e1c348487d840e080c066429f85d20a7a25ac4b5123e21f448b8599125e15e433686710d3218c43488369115524be25a891f0b3219e434c86950c4e24ba641c11f033524be03d807d190622ac493c36b0d21233624d857890fb160c48b485187320f1a37ac28b0c5912d625a892f119a22ac348807900fa44541c383850dea214443e871d054208bc1198927190f17742fc492f915612d4477c3830d2120f61458378896b12d48ee883c896b321c46681990dea1dac48b807f00f2161447791d9096a24bc27f91df8c761982643c67900f601fc45583a50d32245c2b6856b190d47762c38916a3b301fc03c91d8a3b70be41ef51d98a0a12d20ccc07b00f2066288ac07b00f20e2441e819983ee06623aac4ed0a460332004c05b0eaa44dc88a86cd001209628ebc07f09c21d727b4c08101ca033277ec5850afd3ae61f8847908813ace02680a6839f073c0e68efc839f073c75981d51ed1073e0e981cf03ae3ae28d1c0f323453bf60e881cf1df947561f7845f22a310d48a8806ca3a7178c315439d858e0f0c368873b073947462c581c0a39f4544035501988a6117480c518f83c204240c0408f811e463c0ff51cd83a60cec09b51cb820607640cf8180a39306040c281110af1471e0ee8214a2cf460c32651118bd2459a38ac4ed0b510a1e10e82c9050e1c54384833b2221471616b8304a387077410651c187fa0fec33b51bf87260cba899c58909991b6e19d91330db6095a8dec33b01f6444436d813687b70f6c34851bb836646e60d88690a36f13ac22151858cd61a2212dd18504b546d6183832ea3671ad426d875ca36301840f380cca35f0f5c34851ad83d2051a8d5c5dd0bed46a631d862ea34f03fc0b3519f87760ef41c4919e8d970b2410e807d00b61b2a857c061215d46962538090a347171c10951a183d60ed28cfc30f06fd46761d180cca3370b5c0f59154a18f07ac8635199824e04bc082832ea32f19348cac5e30c61464e31e80cca32307fc048918f8d861bea8c6d0db084507f601a818d03f9460627d9180a31713dc22450c785ca431a8c4c4f7088d461e2ee8630a30b44d421b51838bc6184a89fd13f03fd46063499176a2ff0ce41da517d89d611028bdc31d0e521d041e2517987e211028bbc2e50c9945d60908239006145ce0f585a2a2db45b41da517187e211228a4d149050545be0f38144a2db0b9434a516b89d61122385c1e70e15456628e8668a28f145433451458d260b941de51318056042c198824ea24b0b9406647b981fe07143dc86c0a2471ae4034512181d2131c0545117a22e01a2889c5890425436e1fb83f50ced4306034911722411eee39987268f731b9c0b3425d84ba44d421a46a383a21a8a3dbc05b22251ed602d91248d4f0b14353469f80ba1a7a3d9c1c722450bc616382f0827b0b3c09e47b189be44c23d4c1c722b11e9e0e391468e1b071c386470785921c1a3d2c46f21b51e8e02790c080db) (ReplayFast.packedGroup 6 0x157446d4f1f8fe61f742ac87e88d1703140608ffc80df1a2c1b3806f00c63fa47fb80611e3e426c906868b0186030405982151f6e053c1af87d30676498482c4fe980de426c7f49053241a018406080b3042a3b1c0ad87f30aa61f8a829c3670d153fa634583672136151c037920d02a61a2c1af80650182018c7f480c30fa60cec8299261a52e0ef2906c06500c2017c6ca8cfd0a8e360a877c0c10166017c0fc82151a3d426e4888679211701bc343468b80de422c030806500c6411481a8ef31fae151c345867b121642563029048a1170314060908a9ff7031406080611ff642540a9908b1de5425606280c1208a422e3458ffd8cf216a27fdc0c50182017c34586790b52357278dce2f1e36334c030805f1f0f05246774f1b80c238bc02f8d149cb7007c0098127072604aa717ce2f029e05547134e2f9c9e052c75f4cd590f64b1441d48cb82963bba45cc14f1f3907c606080b3042a0e3c107406f83e201bc06280c1016616a445c8cd511960d9c10a4cd5818203142d4801f002638bc095836306b23352717c06100be38bc67e814919c138be0308e5b02aa38ba66ac0c1018a16a473580c300c2007c00983bd0a96335472d81551dba38ba66ac06100be33f419d8d6c9197018402f8d1f1cb63b1a45cccd503e2030403780c50b5239ac032806300be48049318f1b1172232c32f827c9e37030406285a900c23e1a66ac1f1018201bc06285a900c2335478d920124c63e1e44a926112153c6e03780c1018a16a40f8805f0166018400f80131f0e33f478d852b06ce085476381551c5e3fce09392c502553e1e03780c1018a16a40f8805f003e004c72d8f8706ba0d8c44d812b026a3384479811d10d53e1e06080c50b5202cc02f801f0026085468f81491dba338272dc0c10166007c009814b029e0d9c10a8e5b1dbb0d940954e6b818202cc031806100be007c0098d371dba052c0a78fd71cd63e1c09583630429335606280c300ca018c2ff864d11963fec7f486011ff9232e46590890c06422a465c6050c0e426a45cc06500c6425483f86051fe51e06032903483e3201c037c0c1016619e495a8365220a08540f8806f0fe61f5c0fb87810f891e2e1ca920c8f03007c009812b0faa0e243f785b98b0e05dc0dd406f83e201bc95a835f0cf244141b2855100ca018c02f801f0026152c3c081f910ee22e409592bf0f1616e408e92cf19c21a4c30a48b980c6018402f8ce9026a241a3c0c679256a44140f8806f06ca018c02f801f002621643c088cb02564afc963878b80ca017c00f801302564afc08e8cd90c0a338a3c0d2b506ca19e4882885906be07c42a5806f00ca018c02f801f0026185409592bf023a338466786930b73018402f801f002604ac95f811d19920cec66a454b912207e444341f180de03040598679256a441410a835f06ca154402f8d1f03e2017c0328d1b1a42018c688860500c2339c3e987fd067618543498d1680df4ad433c910506ca1544031805f00de16e43f987d70a961f3a2dcc551256a0d9433c910506be01bc0f8c1f10b711a76394831e8b73018c02f886511f222e42a5c5b90f121e443948749063a0f3411782e704f107c600f801302560304059821503e20e6e08e8c6883e321ac43b88530b72045e95990ee80df4b4400f8013256a0d940958679220a0d7c2a8806500c64afc03792cf0c861852037c0d900aa4b5c3f987bf0fae1f4c3e787e900de07c435a85b50f121e2c39487730e6e1e0418f831d0a72152c01b811707d610c434e839b0eb94b5e032806300c2053c0aa8e2125ab38a43028e30a5a7236c3ee81f911654b462258568a59f24743fe88cb10f623f40fc811d0b720c7c878878aa59b241c0fc88bea597019403186410c294b2695c8422a58f047466752c58726429a961c38307c54a6641192989147228c42b811d0fa94b062c3869086ab018c03083ad061e0d5295fc7e311f207e445c50f58a9a43d429c52bd8ffa1f7421787e8a577018c030830706a50e6e1cd833ea573019403192b78bb6184a95ac6790d11478694191e0a5671df43c352b1a55e43d487752af823a4822035c6bb0ea61164219800500d500261628008a55b1a7c12c52ab870e0dea954c21905a20962020c04101c601d2221c4f908854a9e26092a587e61292951c0fd031e059a950c57307711cf605280a90e0f0e248534637880219da175c60700fe08743db82590e0e1c3c175873d0c6d4a7e0d2812ea53b14ec3ba8742a5374a6c94e8951023a292a94ec119023e273a94dc979142e046c58552998f8a1f8c08f87ce90474a64408811d10454a6608d811910c943ee04690faa52f19e434352958c824a4e33f8694a2d712248b5848ca523102c947c53d251b1dec945c73106414a262c585d4a50f1a041d38698a50b4a143c285f0a50b1cb4190521f83ba487a941c61d081647aa8fdc5dd230e47ec31552818936134a93fc5db0bed12c630c85ef096249f63b68798a3eb17e42fb805323e949ee1ca80a3057949e62088419006143ee0ce90fb0a7d455e00b9156a4ef01340565195810e02148ca47958f2a1eb28f7d1ef0f3549d60438085230d49ce1b386890cf222c2938c7710efa1532937c08701024312936c087010a19ac318526b82364942885c67f221549a614d8df0a4cf06bc1ed5265810e020c2c3857c83fb))) (q (ReplayFast.packedGroup 6 0x34c03c806119f6071c061802105ce0b143319261052e3504148836f071218e4685818d10754986327805524c20bba966c0b30026491c34852cb9b024b1e6bb84511b2d374e05980131ba54afe84a854aa47f0c147e4c39502493c26032805f1e113e96031806100be116c67f8d391a4236346878547058a071c03f84dd247d3c266a78d4908b635326f2c06500be36546c1845b1b3532ce12c854b0896019402f8023002632cc6f285c31b06366c2288fa51af13796659854b00be37947848d9b0a963f2412c5261885a211a784c44b00be008c009845708a23e946ba4de59966152c225806500be008c0098d7f1bca118c7d28d7086ab1a041aa4de59966017c0328d84996709642a587531966114c2358465080a01946f285c3211137960328061003e004c6f2907f1e1e171409581271f5a0cac0c480d9029e071c7848fc4a0d7117c821506388e240da659c54b04b21d4c6598fc98b7a396a7d4c47120c9396e72d86909967112c011801319663f2422c8fa520d6173c7d44fc980ca008c0098fa520c532ce659806500c2007c00980d924c240d478981c70256049c19581891e123f22930c44b08be41d47f9c02300263e9684a841e9e1344fc88c4cb38896008c00f801319663fcc20f4cb380ca0184784845920c63c0c2e28cb29e133c248358f050b8a053c7d24f098b86173c784814f1f513ede6af84511aa53aa623590848f871f0c237847121091f0e83e84732101152e032805f0a9633643e18e971d3711c474e47c38a96017c0328cd91d363a742398e990c2b170c12c454b8ea6112c06280b300c601842a5845908a6117c22e8ea71d4a3a4c7368e311d52170c3e1852d0a4e12ec26384c51d4236dc26e8615006a034448e86071d573aac32f86911cee0b147db4cb9831a32e22a5c05f19c2096402f80611992498466692bb0a96337a95dc15124e3151c3f452618b8a171c8a8ccdf08aa33722a5c5c30a9633723a9c5ad04b1001e3a9913721ae1b340038138a29b11446ba512b8bb617e287ac0c50166425429350ef80be09e284ac01f00263fca823c07f0f65400e167914a9ff7149c0f884c50d213fa60f886909f6f3edc0f88e5c9f6f015496b81c7221d185606280c110a616a2308c6150cd618427d1c0c10166085279bc45f1d053b2e0328ec39d8611cc22e90369d8f3bac0a78f929d8740cc22f90469d773aec760c46b08a640da75dd02508be40ba6f2d03108a640a26e9c1b50149347e060801f0026069494f83850259345e8018297202532e601a91a5012132de65b8f37031e379265bc1910316374a659c14f1f45314624d862a91b30cec167912a912b017c0328c50911f0f4c10a48538cfe4b2a400d14d09211ff61f784908f9f030c06083cf07791e063c08ccd1966063466547818f0232e40c78d008f0306440c58cb68beb08cc2fa469f818202cc10a8f1a8d17019402f8d5508ae357a2a5c06500be338c22b8cd887370d7c900425984b21f3c34581350736052c0a780c10f0202cc10a8ffb0aa201bc27f806500be007c0098569090e101434f854b1002223a34fc01f00262004448468b87361f3c12c814b029e1ff47fd855100de13fc032805f11b2241c24388f3080a152e2db90ff0a8109661cd87fd01821e0405987cf042a3fec2a8806f09fe019402f825925a6055424392bf080a4b34938853c84b3037406280c100ca018c0308ec71d923b0c75d85a909b2181434f80030a960962001c00f000645422a5c2d1059e3b2c3498ec087370e6c030805f189d0e6e3fe80c10f0202cc3e782151ff6154403784ff00ca018c02f839b067204d446c88bf120e4b3424390ef1a42344468d84050d16181419d88951f6e345a1cdc0c10f0202cc3e7821500be007c009854b1a3e1a2c344836506be214c447812b0735152e060878101661f3c10a801f0026152c400d05302560d7c78d47fd81821e0405987cf042a01bc930868b0d1220043fe92cd1cd604d41af854a9cd70194030805f19fe115c67a480180ca018423884591e2a053c7d847fd80ca017c69084571a351f3e3fe806f0f9e13fc8ef88008ffb01bc3e78fe924c11f3e3e787e3a56a201a3e7cffb0d0a1e042a8806f09fe031406080b300ca018c02f801f00261fcc10a87d70fba121c3f184050a721dec3b987490e621e242db81f70f8a0d943e7812b100e0c74117827905ce0f141cc86990faa168c2dcc3890b711e061b38e6b0d1219ec34587fd0f02018c84a8fd6a137019484d845908ca3a2a84dc06500be33642268cd69e37018402f8f1a9cd701bc27f806500be4acc84d8487080a0d9c7fd85510d1219ec34587811cd6425444ac89511fa242c09a90f4a56719f41ae8688a137426c1b392b2a4c3019402f9261211211c46c152b380de017c344868b0f02498622c84571b35426e445920d00c244141b3868b1de53fee84d806f1ff64984032805f1b2a116484152618d161a1a845c06500c21164788814f1f5d20063f9850710013fee03784ff2116426c06080b300c21f747fd836706be0854969888b1d8a483609a88d8a13701bc27f8f1f2117019402f848aa0a719f41ac92ba91b7236c2a9855f11b1236e46d8555120d3ff68f785f09fef019402f8d990c0e3602037c06f0d16422a7f4c0c5018216a27dbd1450c293c7e78f8fb7120e159446c4fb78ab6) (q (ReplayFast.packedGroup 6 0x16be22590f503590f5e06c8cb8835b002400380650d5206b414d845507ae16bc83e8faf211616c43f945af8896019403088db08de3c3c2a288f28537030405981af041d06b600f80130b16049a004c2eb00c200243e0845f08ba3c8400385af001216fc14d87c108be117448585911d4e40840d68753216a053c7dc490b80c63fe23e0c00900ca01843e0884f9e2211cc78a47cfa03a11cc80f47c1800e16bc00485bf0536164403287c102a6053c74c8faf035a42d23e0c009000e16bc2df829b0b221f042a287e88f8301943e78e988ea7138c02a81d50a921f04195c0db058a1d7489486b5000201a214dc753089603140598527094e018c030805f00aa007c009829b08be139475390211ff23c8425d84c701b60b140ea908f1c32364401a82790d820244195818902490a6e3a9844b018a02cc29384a70a5a193c032806300c2015400f80131d3240747888fe70a96036c0ea82c50976131c83b8e0f00fe137c6c8803505de1b04048829b031243347e3475388963c7a2dfcecb0013019402f85bf0b5e001c22587531e3e112c06280b30a4e0194031806100be01546a68d8119f634d427181d51b2e11443028d770976131c6c48cc30f6203540044753800e16443a987cf835a1a423dbc45b08ce35c20d6c1ad0ba51d4e032805f0ea51b2e34883d90ba516be032805f0b5e1b2c3a9ccd919be116c67146cb8b5e1b2c22f845d1d4d1b2e0328e9908e63a72354c0650d521b2c74c846f1d2d1b2e22e84591d451aa6032805f22a233622d7c0070d220bac03285af1d86164422580c501660194031806104de06b42e9852d0a4e197c30886a908be11747fc8f2121321524303890a8d53019403180610a9612ec36584731f8e3ebc7888fe7210e1aa483b46cb80ca018c030908d1f963fac78a8fb120f21aa627382d1208d16be2c8844b018a02cc032806100be1aa40d685d30a5a197c3658d8119ea346c2a285af120d1b2e03180650c22018402f86cb19f634d47fb854912151b2e02f854308b6241c2d78d208d53019402f85bf9aaa356c22d8d5e88ab019402f887b08a916ce8a091188a97152c830847320c9152e2348ea889cb114c22f845d20e10f5e2c8806500c2017c68d8d810b6633d42a2890685d7019402f82eb0f4a0f5c4278d7e87af116c22e8d9285d70bac365884e85d7019402f90e31b2d001e22587530a96096465980070d521164229845f08ba1394175909308961164229845d09ca117c0328691125a3b0c06180c10166018c03083d704de3f3c7dc8ff91e4200e406c814f038e01a435a86bb223e1bfc0ff85bf060a197c84c8607255116fe1c382b5253e38640c68f7c89cb08c483785bf20d10bae00386a908ba11642a5825919661a441759041035a1762175c54b04b232cc00386a90d22117422980c30182018c030892d0ba60bac7d3902b1e0e3f7c80c80d9029e071c38682c522960ce482687cf079e0ed4349836b06d241cc7b6900509ca181c03d821d0f6d0bae2a582591966001c354845d0d2224b42e9845f01860304032806300c23b0c7dc8ff91e42408406c814f038e1c34162914b0672416c3e783cf076a16643498369049a4264807908f09ca0baa496c5c7035a411243dc45d0d97117c22c90928d5332cc00380650f860964659800710f60304032806300c216fc2e386cb20663c447f38faf01b2053c0e390850d221aa480e82c50e1a452c19c9051079e45143318611210e180c329892c8d5301941eb826f1f8e00e403280631fce030c05980690d6a1adc88f86a91a520c1432f90870c064aa2694c21905260a9c11a90090c321c1616487048d9732cc00380651d86001c239846904b2152c659887b0b8e16fc03280611f623c5483280d9038e34a43488d9920aa1f3c3658599049a41e26ccc06100ca3c540e3814f01b2018c6a2d0031fd51b2e03180651fd6030c06083cf076a45141b4908d201613843654d2980c2019478a81c7029e03640318feb018602cc00f801306721c3480f8d290d220ca41eb923e9a5301940308f1500c63fac32f908d05a21b7243dc065210611cc844484f80ca1f0a37dc1d32295001e659806500be001c8718d8500ca017c22ad0e31b2e019402f90e308aa364a0d6c01f00260ca40d681248463008c0098589083d001e12c8cb31bca0194030805f0b8e001c6aa8cef1ab64aec68a400784b2152c6598de50b8e16fc3a9806500c2017c95f8231000e116c67a8d1b259a054437d8cbe908f0e1c0c046fb80be019485983290b8e346c00f80130df634240d281248df7034c02f806500c233d40e3818d03fe1bec37491a69053018c87740078b7e001c02f92cd198d001e031805f1a7208c4032805f1b0a112c05980c50a5242cc03c85c700c2017c02a8cff1a42151c0a881c701a620a432f8d9d05a2139430380069053017c2e38d2101a6018467f81510a8e198c6a78829109e351414b8846909f030c010829106de189c7d2482980be171c690806119fe151c0608387072a4a7c687818d105120ee6c2844f1af5001e8948007001a10e2118c05f0b7e02cc22580c50a524b346618d970b7e1a44194801f00263f24031805f1a6a01946c086050b7e1a442e38d1d01a601e40308cfb038e20ec784865f0c223664137884f10f60b442728d2904621eda41dc06300be34d40328d810c0a) (ReplayFast.packedGroup 6 0x336c27081651d69138606c803700ca071c3c5818b19090ee644a806507760ee470684711c21132606180c106d60ed21dcc00703220eec1dc81c7112a055406c803701820194031801f07da336c7f284c903020dbc1b59007209e0b248a544c980c601947f281c702aa036406180c100420e241ca838f0522401c164914b0dba45fc82743ed838e03643c543b9800e01940308eed1e1e370466d83b887770304059801f002606a442380a48773030c0328061004206444198389072a0a444248ee1052e0a64771826f1d990b3606180c100ca018400f8021059a071c0e281c903963bb475a8ef91e260fb41dc83cf06d615d41dd81810d260e54148862e87db0b340e3806100ca072c7898895000e42cc030806502aa036401b844b018a02cc29384a71e2a11ac7818069098e1adc6e086c318a50b3644a8007006e112c06280c10166019400f83ed0a4e129c16684c90d2216342c284c5030632dc270846b0f721b146298e108f73055406c80372245138603280611c0e3c0c7b587b918a5132606280b30896149c264869085a3469462942cd859a112c06280b307da149c2538895000e055406c803700ca01a435b86c318a63182166c0c50166112c1f6852d0a4e2254003815501b200dc03280c30026008426384bd00d21ad435b82cd056e1cf41488c9f006e0194031806100aa11ac7f58f1520f2402c07d8cb8859b036403280c301660154009802110520bf432f873d05220b3416884e123ae4174235907889c3419c235908c85a30b44164900c859b019403180611db23f8c7e88fbd1fda01fc16684e10f650fb644a800702aa036401b83ed22461bf21f6c5ad112a001c0aa80d9018201940318061003e07fc0c4819107da37b465b8dc1030233741b5836f1c0a46f46f94cdd8182062400f8065000e22541f68cb7030632ce2c1869087db06240598013014e162426384bd0d2202cc0c48013014a062c0aa80d9006e0304032806300c2015400f82af056e0e1c0c08f6f1e823d447b58f471d6a0fb488c80fb19661ada66dc5b104b1333e16280ae99730fb46594c538322314a659c07d043a1a82629c0d3012116562ca86d28013030400f81a106d60602003c44b0012001c2b4490380ca017c46d43d7921635ec2268d92835b01e416280d50da5001e00381ad00ca017c1eb88db9f6e35521ebc007035a0024032805f12060f5c72d8cd887af06b4003805f07ae335c22888da9207007c00985c90b16049c481492d80c2017c679844d19f1242e22b914c9207017c84d8cdc91b7001c46cc05f18a51aae679829b88a233fa003c6ab007611ac14d8009000e0304032806111b2236c2d685c90b9e240c06c81cb125a39ec7768691121632cc19690d507224a7c6e9878b1ec206346fe4cb3803e004c092490b80c2019477680d9121524b606c85c90b5a0194030801f00263a7478a869106520494485c1890f15240e0328fb091b7236422586ab08d60a6c03290f51d392366355846b08ca0a6c032908090030cec386478b829e1d4e89f80688dbf3ea482f46ab80ca06b414d90251d160f5e00f80131db90a6e22f845908a606b483680090536173c1eb845f08a606b4195814f1f550a6e1eb845f08a606b40308e930536053c785429b9f560a6c7f443d7800e06b4229845f06560e762a487e88657018478541ad8896008c009841f212a129c003839d09c606b4004859101860304059806300aa1aac3a98589100207542a486df08be3a9473684bb098e145c2e78ea11b6e3974348807f01a2053c1eb832b11b2391473b8e8906d646bc182878b23911b7e25384e300c6017c02a86df19b9200602f80610ebd1d4e02f839d000e01843a985490ebf332422f8e308ea71aac003839d08961d4c22f8753094e138c06280b300c601847528e6d1c62131425d84c70a5a3a846db807f07de00d4068880108724904755475380be129c271806300c2015466e8cc90dbf333c25d8cdb07de1d4c67146ab873a017c22c845719c514263558508873b019402f839d0dbe3a5c74d8cd88dbf112c7f9439d8012001c22586df1fe6172403286910b9e008c0098e55073a107a1dcc0c1003e0ee41c48182873b017c0328cd900c238a40a780d903aa16b42c880c1094e12ec26385171d2a36bc03f84df006a0f5c71f839d239206248c8439d80be019466c80d900c238a40318e67018602cc02a8383070e0dac1828e851ce60cec1ce43d7829e0f5a36fd2d1001116be0a78e54835b112c20280090aa2001c0328023002606b42d7841f084612ec36f8e7b0ebe347c348475f80be1644031857d11ea09ec11782490a824a3443846df8b5e112c00386df0ebd1f062be89028ebf017c0118013083e12ec6ab84a71abe0fbc02f806119de018c69684e300aa1d4e30288010f611c0e3af84908dbf112c0118013083e425479b46a999a639ec22c8e7e8b5f017c2d786a920d63562354c5af08b21a2a2dfc6df0b2b1c0c2ca45af80be01946aa9063206106b622580650b5e06b47f98e7a8b5f017c7f98cd2835b112c0118013083e1614262800700c21164777854912050026004844b0046007c00981ad0b12162c20f85af024e16fa2d7c01f0026049c032805f0b5e33642348e8a8b5f11742278cd6835b06b4004844b018a02cc29384c50b5e3c7c2dfc06500be337c74c84531d21)))) (q (q (ReplayFast.packedGroup 6 0x44215813887770f342dd82cd8f1a1d1a129c05f089606cc963421781f6017c2d685c71b2a075427185490b7e06e2037c05f00120594003844b018202cc0a48d1d00de35dc2268d8f042e085410685c71b2a15244798407023a239c962886a842f0f644148181818a03040598527214e083a037c1650896001c004805f0292347422a805f018202cc424806f0462171c85a8d950d96152410681a10f8101be06280b31ff50026003805f001201bc0c0814b029a356a0c0c06f02ca018402f8cef08ba3bc2037c007022a002478d805f02ca112c030806f19de114c22c8eeb0302232a037c0070012052c481805f0012001c0a581151e36112c0378181818a02cc2e78ffa8013017c0c0800900df1a2c6ac400980be06040b28fb7000e017c030818119de03ec0318d2d02ca112c02a81b319760eec25384bb098a355c26e83ef026e345438186d7239a01bc6a881cd1a0e0024348406f8302017c003806119de059410b84ff01f604e42a4806e826f00f403c80fb038e314c06986c50d821b64352875d04a604da10bc2170302059402f82cc877706040b2844b018a02cc02f8527042e0b362e785c71ab635742a187e8842f017c030818119de059468a92bb0fd2356c2a485c31ab906ce06280b30026131c293924704621a420c0c16508960314059806508b2117c0c080d101b23aec76190431c063e7c26385cf0a4d0606003803700d2059422f84590896031405980650d6a1d2c75d8ec3208606042e78527094e12ec81f84dd0ff9060635a86d50d6e001c01b816508ba112c031806100aa1efc10b81b31f363bc47ea88490f52071c07d903d09ba0fbc0c04217800e01843df86b50daa1adc0b28459006e018c02a8f991dde3f4c3d481c701f604e4215842d0303060435041b3800e018422586b70d86059422c8037018a02cc10b8527094e131c16681b30b2201ba166cebf18a636fa10bc6bb0dfe001c03085ad0b92170c34881b31d7e3bcc0e581ff0322062c6df83bb1d6106ce00387bf0d6a1b540b280fb03663e740dcc1d50a9204e20d9c00701f61ad436a86b7006e059403180550f4e1ea40e3842b0a9210b43508fd70303094c3ae416580ca22540d98ebb03722254003806100ca06cc776814b02ca00dc22580c5018202cc00f903708e240c42e78527094e13142638dfd01a201a435b86c3012206240c782171ec223bc0c041b9912a019476181b382ca2254003806503660b343e782cd108e059400388950372019422580c50166004c3d987c30a4e491c85a41b98dba03ec0a580db0896031406080b300ca018c02a87c30df621243c584731fd641e416281b90d6a1adc36a86c3239a41541e991a30dce42223c5c14b01b6031406080b300ca018c02a8fe70f1641dc16281b907a61ad435b86c323461b9c84148498046004c25d841e8df738442398e0e8dcf07546c846dd80ca018442742cd8896001c44a81650f9606cc06180c10166019403182cd029603ec3df86fb07a63e8c10685c5031221242388fe5203641fc16280db0372075435a86dd0dce0ce41da81670fde05dc7b848498296019403180551fd6420480f9089058a03740dc81d523651bee166806500c621247f59081203e415416280dd0df52126032806308e23f9480d904f058a036c37d42cd80ca0184166484782ca2254032844b0a961f2c36f483385d20f32414c20906c24a623e5c0c5018202cc2e7820f0a4e16347f4478b81b6019403180611e223f9c82882c50df51b7e36f846508d642020d9c0650896008c009878b0366107c2a543dd84de17e20d9c3dd1f46172c0d9478b87ba1ee406080b303661a44106839500ca1f0c1ee87b9018602cc18286910a2e07c20d9c1b307ba019406180c1016601840108fa3041a173c3488389072a0a4413787cb08e23c3c7e28e0d0f16401a3e5c06500c23c547e5900b1c221e2e0a582990f9506ce1ee806503661e2c3d947b9818202cc2c691128f671f0c263854a8f1703040598fa3041a172c8dc41b38166004c05380a9036642aa175c1d3200505960b2806519150b3678784711e29059616684c1112a11c40b2800701b200dc41982ea898316b466d42eb80ca018478a42cd82ca0b3444a800700c2019478781c701b200dc22582eb0f160ade2d6856882cb0b3444a800702aa0364059806500c6018400981890322062c0b28fe51e1e38347b881c7014a0a4c15b876f05523f14803911904320b248a442b7803e01840328f0f00c63f9480d84c10372452c35a904f0e2248ec90d900682cb001c0c4889508e20adc0c8806502ca3842270c58509a105960b280b30026029c060801f0306161434844c180ca007c16282cf0592405491d9000856f062c0328f7482cb0b3444a800700ca02cc0318061002613840b28189031620a423284710f7232dc7a38f6b014e029426082af056e3dbc7a88f4100fe135c75a82c90f6520a60328e0d07763dc20b2c2cd02ca16b444a800701b200dc032806110523c3c419c1c70f1520a644a800702aa059427085ad01b200dc032806108e21ee403486bb0dfe07fc0e381c51d691ee603283bb1c21138644a800702aa06443e283890fa90ee666d883282cb0b341dc8895000e055406c803700ca018403486b50dce05947878f710316469a0b2c895000e055406c803700d21ad4373806500c2) (q (ReplayFast.packedGroup 6 0x36668d4842c9b23145c2ea4d81826a355e3bd86e502b9350618191529a5307dc0f989769a3f19e434a4d19881a344611991ef0be512de25b927d0be5341e2b3868699e708cc18e46a58b0e0e24352463787fe18da66ec68904d6198a66dc51d0cc1313e1738c4e99ab10344e240a78096029a65cd28b0f35322e3bc8540990b1a743a0484989d22122630c53302fe15ea629c40d13d9313e27f866893db047c4e2c31f0a7f14fc39743ad875a1a0434c437186e219da4d8c1f703e627b23c5c78b145926a606483bc929f001c47048b3800e22ca49ec5170ba124b6016801b025523f63bc87988803100447e47cb845a1f2a485c1e10212060a481c6af063d23f61f985f68a7f1de429f48e7a51a14ea46cc7ab0cad2356132827a919709f4152827a912b19ec306485f823e04744ab47038ac21c0a118c11f10bd085e10b823090f7047c08e894290bf07dc427c31f24220f320cec68b0339212627a8664908f031c10a4829881643aa3fec5130ace17423e7c5170cd11f2e11085f88f87014c26a47c1a35248223dfc11f23a91ee60ec80cc8f67047408f894e8f63001c42f47a9848a17f23d2c2450bf11e2e0fa89a88ed3047c947475d800e23523a9c1f912791d2e33c86988e07157c2a989b08dff047c37ed1a90a811bee30b8ffc811f034c04746e7848e45d236ec10122610f4e23983d280d7037403544b1881212c20ebc05b03ad1b6e16786da84a713fc12941ad80b606b22a5c45f12151396272854a8daf07440b546cb8b0a4a022e0c1df0b811b1616b923885070b2c14146c380ba1ec2355c5870d5506060f2818084270794109403781ce00da01ec03d18a517c630b85f08d770b8c91146b783d645121ebc0e9248d0b6e18483d68223079408841ff85ba07fa112c2db04491aae0bb857c8d4b05dc2bd867506fd1a8627d82df01991a2e879831e8b6b14142da45bf896e13263b487750a71131634486870c1e183427b8eb904d217ea260c07d00f208cc150c2a108ab1c6c878831c885b0474928442b8c3a17ba1ecc67b22090f5e1c2837887a711bc234845d1fea3f842d28fea879f053c80143b986120e141bd40ab81d202aa001c00325590e7627d81eb0d26169a195c04f025904e609c8de91e750b464fb89c5081a274a14dc0f501e2175a129c4590dbd085e10b90e28463085c6c987a51b2d085e43d87c282230444950412f83ca04ba0d9c3bf077a0e0c1bf418189e615d42d341658bce126431541378b1642aa07dc21f04c901be14582b880ab39c466982711cbd00de1548023809a0292004c01b0881001e03081650012001c011845d08be3c82011c06100be33ec008c45b19fd001e030805f0012059422580070022339c3e581368023112c22f806100aa1f2c7644007806e03ec0048165000e114c22c845f00221a440308023098a3c2a011c0611e390046225845f08b2018406280b30a4e3c72003c0fb0012059422580c50166008c00980070a4e107c0084007800e0024030805f00de32d40c881ef006e03ec0b2811503020ee467c8691098a1aaa0c0c58d038101be02f800900c2059409b805f00c2112c0d986aa806f00240b2806100be00dc229829a806f03ec0f8806100be00240b2800708960314059803719ce33cc0c08cf90a4e06cc25384bb196a33dc01e806e83030024735403780c2116422f8f1d08be018422587cb06563b242258061036603140598527094e117c01b80d902aa0b446e240fb8012059400380fb0302117c2e185cf00c2085c11881cb1e4908c60308ec8842f117c2e780611d92117c229844b00c2085c78580610366371210bc15501b200dc2d681910ea5060602f800900c2313a07dc06100be002407d81379cd633e207dc16500120156030845908be3c72008c061125a114c22c8f048013059410b845308b2117c004906d0022112c3e58007042e052c0b28055000e085c0a5816508be114c01b8009002203ec22585ad0b863eac06c8181026d085e0048011000e059410b81490896017c1eb84ff0f960e742288d18842f059402a80090022059402f83d70fd2170c2a48d7908a2366a004c217089600440048165000e094c118814b0046004c211841f079e1a1495c43cf80c6017c1ce83cf0c0a34cc3e58d10879f23f408e811b19a90e7602f8d930f963482129c007029208c6008800902ca112c01180130d0a4b2495e421782ca115c22c88d8842715d40c141ff86d2439a0d0c0df1a9d04de0e380fb026e1b6437e81ff032238220c0c0d90366445c09bc1b920e901be62984dd07de1b043a584908023059422a816500de001c008814b073a04dc859814b0faa0e241c29298827306440c58dd6826f059422f845d212d01be00380110296059402ac39d04b100460038011029a49c40b2401182ca01bc008842d0fd10046037805f000e04540088d1d00c634d4004816508960314059805502720ce419d8d6b0302365c2288d77109206cc6c48cc307de04dc0c884a70f8a149c8e881b7079e13220c0c05f1a3a05942258d8f089a13046bb87f30462176209cc35f0fa500460b2845500de00240b280070896085c00883d90301004602f8165018202cc003806f042e084c22580c50a4e1ee41298cc300f200f40318d3501f6030c02a80210d2206841ca83891a160a440e692a31a821bac376821d0db2) (ReplayFast.packedGroup 6 0x201c0fc81351d7e1a147624d5d8cf22342408c66f0cda15ec347837a8e571cac40848b99de622e46ae4ecd8b0e3b3276ac38906f5388624d8efc924708cc2f8491d871e4b020f8c0c10166007c0098679240a1a1448c812b100e3c6c0f892c1041d241e229906c91f3019403180611e023b543038ef89123018c02f830104f921de0a581491a411fce0318061003e004c48e88910fe623e4491836510ee04ac08e8e2091230e6c4838890923b24741cd8890923b2474483c907026a1fca48ec7f324ba21dc1b2806500c23bd4776860524c6247292ec31b10ee007c00988f90256047492e4923a56a248a92ec06118cd00062a48000a39f18ec8f1483d870e20f28a5c6f5051639c286bc40509fe121a83ac1eb0d6e23bc1df47fd8b121ff2822c58920891e9e2c3907480df0e1c03745c181ca17020bac58702e91a8e1c2914a898b01ec351406b8cf61312000c14f00d6116486b87a7001a00048e74eb58b063ad292cc6790d2a0b943a55247808601d2901c391240549062fb8e6724f148fe31a8656a4770e44348523980a2107a911c0f32219486e174879b0be90f2617483c8a4230f7c778c2d924693ad62cc85d49d030e0c75a4d5b9d02356c0a58ef0a3fb020c043857ea3c313949655083a12e420c22f8d94a137020c04080b10176426a8ecc66d0cde044a8cfc41b1ddd00761c48083010a02ec05e919f003939460688e50a3af0e3c8714ced82aa052467651bd817616a2104c38f041247428dccf87133946ce8a189eaa35f02dc42351a980a204aa8d2c1dd036d468e01881731d95467631f82d30cc93e1e7178d151f0e334a8c8c38921c53ffe31c862c9f7f3ffc9348fbea28b021c8a2517f83d60dea845c7150af905d60ba908aa2eb16a42be42d385a60b643165149a292321a8a9c2d305213f5e05a8fd6a2a307840a0514d80a617da8a5c309066145262ee91f5227d45161f98030a287450c72c8cdf029e38b28a1cd1d19f605547624d1d8292052c68e43ff87fe129263dc0b518f545060b681bb03b6044a89fc5dd23c618c4110911ea26305c42bd51298c72478a293c6690a4e198a891d11f23c504360868676a243115c2388d54a23f18c431f8290a2330484018511786160c340185113809a4482293c4ef0a4d43d61718264a1e707e428085ba93b3140c84e47038e062762877c58702e215fa871c58b0d21041608281070ced433605c80c90429428e2c38578a13708540db50958bba1e92846d0a70d22161c252508b8a6615ea1d0c3a12339422684590890ac615544f0508b981e27542ae8bdca1132f942ab89bca10f08cc942507f89ee122a83ec5550ac625ca83ac1770afd41ce05b80b50779142626b8508a0df0fc4222506b84fa48ac13b50678a3a122a831c2d707793ae600a812b1d713a261198cf322f61cb41cc86b11d11418608e9290a0bf19f41ac8688a0bb0d8c1f04c418c323102823c67b1a0d41162b3925c98f702e42d545198ace4a5a285c5190a1603322f2c13518f5097e2f2825ea08305dc1bd503d8472091c0185033877a0b9417086108e331c643a046418c824a54331919b0cc13a1618f8e850a993f2e1cc90fc8f371e6c3c987490f560f147e58658a0571d2c80185a2a037047418f4c4187b2310280cc2330df540262af90088eb71d6c3cc50158aa64952806c2e922f51c86390879aa017481c3d543bb83f20eea744ce8921f1402628391e091b3141c30e928311b1401e08e89a2990b32143de50058e521b82801d0f909f61d2a800c4f30b4514d601785349d9b05dc7664ffb86ca4ad27fbc66904e2121a5f0c68917c21a1a7f9c1bb037a3f26024812a9bd3047437e4be18bee17e423f8de893b33f245e8855b135d26d64ec8be10aae26d27f6ced90afd3fae33686889fd304d490481f91aad3f9e282892e9fc31ac43a24fd78192149a7eac56315e113162ed84c49fa718d42c88d1e9fa304340a14fcf81e60854064852a9f9718d41cc90f893b315542b189d89f9315642b289c89f8f0d943444fbd8ad21a327dbc019005604aa7d7c59107321d2a7d4c569252d3e9e08e8c669f4b49e42fb4fa38cde1a227cdc37f23fa0dea7b6c2e90cb13dae08e8d988bc300bc2f04f47845e0a8a7a0c0b90b513cde31a869484bf097c3094f258b221a6278fc1f907993c260dd81bf01ca02a2782c019005e107a777c24b0bf91f7600387dc803b020c00e8eca8bc300ac29a85e09dc70c541bc4ee18a0a141c5744edd89e613d468f4ed989e616a21f1c3e104de0f8a766c3891d520dec0ee81ba9d970dec1be808506293b0e041808506f93aee05880bb042a3cca18ac315062e00c275cc083010206fa75ac3a507c13aae28390a29d5306ec0df80e504293a8e1d286988bc30c542f086769d4309a43444e9b8c26183c74cc4f9088139ce1408e728d5f1abc18e4e958e3a1d141e24e8b823e0c7a744c6350cb139ae0468e6a9d0b1ca43bf4e7783ee16da739c39906f939c633983789cdb0464735c68b0335399e2f0823b0bf108f62f0823d0bf1397e1878e5b8cfa19da722d2590f31382634784d49c0f047429d4e058abe102c29c4e03881a47aa6f6c11b12fd24f62c4893c9917322c3cc4de984de19a26f2c3030cd1375e2fe85f9083647626e9c30107bd37068a186689b7f154c5f24db7818e08326cec3030199))) (q (q (ReplayFast.packedGroup 6 0x21c0428d3f01023304271805d00ee1d3c89b91270d9a086c06a8d2704de352a3fdc5ff0ff522362ff80871ace223467887fb1ad922360438d67010232f433d8029002a201482386870846170c2a58d63099e12b44694805817e46f23fdc54924890d4633d835f06a11b6e93986c3810a020c361435184c6184c33983508d870e0c1be46b7810a020c1c291ec89a71b0c8a786d6898b19fc2f1915483f746540fd4421817e02ec2d541fb817a02ec0588029004a00540139173236a134c3fd88050c320d9c1b2835f028e099467a8d2f0c06361c0fd84c51a3608546ee91c9084113160128015029204ac66c41fb810a34f410e82c9017600940a38cf5010634240408cbf010e35f405887df0db61f6c8e48d65042a1fdc35b8d1b1b0607ec0c684df0989201644991b48ff746d405d80250ff646d405d80250c2e0d7c0a38805113233d409a890e89a7020465f80871afa005404280271ae212b444688930bda34941b2826f049e3ffc2694893817600943fdc35f0ff6051c48491db1125223605d802506be051c3f0888d11d2476e09a8cf4a39300a400a851d1bba109424351b5a4da1a228b9c0bb004a0e6c44b87ff028e33d409a890ca24b00bc016831885af006403a42a9870e0aa416b837f03c6033283dc03102fe3b2a3cac61d0f29260615187218e4217ca4b3c0eb245524fe4b38981023e24fa130c26113dd3ff61198ffc898f131c75950239de21982801c63b0cc241ec3314fd99fb23bd419d90229d030e94801874b21f20e0c9088e80a123178c321862c84c3449434883d9073619fc2f18643226a4244316869704c20da48d051258cfe190c8e99135224a1a5c2b59172a2ff15c42d14efd84c60e9e32185e30cfe183a1c6c38d074e476a097cefd025e15e28aac6430c1901ae321806aa2a308bc643406b80d6347a778c4fb1de144d63218d1ea267126c355512589f613cc8e950f783ca45fa848c67f0c86183a02cc05700b2017467a432387120dfc1918317025541ee68f919b21f13ffe34782bc9f57012c8fb4213a1ee14e2087c28b06fa0de4339810f042618c26e6c5e31ffd06460c88fab1b9941e608181070af53fc628b91329b9318e48e94191832237320c5c1910316372212ec605059e09727f7d1350e093d6603e807b1eb11f4e14c84ad0fa53f8e068806c89d713ac2234f35881217ba721c5d101e6174a71ace351fde41e430390909c6b38d47f186011fe138d6302860320f5378e70c84ad20e137466e8818f0316378a6e8cdd103223cd26d7d1251b5d369671a8da49b6b36d4721818d1cb1449672a818d1c7d38d671a818d1c9137366ef818b1b99435e227853714693eae0c78f309f4f3eac7dc844f1f61213641c884d053221a2792c5dd05a64552780c38f037938c692482909c4b078c1ba91c89c3713cc9524ced829e38c2008c01119e93346239845d1e29313e1fb8420978f49248764a6f94de342c0a78eb6952b2a5422e845b1a1d2a56685845f1ef92a4e1b1868c952318140014a7b87de137421a4a6f82b605446724a67816a03242944a5f83d205123eac7d519da334252ece1b029e332a517c07d00f6372a116c22d0c5d28a652e895303f228ba4afca3d0c3a299a47acea903b606ea084c10922a123ce021812a917f03ac10a48ad828a050c05a801700e9229e27883f90891228e45181f903ee252a451c9a303ea28a244ec89d178e26ac0fa8a30913b227452f81f313e522760fc81f712ad223e2c185990af5221e08e869c910b18f4892488180a6093a3e9ca93110222145378a9106be257c53d811d0aae04d418f8a950e4e19e4399877d0fa60d02442c36511034ad454a487186ca09248c285f890d70e1419a48658ef61dcc3a48789079a313c2dd47958a06102432b87950bdd21662fb911f0976452242bc5e30c1d2126424863d0c550d5e1c583569047128c2bc435786ae46d23f7c053228912f625e91f88993154c264879c8fd3181c30190368d93015c36447d789ba0fbc219422d852208b431543d187a21a423eac155029e38923e2c5dd0c591d5e31d86628e5718ec31643558ee61d5a1a9c35510d61fa41a981f10fe609642c886991e0223cc08e92b50e5631a42c881f9117e3a8c453472b818202cc447435586aa0d4c0f882590b221a641cc87c50faa21c4780885703e21fcc06080b31d46085442c85b903f2219439547d58f8a04d40f882590b221a641cc87f306821cd43948773255e3c0447a831f03e209642c880c10166208c4518ea3042a16e23e2c1f104b2164434c83391e021f1475187d48f8b1fcc3f780c3018202cc0328061042a1f5c1da85b90f8a4a640fb8e550a9238723e9c3990d3216442a6469f87323c921aac3550b2209621aac35303e21f4c1a9869f0fe622040fc888706aa2272440c2590166030410a869f00ca017c00f80131102152468d814b02563952440c0b3018208540308c7690cb1ec42ad806500be1d043a387730f1a219429c90d70b751f4e751928711091a7e1a987d306aa1f521aec5e30de90d4e48888811e02201c0308353026a3e9c47f43539e02201c0f8889b06a60d7c34f435386ba018c0308353061e22b2780c01f002604aa77cc1771d8b19d41bd41f18fe607c433c88070ab624420f8c1f10cf224420f8c1f11aba19f43f98679113603040598061042a) (ReplayFast.packedGroup 6 0x361436f8029042e3672014c015005249d42114217807a42040b48d8501ba19a40e181e903d6077c78a90551f62053c81b826b1a8905a601e866904ea40da01ec669007a03b403a8275008e40942319030807b0a54330863d1b8219a400192350c72098c3278217007a35fc68d846301c235c40b48691068216842d68c7b0b560aec86381c303d207946978d6500b233d468482cf00f60ad46aa826f050e321c69e841d0c4e134215ac2b5254e01340548d7d094e14221a0c569067f19a414a859b060643220e2d1f5083905a62de82cb1afa135c2d085870b0a15b420e8d09190e0714029876f083e32fc1f4818d0926446c0b4403d852a198431e8dc10cd2000c91a863904c61b7c2388fad01b200f434885bd05763f9419f85a7073a070c0f4904f079e3c3a19fc0d90b0e16142b690e9083a3dc464381c500a61dbc7068035031a05a437586b900d205540938e96859712fc2b58e1a807b11c436f868f052a198431e8dc10cd2000c91a8fad05961074253833f1f8a00f421183f707e613440178631055e0d0201ec0d900a2013474b8e0d02aa16cc01e4341883a108c1fb83f309a2447c073873c867f014c1588423005e0fdc1f98881070a447a165c669190e09bc81842bb84ce321c1cd8265053300640178422852b253c131d2971b9e18ec8018d1f0cc2164430a41cf8a0a16ea09cc1391b6907267df8c8f052a0a646fc41b3817e02ec043808322e9000e00180bf005246542244003839e000a02ec6b724e5000e001805c824b00d43108fe30f061afa058d1970c5d00767c8814f1dd1000e0d9800307360cfc00e80bb004a051c05e80b1010200540418125041a07241de867904c61f24045845f0fbe341c3fb882703ee38ca131c06704c60aea0e4c015004a049405d81470391098e0a581551d5907264138087010201dc04182631b42390471d8e3f1c66034401a82cb0392117c26e86c8867f02ec012839b028e000c0d98067003a1f6c42e80bb0162009400a8083024a083440e81190577297471940038006007600e8f32850704d43dd401d83660e6c00e926d0d0d00760148015017602c410a82830576007489e856724de107c450833d88be1b7a15dd2970b8a1d2a141c58b017a02ec01283b507123ae2001c1b3017602c41068002836702f405d808501064acc88286db0cde19e40d94003904e0054012812500064a5c14188410176020401280831b6a054c0ad8d9f1c9e0d7c0a34283a52e202a001c015004a049404380810106000c0458de708be0a0c3e887df0ace1fb43f387c10fed0a0e05d8081004a020c141814110de38bc6cf835f026a2152141c28308be02ec040802501060aec45a85670282230445e88c71c5e367c2a492b106be222215dc0bd0102009c0f98da31c9e034401a835f1bc217fc30282651c91000e00a8025024a205440c839b0f9202ec01280850106051c40b8263063e1c9c399800307320e041be86750d1e47f4418400380ce021c15d833f01b2053c19e8e2b1c521d7c16484dd00050cfe04380811caa368c7288e5685770cfc1a086050b5d0a0e05d802525660d9c0a38e2e84c702144348e4b1c46053c3e4418f9bb23ca40c78e468437063c6ed41fb9a2e37f2045ccb71b5d017693a805d0736022c0e7c3652369022e8da808b004a09d41b381cf11e6005405880750176020404181b722b222fa0e7c08504ea020413982bb06ce09b40458015016201d4225864f017608344138015004a049405d8147039e205c41c8815101e1f244168233026a387a0e7c081010621a46d28daf0c0a1c1430f87830e1d022e05d80b1010e02040128015010a020c0458679252e4ad403a910504ea09cc1b28d07090a120c15d88bf11e6133c0db88270436073c0fd88f1116e23ac41087e110c619540fa884e8437020404181b7010e398474685ed109a36c20fdc0811b5a073e0438081099e02140e741d38b52160c2bf408ba4da1a243439105017e02f405d80b10102009400a8085010609d4139836504da0aec03a918322ce341c2428483117e23cc0db8827126e021c04084cf010a38d40458dad039f398c7378db30fa63a3a045c8ed0c2e23c202ec39b00ba07ec0e780bd01760214041808b0ce606cc1c088b0839f073c3028929121a181444b80bb010e0094042814703a61ffc09a8ceb19ee13741f78fef0869074e30e8dcf1261073e01280bb017a009c13281cf028e33a20e7c0bd004e09940438d3107de13740418d0301fe07340b586f10ece124a045c087010a18c202ec0bd0176021404184c500ba022c33786830365022e02e84c5017a02ec0428083011619cc1cd81b28117017426280bb0c26022c1a483d92065022e042861300ba131405e80bb0106098c0d9405d898a07ec02e8087010201dc042808306a24934446821b039e074c6728cb519d633f467b84e307de124c16587650ec61d9c38b86ed0da61b5c0b4808b00160a0a10dc421017e02ec2d4867b010e00a400a80850106411c2c18687084615fc2e186750a960e0445041d386a2498c926888d0bfe020401280850106074c6628d0d1a860b2c1f5874f224e1ba410d91a71a5606240c7912f19c10fae0438d8b07de13740148015086a112c22884231af1074e0e985ff010e00a400a808509c615243fd8d3f0596224c21c843707d6112c2118d729127)) (q (ReplayFast.packedGroup 6 0x1d96339831306223e92156c119023a289a06bc5dd086e17f4365804b055a035a3b1c38b20b90f861f083df1de21a5a3afce871cea38b466f8e59100239a23a7c39321c51c5e028892d08450a5e04482971f7d1c3e00c802b024d1c1617091a08e0302dc6db46f1805600bc7828dd708451b7e57986db95d2103457540ab81561b6c08d811f12f51b6e4e8811916191b5e24d8c510a5e1384339804d23191b26075921e8d8f45b434c46bf96e207e45b246bd89d212920ddc1bd009206ea0dfc04f009606fa0c1c10303b2060a341c30d0285196608c815d200a0c7a32bc5330a6208fa30ad1170ced182e0bb85b9247a3c022f6c02f05220b7c0b245c786ea04422dec5df0bf516ce1458387057d16be28286568b4f321c02991aa8a6f490473385df24f23bba284c63f23250f2617483c91fc21962276c11b023a285226dc4db0236047450d44db949e046458744d989ae291c08c8b0689af046c08e8a12899f021c2799232898b079480044bf9ab612fc713815919dd12fe0a9814d19a512c68f18c4f0c55129e1c491dd0f4e43dc76c449183d616a2227c28b0c6110de24d863081af0294074852e81230b9491b400589b6035c25581670de21bb43b386c709220014048443583c64692219c2d90cbe0c1211ac64d09ea18c2000c0d900010866184886a81bb086401c80dd046a1c0435e425d81ea0972057c4df015e1bb436b442d8d2a19ac315425d85b2443212dc01b00e9003e19d860508be152412e800f04b5109623d84ea8843152421b43f78c160fae27c844884af079c0a3410d821604320e9c1eb0d26189c0e985aa8017002c12b40dd81ba01b21f4c369072a43b21e7c3030cd203bc13f439d8c761a5a0c8c1911b510d4607d827e8693054c0ac815b1c390d060d989d4867f0cfc1a08a05023a28021a0c119023629c219fc9611276047c4ac43298b0e44c216bc58d09990aee7638d52856b36b474742a7854e3a7c2568db2854f12bc2548db0845300bc11485f9084904b6028812c852b19ec31c885682d3003421940ab92a6293408e8a188053098c01480ab216605a42b486868367217c6f68a1c831f169c0d980cc815702ac01486870b8615a20a4c0ef248d02ae01484ed052a098c335867b24da05a414391890a46145c2e385c30eaa1a340f481e50b3602ac3188e1b094a00b400d83d702920ca40954149836e01d40c740ab8052098c0b485c30d1a49b414a866b050e1d542cd81e503d2171c28b867b231213b405581490cbe0a9c3158e1b094a0d9413a802f005a006c8a9812b0712063e0c790890271063e16b914323c225120a4c0290cd60a1c13181690a2e02ac33e867b214249b414a875503ca07ac0f485c30d1a171c8c484ff0cc6189c15a81b7031e08bc643841d05760b5c0a48951128a251c4a984b1067e378a0a4c2d7083a0d945208149067e4a6c5258a43080e3a4219fc5ed0c323f7c783904d067628820a4cea71f4e052479042d785ae0cfc5228563146d0cfe2ae855714690b5e4a289490aaa252a15dc41d0272022c6d582bb05ae367c6d285470676260a16bcdd10a6e113c4d742bb883a0aec0ab811b1ba205342278ec90bda2f5a15dcd9f1b4a05442a3833b1cae368c72984ad1699063e9368029052a098c0b4866b050e1d540f282b50b8e145c05585c303d2148c33d918905760b5c643841d031e3b3c73281491f05063e0c7815102ae387a16bd22b2112450a15dd26d00520a5413181690cd60a1c3aa81e5056a171c28b80ab036e170c844813912ad02ae1eb82af00320a441c480aa831f06dc7bf8f811c8e063c86b42b58052098c0b485c30d1a0ca415a839502510ad6014826302d2170c34686630cfa19ec850866b050e148c194862702524644873911f05ae09e2143c2d3038f18fc33141698cda13b486785a91fae0794710402982d21a4433081c70d0e19bc014863d04c60ad42c182870b550ad60b481c70d0e19bc01486610c7a098c2d48287a1ee2dd20b4c2950cc218f46e08669038e1a1c93692350cfa19bc336802904c61a3c2ec9075219e16a40f2857f0c4e05a20e3c0290b2215442b485bd0d22098c5ee8be5137a0e6c5a58135249e1534520877f07261dcc2168af882d30e045ba40e18232213a014c66902d200a4076803d808e01d2014c6610c72462401e8263005207ac0e380e108be115c6b486691b8205a415d8d330c0a0cec1cd8b62805319843348169005218f46e082951b39071e0e386610c72462401e828708be115c67c4287838e198431c9189007a0ad422c8cfe838f19840b480290c7a370414a826303d20a1c06640e1852a19843348639231200f40b48029056a11640708d6f0606431a070c6610c72462401e82b508b219a4070833b1a7209ac6af40e18cc218e48c4803d056a11646af82950cc218f46e086690c72462401e8169005248d415a84591a42071c07084d9060609ac8648d3903ca343c167807b027a10bc3da42b5852a198431e8dc10cd205a401492351b263ecc06c90431bca432486381e903ca415c78e8f79029e0ad41378fcd0072430215ac669067609ac7fa428798f60cfc2d441698cc218e48c4803d02d2152c10b906d08a6364a10bc459089a35ea0b4c6690cc218e48c4803d04ea05a4821844d205d05a62288457205100f601e82950cc218f46e0866902d2) (ReplayFast.packedGroup 6 0x282c1198a3a8ea32a144ae888d03e6280a361c00722211afe00385991b4e0cac30546b3874a3fec56b8b97133e3dac5ca46a58c860d72305c5990d29181e29d90ff1ced174e1b486908b7b3db4119900a8a8f0ebc3258696882b4ad45ef8bd313663dac1b28aee874b001c08683a50d860d9c740410d96ea04348838b6486b304d463b42598b32174a086c10d158a2dbc12c8393258109664c5825907821afc0868ac504220d946444259821a2b145b7858304b248ec53f425996de2dd42cc825516da18ec5b9874b0732043456282e9078a1d0c39b90fd167a0d6495a4215881a328a0c2c11d0ac20506431831e821b262c5b68f6b16d5031635985ba8187001c2de40c186ea061202fc0070246446200fc10d0281004e7d1832e800f001c1b3890d0026105410a8ffb1221004e003890d002608549024013921a001c06180c1003e004c1c59053217a09642c8805f0ec60f9c3f18f1b024e4ad448c83bf0b0e1c1c30586a480bf031402f8ffb100d03168298ffb1135017e09a8ffb000e498c06280c312662244438805f1272193449583d50c2e234447c4415a40a001a1e5c58923c9018e08e89c480bf001c031805f06c209f21a1c38f0ea107c62c88f368167102c40c4061811a0a8a010c1351d09001e0108006803b07e463b4007800e0d9400e40079212001c03088dc80cb02a40db40618f621f74003801f00260e6c445875d0256406c08e87270e664834032806125aa0d0a010c01d00420d9410a40219212008494b8932801f138c0074021803a001c94b802103e22382010d297004224ac94b8807252e030c2ff80c50c9a02cc94b806300c2241c1e584151dbe181c79344158a8e24421e5c06500c6018402f8d8502a63c5a059c617127100861e5890f252e244447f88070aae017c05980c300ca122c2448415018a14ac683866b0f4a007c00e8365235217fc94b864d018201840109143041a22cc1c482910f89243e1e5801d03e3243c343836503e10f2e003929711c10b3616683ca925310148d5490f80ca017c83348b380ca017c85a848a8fe70c24820435387261a4210ac56706a5007690088b301860304059806300c2017c95a83bd121a42f43f9889b100e08540fc87d1003a0cec75f490da56a253a484c06500c619ec8c1490780ca018c91448d18732018c0308fd8916722cc6ae868891672344459867906ca341c1a949038cea2304147837e86ef19dc1bb8e3087c30e0c1d28ec307c1085e10b8d93120e4202129c62b0c620b7c718421784a6085c6c2418f8a1a146c0c748f194be45bc3a545fb8cd617ea000d049206e138c81b8f9f20863bd40008d5e8f73020c3dc48ed8dbe2c2c2038b0091d701e403f8dd487ff15c427983fe91d30e1c1bc40df81be3af406a8db881bf037c0698dbc91a7234c78684df1e25234e27184dd1e31231e33b88c18a6614c401848bd9f763ec43038f888d9317640ef85d08b2b17742ca87f686571a642e986c90ba104b6195812d0bf5132e2658eb2916f113c27a86f4916b026c2d948b1885e022a450c38705160af244cc17f0a66044a350c0850d41225e335862c912704d4508488d951a257453c8a6d0fa6280a444c4db12aa047c4be488180fa01e46f9486f8cd213440738474899b1034645925a88eb134401184cc86ab1554875835508e921ae27a92a490d3186479a48638e5216da2afc55f10c63f54584455f92da25dc2af897090c715942b08aea8e8310548d5469f8b2239da2dbc7890e8207e43de869f0b6d21760ee86c690af0544664434183660d0452881191621214e2e981db10a5165632391d2848701ec26f8594846f08dc121803090ab43a409644d989b2272c08f8974909b2154426896890ab046408d8ac680db112c03648539c8608342e94069823e1a2c034484f9cba21dc76446558caa3e2c3298fb48cab19543288f8e8e1b3d2c7968f451d5e1c34682484d909a288c08e8940909b047c08c898e908307dc08f8902902f17742fc91f523f51c26283850317f51b2607988168843138c210421788ae085a087c387021d1906320910a8867017c364438d81ea10ca1adc35b071912f627484bc829312140a44183833e060a0f0c079145d061e0f08186898f03a426346dd8712468a36cc61d188119064298640898b005c36e414d829a34721a8c35104f90d3e2ba84c4869700b40a1834b069e4702005c6d90e12002c8e648399e7e3df40ad8d0e9063405430b88fd24b520b633d912b04d24ada414c48d22e2122a410c1df22bd20760fc85610b6d206640788288bb719ec2ed912b1d423a6a40bc4ef012120562069255101f23f42f745bd847616f2405c2e304f91ad62c48d908c1318643044439881a046c87d42558b32347a0cbc32d025104ee3e490a106f101a608f819680af1074211804d2189007600e8d50806b3e8477b814f1ac10036068803500d21ad436a874d00f2015c0ea84e303721524887800d0276095421c48019756047c51847ff8c86474a3fdc38925810c660858318825f126c0978533024e014402486ca8fef18c431587ed85be19323f3d0230cd11c0e38189b517aa27342ae8c08850b01f414247e180a2108a3efd12523811f6e09a83428fa704d432c45f1997217c23e8cf851da6053c69647c985c209921f0c3a507c23a8a3ddd1110c611ed621b91870839))))) (q (q (q (ReplayFast.packedGroup 6 0x233424d83750f7618bc86380958a36025427040ad80d22f745f68be7021a2f3c20e840d015a043c06786710cea035c2bb82a281af01a408683b91daa4aac57c80d71481043e0348bcf081a2f9c086868f0b0e2904087856f036608561458e71089d043e0348be70b0e2904347810d07720df457c828b01af047c547853f24bd033e0348bdd179e103408680cf01ae0862067c069021a2f9c8ee85791482123c034810d0d2222ac1c28a8f15f2023411984b6815b01a45ee8bed083a2f9c0568be5019e160c5f585530ad2181a067c10d00d22f9c0878671019e15c42e98630819f01a45ee8bcf081a035c0678a40821f19c42bb83750c61033e653806917ce2f9433a8bcf021a15f4870848f21a22a3c64f808d0a8616fa056c0370052035c20e806917ba2fb45e7840d17ce0434087868f0b062fac06784a30ade02b400c82150ce618a41bf4215806e043472f82151b9a19ec1b8421580d22fbc21387c9193e324c3028ca8815b001c0348a41179e2394086831521c22a3c056808d18bd033e0038ca700d200dc5f388e311ca237c0868dc90b0232840bf817d06ea137c3dd862f192a006c4428443019e327c1f784930ec21d9c89b87d70a92164c63e86d304ae0d341648c92821f01a45f388070219035e0348be70ff6043201bc00706d201a45f388e5021a08542ee8037093618c421b828f01ae106c20988c1006205fc710403780d2085401b8beb06d22fc40868bcf0a4a14141688321021e2904547808d18ca0dde0569277009617f2190c0690bba2f9c08691f5086d0b4601b806909710856034803717d62f741b48be7021a085424d83210b2210dc52083770cea15cc1bd8be507720e0c2a98af905a22e621bbc06917e22f7401b8bed042a0c84086836917ce126c21b810f151e29041bb85e317de185c20a8af9023e421a20ac10d00d22f9c01b82150b0a10521bbce21093618c4628828d06ee13ec33d864c886f0e2477c87a6864301a45f3849b0b0a0434466857d0ce20a8e318805786de1a4201bc00700d22fc45f388e5021a160c02b859b0b2e0a8c2ee88ef17320c8424d863118a2165422787f70d42142c54785ff218a14bc1748099006e104c64c84411032325a190c06905462f9c2c1810d11de2e645ee8bf1179e1a443fd88ab070a29045478af9011a0ba408f8e8b138a1cb4202871d1e8e17f2151c06917ce160c5ee8bf1021a2fb421b869111de22ac383838517322a3c5208af905d2047c11983210e5a14fc38e840505460224365443780d22fb45f3805717ba0da40868bcf083a10343fd8069179e043410cc10f148206ce547808d18be02b4024804b18e208640d94057800e01a45f88be711ca043402b85dd086e126c46691330c6219b433a80d7051e106c463443780d22fc402b8be70b061b7a1d6c2d301ce0c1202bc00700d22f9c2c188e5021a2fb41d6849b119a15f4338853102fa18c4146850b00ae14ba1d6c06917ba2f9c0868bcf081a0eb43fd8383070e0e145208b99151e2be4174808d046626021e4c43706ea38821b4c6fb03d60f240348be70b5217741b4806917ba0f245f58bf1179e149428286d71b7e32ba36bc06907922fac5f88bcf0b522f7437d85910aa216d43c48773125214e22d4c6fb03d60f240348be7021a08542c2849b086e0dd42bf85a9211619b427d86d6886f126c21b862f0bc6460237dc3c9021a01a45f386b309732fac5f88bdd042a36fc03485dd17ba2f3c2828be7021a1b7c2c38a412356101429c87770ed61e7425c848f011a113c54746df80d217745f391f507ea15e2359c8cd226619c41d2421580d22fb45ee8beb17e22f3c292841d0429181e0348bed17ba2f3c20e840d194910561c28690879301a40868bdd075a0e1457c8be51ed626f21d6c06919662f9a1b4cc5109f616a20dfc587000e0e140bb81bf23ba048c48140698cf201a42a8868680d3098c20a80690b323ea2168c11f0c0d0856282821480d310543a5810d0ff601a42ee83a50d663fec1cc836905a20eb43df8a371ed625121d6caf114162bdc77081f701890e962c2849b086e38942be436980d217743a5810d082a160c348836b06d215f421b91f485a328d45ed8bd5179607dc28280c480d31d2c3598ffb0732043420a87fb226a01a41688bd917d228f44208af485a3001c3a58ffb021a0ec468f86490cf2151c1688aeb11ae2f6c5eb80cd0df608bc1198a8b05f601ba168c0690e963fec08683b11a3e192420a87fb0cf2151c16887bf0e961acc7fd83991a3e18d420a810d15da2bc45798af7106207dc30b8ae9079216144558a6c85a3001c086881f147e28dc5058a3914761d7406686fb1062280c11788b5146501a63a58ffb021a0ec420a87fb075a44d42c18c61028e0b440348be315ea3dac4dc42d182522bac5e88a35169226bc08c813518cd01a608684150ff63fec0948583075a0e94034849b083a22ac3a8875d0f7e1b7a034c10d082a1fec3a58ffb02521f742c186b3075a0e942be844f1c4a058c3a884370f6a1d7441186df0466047c034928f0df607cc16846df8dbe25b408d8c7090472f3494d8e6b15e51d7651f8a0b14761d7437d481987de29ec26e9242900f249c2bd47e3800e23044118030837f0864184838502ee44cc0df90e11e111f762c185990ce219ac2bc86230c151ec61c491e68ebb) (q (ReplayFast.packedGroup 6 0x3ef41e5841d0cd64ad495982670ede08e417c8301060e1d8c46e837f03fa085c4de821717de2f3c2548627006907f61b08fbd07161a243378331048e049c08187632566017417f830105f208e41ec92b50cd60f2c01688dd07421114124841d04ce1dbc18383c109de07f44de8bef006b00d43f487d083fb07f446d8ec11d8d07f646d889b08d607f246ed153111645dc3164427884e18c246cd2b307b20cf20fec4531f623dd40fe8e10846b08d431648d785be0a42468c62d0c5e021c36148c7842e00da1b1c38b06c60f9a460cfb91b2e053c79048b5a0e241a42388d769167404c80884531a8d0cbe016801b024d0c368cc8336860f0e2c1868307065d0cf613e87c907bd085e19e82168cb30f9c32c83de9077139441d489b9bf63b1c7c981fd1ebd22668c4922f1a3d22468b78a5f0d31223630d89f49117032c89d43bf83d6124406583be865f0cbc198804f217d222681c8fdb0c0a412a3dac7b50fed0146028833683e323640f89008910b186c2818355880e0d52266c617099921f6205811b101e150243dc67b1f8d098613089f290c70b8c34b42598b060962332c5770cc921762ba81e52239125e24b857e908321ec15689a09047050c7c344db9112136c4e942d585aa099240fc3ab0cd1201e79081450e4622b40ed878b9d4e365c0aa8fb880cb051490c8723016a076c03247539a521d4a085c143028a042c8a0453f900e26c43c58bc2837f49940df4229804e14fa10fc21f04511fce1c487f28183078c06047b18b0e1ec210ac3870429206603d88ea825f161409742a981020aa2405c45f15210a5e17382968a7f006429f4229803208a2002c1d1000912e693a84b8896f3b0c25b4807945a25440fc8a5a8ea71d4c50a47f7a05e40dc226904280a301448cc430d8e46050c18689348fdf102c20489be8caf436c91c43af8a2e377432b420f841e03cc334434d87620ebc1a647e790ba1a620ddc0b503751f5e0bb8f9a85670acc90947d3880a27b216dc3b905b605bc14680cc89a703fc269421b82fa0e3a0c5c08b0c0a36940c5821b1e551efe18b88988f77166c2bb41238246091c11c87ba82470e4c8df83370246106a3ddc39300be106c198433586160cd23dcc43f0b450ae67eb8492814f029c15c454b88b6359219ec33d0a9635c42318d7e8f6b44846ac845f20611ebe0ba875c8f4f01cc414479d81720c123b5c3eb23161a523b3c7c5230e19242524765820a049a3b0c2f906851d76733824b00611d5605b80cb0a551b4e29185112361138608486d28007000c1b884e10bed1d4631e92a48e570fac33042bd945207cc0fb89ee814f029c15e46fb84e6321a28dc03109c2104c2fb450d8a36143406646f591fa17ca1c7c5970b0106ee100838f0b0e05c40dd80a91e011bc65328aa9011a3002373c0b51e811b7e31c86608757143c29080cc87530ea41d580cc8dbb455c2434657927a164c32b46d785fa456235fc5830d7d1b4e08081388d8b047c47346a1870e452a340c103024d19660ee87af041d195e28b85890bb119163228647019918560f986588c0f07d42ad87d28bbf0d9c1f045d383e620ca256c2f305f60332255c0b901920832254c4ad0ba612ac2548dfa8ba7409c2578dfe895b380481d84ad20510cae33c832b1a3d02561ca80948b7f03b403a45b585b2202a2cac3670b290cd638783348b5f07cc3e94007800e1ee22d4c007118d165e00388c087c3001c1f0432b800e0caa11bc007046d16560038e808b27001c3f34577800e35022b9c0070ec915c60038656899f001c267453f800e1bc229bc0070c29142600385088a6b001c896450b800e1fba12ec00704b9024600380908553001c15444e1800e177a25cc0071e4912de0038ee28927001c9114443800e14da216c0070db9109e00391448743001c1d0441b800e445a20ac0070a150fbe003903c862b001c18a4383800e3b2a1b8c00724f10da6003921e869b001c9134321800e1b12168c0071ed10afe003887c8547001c3aa4257800e1b9a11fc007218d0866003919a83a7001c86441b3800e08fa066c007019900c60038030831f10344d6412d8d861bd2087c5991199043648b860a81af18ec2cc860b0fba457433686810e56485c44740ad893615f2051c40d23d61e243d585b51fa616ba04ac0a3057d01a6003863b0cc21d5c6e7842d0c56466c335839c80af0bf43ab4049805614d201bc10d00d223945f380370092015c00385dd093618c41478095233e230204ac00709361774318828f1c42033c087836f0836104c83d405780920fd40348be700ae161c5208bcf0092177401b810d012a15bc8c39129089e0a341ba8a8f06ee023462e8c871cbe03ec5a5921918ae0cec62d4095809217748fa806917ce015c2c38a410d1e2f3c5ee80490bba00dc086918723c6113c2c0863d151e02341bb81d307720dec57c8317023e04b462a405780920fd402485dd012a47d4086804900ae461a04ac069009217745f391f50afd0126003806917da00dc5f388e5021a2f74056849b031e19c433a863118a2113c1478a8f118201240be80950a1101260348be70936161408685d3086e035c1dc8a41080a2be4365811f046601240258c6a831f01a401b8be7015a00a4466410f800e38840be88cd093616147f8852f0a36063c284828d0c5d033e0038e2102fe) (ReplayFast.packedGroup 6 0x80486d416b819626a200ac05100261adc09183092406179c35190d5048e08e4117805d1f7a005431c863f214e1a34344813b0ff61a4419884670e7a19b40d3839906fe0a04313820f04322f041738e9502d5083e201847b09522ff200ac05100260c24351805d10f60054107433180e60c0c1a8420f86f6069c3484015a2ee0b944d4401380a2083c0918085002a009400988d0865f454c3314241970a2e244ce8557065103d6243875501ea0d42107c0130bce14b4315401380a2004c197820f0246021405e84f9232e37241f5420f80a2004c197802f07fa1aec198820f04820bf413b4331802600bc35d84f9066210f485c827d08fa1a32198c4f910f6111a197c08707f2048a10dc5ed00bd004e028821b00261a24337866b240646fc11c820e86532e445c286f50a79004e02e821b00a23ef41948013048221ec13f84830d190ca67d191851fd6100c33b926d02450bfe05b80b90c99041e3618625017a041a16ac2d9060909fe2da864d0f3a0d4210dc051010e14b4091416b853a2a9a093c2b5006d03d607a83048243118c01b407184fe0b5413d405180a242f402e8331045e08e4120824700e20bfc35b83090d460ca408a868121ee0dec1bf828112ca0484346855113d6086c313866305ce0a7438d87750a762752090c24904821a8c0648247024202d4063805d03aa193409386b30a56084444e89ff0caa3232093c12100ba0d8a090c67b0bc61d92038c87b00a20cc41238249048208e402e8211089601c435b83090d460ca40dd813b024e0cbc34080c9038643dc07c837b06fe112414081210c9e1a34348838b0436189c330848508d222e401a861f0f421e7c374874d02d63ac42108f60871708bc2c78515228e3fdc1738405187e2a9c390829c82431a34064917700ba04840ea86a3065e11243898211090a0d8c359838b042222741d088bd0caa30145568a6b0872308a1d0ca691556300c21c8c20871714fc3788c5886c7084444e883b19190bfe4ce80718662090402e824905fe01c219bc19114490cc602e833721aa0c3639182f5933a01c6108889d17120d645a0405180a211bc05a805d00e20ca4186824901de02e443d86890cde0cc419787e1088e0bd2194c3090d461a047cd40518d1a3ef443d80510d464354124832f0fc2111434885c9118d048606381d506a10146028833102421a0c25f899c80a30ca412480510bf90ca619787e1006e0cbc090832922fa0ad2194c03706ae048609083cb1f790486090887b0e4621c4194803686c348b413e433d88a63e52194c99d064a11a217ac2f516e90c965c9861917210bfe262814285eb2e4c5c886190fed083e88f862a840319ec41d846883ab031c05a830483774864385837a80bb3fec02e41af8602456202ec05d06c242f40fe418383aa3d8a02ec36107160174090cfa30661041e2f388d121a6193202ed2b300b9017e24c863080bb0e2c1b0805d222a483c1c5836100ba374c88a81dd0602083a02ec4e500ba0c9412382390306017c0838597094d041e0c1805f07160d84083812107ce06bc1e8405f89ca090402e82390306017c0838247171a161c0dd85970402472c1b1425798362ffc2668c4a8433120c13e42019fda15ea0c1c10709ca0c9412381270206060c272823906c20e2c1b183df0cb20cf486e843306fd060e1b092628243060c1f2410780ba139412382f505fe041c090825704021b0c10c8147019a481427281fd0876127c192824906c2498c344866d094e100c867847f10761394138836124ce000210cc16f077d06ee298858702e2125c0dd420180ba1394083825705fe0bd41b086890cda2e342c3820108da03348e5849d0afd0806100832903d61d8a083c4e505fe09c402e824904820d840fe838b0e9e0fbc2628107020608641f183b907aa0e84278843f09ee160462287d113d611a66af8f9f029e3bd21f1c2190e9e0d84931846908910efe1d183b88433139402e874f07de041c1c58271049207f425088210b420f8c1df821907921b72250c38b09ca0d8402e874f07de040c08382410492131413382ff05ea09c43db83b907aa0e8c1d084d309421602269d26309a620ee62287d19886185c61f44d38002097429a84d313d51ede1b084e50d1219ac931922d08d242e431644d391723d9481b903f006a134c77a474f89ca091c0168126846b0a4411a452d89462e32272c3611f464392237d22b00ea010c19b43538d4606bc1a9446d86c6482c3b14469911643743b144679daa069c1a940fd99c6364c6638d0f0f023634002c0fd00091186427815519d90d5e23087d108e6119c2368d74856b478427287b7107506361ab8cfe8117022c3c084531ba23154234818d1c790a9e15382b51d1911a672984531ca911863e8846f08d211846c9446f9af611bc8364423805a108a0fec1fd0e9e15a45494099813214b23e8c8b50fa2118c2328d968fa3363c23590928c6721dc67f418383060ee21abcf1d08ca3c2a19ad0d1245e478a0fec38b06c207f419a90e5066e19bc33980430ec90cd60fe8361071609c44b383e683fb07f41b0827f047207f41b0838b11b107f61b0838b05ea07f41ab833507b22352257d0d11d3218ca0fec36107161a347de81fd0797172c34843079e3a3c2c2578dc483fb0f64123838b06c21a243378331024e00b422281030492))) (q (ReplayFast.packedGroup 6 0x230400641698f421e7c37481671e763dcc7bd8eb714de05a2023c12723560884042804704fe48b41998666808f477c0428221045e0a0490a83e90cc218f434885870cd20b9c11c8321036e0454137868d0aa2011c55341478c4e069a093c1272356051c13886cf0cd1051e0098127038e0a3438383f50bba397c8fa91ab0b4e12c4874826323221fec04291a9028d011e14e871b0eea011a0a3cfbd0ad209bc334870302863f5c24991b2824f093c00d8053008a013c0258373038e0e240a3851104124744101913d0882049a0e3c221052248b40e3414786e60e6c127804b009e0114029801b002e1c1c3d882631fae1af46e491b7028e3ef4137852701e615a415a814d13790dce334922d04de46447de424f8442004c12742c5816e02d41da41bf83ce06fa06dc0db058a202a0dcc373243905a636a874d0a92138c0b481b8879307740ef874a8693433417f88470c9905368a18349079205340ab8ce687930d2442b8ccc877f1f5c2d543a5a3821daa1d0d0f90e0a347a1c8c01708450e2e31b84a484b7111c22280b904b50e166fe8cbb08a637ea1bfc9bd13fa10bc4f04365a31248bc34a414f9d8e053c2298eec85ab0b547e0436389de19321b0c6051ca10b260158017049d087673f8e79089a39ea02dc05b04390a167c389ea843b0874164828486a7255404589ba869b10bc442433d9cce467c28d433b8bba2162199c6250c4e448a198c40521390cbe57081f912f10cb644689b68653380c3c490f2842f22742dd40cb8816032a109c40b15f5082e20e8216819710bc29c82130eee16443cb820b0d29026636580cb013214ba192ce450be50c3601b830b9c0a18744074309809e093a16bc6450c1d082e31a860883a310bc656413b8a4604ec36941cd81e2001a00ac203040e00520d8c5090cc100560d89257010e125400a409f8b1a027c3e1418382e60dfa067c58702ea033a065c0cb092a08b424a84ef05ad05c60b881831d6105c60e681d11de502862c6849b02e215f204dc503006d020676a83171fe5017e1c3828b0552082c02f8317046d01761c3828b0b66028404d805f01020c5425b805d069a090424a862e85530e1c145806f0b66017c04080a1062a12dc0b582a8814b0a2c05242358c86178c11a40c38936113c10a86710185082e145835d0c8e0292102c205041504ee06382dd02750c1e11991ef0be90c160098b3485a7270c4e78407136d041e3f78106804f0064013400b8676002a02fc5e700bd090e0e88242857b0f0415e40b38c3a02ca067c2d30fc5030e06783c90d65009e01380c285eb062442642db83121362005c2cf00150aa607382a885ab348c2298fc285a7020c043857c8567177431887510f890a3e4008ae684ff1064208842c84fb18ec3e2420b8416142213dcb8916ea10bc5c94257851e0dbc08980308493160c2bd4247842e121c01b42418c961924066423980960aca11ac67f25261a5c30681eb0f71004e82f8365256a004a10dc95113ea22c44ed42198efe153a107d07f105108063b383f3230d06fe52f86c6837709943e48862834f1af433041a38b8a1f9a09fd1ad027e1a620cfd0e1034616ca0c7c7d51c9a344c0a58ebc8277142431641238d86086c018410f8b321f7408783a522b503d613483a6818b07e406240a586f20ef402ec37903c60dfa023c53b182d004e1b28012808711843198ce2802b14243324013802a004c1c2839107261a3c02180a5080a017402381230a2a451c20b840f060611d4043841b066608bc3468551144a2e144ce811b0651017612485f90ce60cca023c04700260e4c052804300ba0e148ab90bd0d1a08440a184832371011e052813b002a011c20e8f05049201c2052c01307260e14021801501ea0e44347813b014a1a24858866f066608bc5128b85133a2e4408d8241081a2de2052c515228e135418186ad0ede029400c807081eb42c409d8013070a03d2083c9af031e26da07ac10716e9010e07a90bd00260cb400a819f00860f3c03a419f80260cb41c9870f00e204ee0098015033e0e441c286391b9a04ec331922d06160cca0cfc013002a0e441c983850e1e04ee31c832f1b99011e02386cf1bca01d200ac12300261a24335866f00ba0e4c85e839110f60e140cf8073002a08e411a80c7028a0bd200ac05d02760ccc3878014833f09fc316822506c209ea0b2c6c9041a176209dc13b0c5a089413b40518bd2014209dc2d30609048e01b887110f6004c1c2810797220c945c280b3171103d602e8013070a0e4c18640518d86041c04288d0802701448718012806b345419e8f92802b0b5487a82768027014400986b7061243543518123047206ec2f3801502ca03d431583f9033e04ec331835304e227ac01a8c42833f0fe444a40f581ea1a320b2c1770b0e14c4251857e81eb004c028830924061adc091801502ca1a8c0dd811521aa091c124823900ba15442b4887b027603d4839816b01524714248827d043206fc23e819f03ba22fa0cfc16502d641cc2958c45188620ec4f588bd033e069c62481f91791069e12b84cd03f22e7a0cfcbf516aa303c09a830681eb004c86a830900a21adc091801510f615a435181bb04921fcc1bd819f13d603d423e8201238103d63f985a1061215a435b812302ca435412480f500e6121416d849f09f903d6901805d01ea) (q (ReplayFast.packedGroup 6 0xa760a6895680c30234030819b0dee1c7a085c7231fa2042a14dc64506b90a3e08d81191565034e06980d51f190a36131897c84f3154414641518c8643e41cc8d1f0b2219e40a882790c1625d213cc56922d10546823897312ee25c40a882792201032e33c907d01950a364b9897f12ee25c413c826312fa073c3c4877323d2405420291ab12f109e64b4875307124b044ba426b80262c241358a99183619e494b9105073615444e68ba516a2302409a861514920e549608c1084d709ac5d288fb183616545bf426b96fe09e41358c1884f30ba460880131612273407087fb149109ae1318c1a84af166430582e50d31094664887e9111100c605d81e5020600c2127c457006d092627d80cc844f117c01b422388ca00da10fc471006d085e0098128841319e468f91a10d2d07b630b85bc83b74a5c68f90f9074218442cf922108fa09e20e6c3c51fc2196a0e3c5871155067608c81f5033906be0d78669038309bc34641afa3e606bc2e8858b0d1e24f42eb841d0cd20b6414d83010d0e1a3494b84ab041a19bc13a8357000e07741bd8b74835f06bc8ac81c7091906be2e8858b0bae07040d784aa838345640e0848b038f09d485e41c187e2432a0dfc5670655065e4e389ff0a0a27ca081c6710ce6044a024c339026a112c024825b20de1114275802d02860632024cf1522ca1c8c4568fb11d3a05546c2402f809200bc0818196837b2cb430b8b288367159c3fe8513041d065e0098196835b25e44bd861712f9065e59c8b3b0c2e2cd2017c049002600bc0c0cb270ff62b520a8c5570aa625da017c15104d6451c1af804906ce09b41288013030215442b3802f09fe065c39c81ac805f199c171802f04ca087c24341ad92fe2b043ed8b1c832f1de43c68217161225dc58a84ed24a10606009815104d6451c1af804906ce09b413486870cd617e40c0851d042204a40d6916b09120d2c0cb41ad8a3a084409491570286065e0a6897e8303199c017848a82a3012400981031672004c01b8619166901261348c87009104fe56f8b2d05d229d2024c367002606041af8679037600640158227221204fc0a88abb166225e4599861b006e341c5948b17009204ac1978135159e3b34108929b1c3905460158019032e00dc68380490256054430b897d157e2b945968b1b03f204d45698ecd0422136c70e4151957a25ec58c8151026a2b447668211015638720cbc61d0c322cda0c0c26b0ead0546571897b03f22caa081c269190d00be35d802f07ed03860f980e081bf115484f409f8a8615247904053810e037c2008053094a02e406481b080a7037c334830102a2014c081809f0302100404387af05fa014c2b7819700260e5c348419782a2014c2b78103013e06042008087032d069e1a08c6e832f31843ae415181be17e4311866080a717742fc85dd0802021c029868f032e069a029c0df24a6037c0d6840109ea1b7c8fa92c10206065c2fb80530706101411c822f013e021c009875d04e215dc13781b303da07bc5c78b851052154429c815110ca0a3a0d9c1db02020cda0d6c0df0cc1069e2bd85330eb9065e18085750ad6321c06f86910cc2188c1588627010e027c2fb83f300a6004c0b484050b2608e4117839704de06dc08a868d0aa205420b4c3150701040e06f80870cd219846e084f50c4617dc2fc92a500a6040c2c18575039a1752081c7bb049208ec2cb40df8bba46ac06f851d0389037e07d80df0cfa46ac23f868681bf021c27485dd190e46ac95283f300a6040c0cb80df2356321c02985dd02d1065e2b8853682d3065c18a8168832f08ec2d4416984460c6206fd1ab0206321c06f84e9254a1774029822f07e6027c04381691cce142c2cb80cf0f7e14dc5c28b89144a2e3c2a986c515a905ee916866282d30fcc2ee8087020a06cc91241479fba35ac828905920b61a9c80b410381f617748d58c8701be027c11d852108fe014c27492a5010e142c06784c7020620441438147215e2e144ce8b89144a155c2704147a3b21e8c346410382f60a1c1d540fba35617740e240df810e177406f809f0e2a0a1c15140df89d246ac9528575190e014c11782cb07e610142ee83ff013e021c06381df03d2166c7eb848108fe037c33186390c4e1a441eb810301f61a1c346866f064e0e040a38b89170a154c5c74147828e06dc08a8151970a4a3c56a41478252049e1a0875e820715cc72d40dfa356321c02985dd0cbe1a4431682ab21ce003418a819704ad027e8ae863b09e646ac3308663254a167c25c4069838206f408188f2809f28a415e81f51789011e33c8a5f037e1d2a022c127001a145404f8741049d0036006824f008a014c00d8127008e147436f8068808f0034127804f0096071c3d88127051a006c023804500a608bc04281471b9245ac2a8806909fe0eac0b78435036e0ee40f78c3d0b761e24394831d164d01a63958486808f051c034400d824e17ac2258189044202148d5841106e203e40238fab0a42143c23b847f0902071c146827f02e60eac8d883690752070c0f58175028e003432f91e2801b193c3ab8e3901f6003406f86210f421e0c374816702a229bc4f541519e563ce46e38f2f1e7a137c0d640df903201644f5883902ce1bb40a88ee71dbe234c06f8cce82a305440a98d20801b05a431090851c32365c84b8ff91e42) (ReplayFast.packedGroup 6 0x10a06ec5dd0c360ba481b83dd203d036e205842a81af15942b1826a814318e405040d5a08e06ca068c1af0cc1009e01580268197078c0dc40c38722109a060c61b13b101462f18050816b047466a40ad82f6321a02bcb2f0cf244140218057165602b43528b2e815f190c84886a505120822052c3a1074d015e02b835f0169015e02b8b2f015a425402485ff256a00bc94b8679157202b459481bd0c320bf457891470cd22bfc23f847b162a22441358135081a3b5c3028f0280af015c5974089870e029202bc089165a015c0564089808602bc57880ad01822ca40448aff015a21e40618b1e8113140c20488690f2a1e643c986350eda1eac32e828b05ce18bc450848f011212ca060d095015902be2ff80af07362ca458a8049015a08f494b867908960a4c55c81bb11e204d476f82450f523b44241847f19fe037478e40afa52e012456f80ad0aa209ac40a8aff215a1d4c108812909da31a2056cb2f073619e402480af015a2cac55c8b15112204d495a80c104de321c0de8c80818302bc060813f18f103061b380b5a56a2cba057c263165d02b643c8b2f0c822cbc32190f907320f641cd8adf027e2ae40248b15026a1cfc1e240a18cf6337414a409f831a052c75284651d25023e045901a811b3dac135404380262b3413580431329022e39787791c0d010e7b58b86806b19ec3449169006749fc416847907e2176a00fc599226a02bc2cc874b011a09642b385830cf23ad4883808f003e4ad4659836b06be1b1a00fc01304aa16640468eb5006a160c2be80331b4e496412c85670e96023c06680e9111e03bc20a87dd0cf2007c12e88990c6a441c05088a1036e0fd40e280370116027c02180ad12be2982056c6190c36298a04fc08b036e01241a9893b0436027c0f689428143160c2cc808d1d6a09642b3874b011e19e4883839b0d8d023e0f180ad14cd00fe30d8036806b16642c184e909de0432019c2170b0600cc336888f034a1a42019c033111e069487140338066069496040338cea0e94338808d1d6a182c2cc86990312160c83c8259220e16b42be86270ff6126c8718393072a06d41c680a1016a147c16286570292007c0959225006600dc1af8171006a22cc1c282d5052e00fc04786c1029e1c441618d3a815f441c06b40a184ae023475a85830b3215f429a910701ae182c0468eb509de369c2cc8583014206fc294408d8736023405785990b0603041038e4301e603ac2b38899006e043c10540c183ba441c6d385990196024417284f501820ed2065d1070c1619b44479217112e182a060c6ab041902be88385990b0602bc2be85790cda1a6490b9186815f166405791070d36182c336888f242e1f12057cda70b32160c27a864b057e043c2ee80af1c86159c8fa40af9b4e1664003809122b6223a04fc953011626e2046c5990e950166120812c8093005402c89750b0a23bc4b4401592d625fc1468263002a027c4bc401580221d0402c4011802a25ec024896d002225e44b9833503a100564b68011002a25e2024c96d002225e44bf8049051900464bf828d0c3a004202cc97f00b225e4883896b011a25f404fc01102a206b2046c26312fd01664bf828d002a25bc4bd805912fe4ad41b3896b04f24a5a02cc97f0cf2341c4b8896d069a25ca024c61b12f60056035897e8023441c02480150ace00444bf401592fe25d433c86be8023004400a897a802325cc008896c809319e434380490aa225dc4b8896901461c1c4b74049842225ac3a98c8c802b05444b54011819625c2007c42f009100368a685f88017002c28b866905fa003c078800b0b120f6c2ee85170d2249d400985f7233e198400a8413036221bc1cb81dd03b20032007c5dd001647fc01486b4801b189c0b4400b8b4e002c006866324ea19a42918509040a0a8c8ac85dd0f4a4522005c00d24ea19a429185dd0bee321c8ac800b0d1e162c2c185c90b9a132c007827300221d5c009885521121a1c337875702720a7409d837b14490046643827304d217742fb82b30eae242c060801310aa4224093400f801a002c33485c90d19002e006866324ea19a4291850903861d5c2ee8c8722b238e442484470d220f5c07d863123f607fc8c8836d06de0fd433b823f07364284005868520d5002e40c91590bd6193c2d6868d10a609cc007809f006e002c23983d319a21174068815305d64152005c059015e036c07f801101aa0b1c366808d0aba15140058d3681ff152c6b7408d811a2fe206dcd4f08b63522046c2c701aa0bbc0468a54815f02bc22d84e31b3502be6c184df1af9027e01b809f1c221174663409f88b611cc65f400f9032051c04f80af1b86003c70b40af815e04f46ca40af80b2090c05784e30a923b6c67d80db1dc902be80e8f1120ee3dcc16380d501fe02ba121c0370486407483b82671ee5090e54a845f1a6a36246a682cf0485099e163824381aa090a09ed0830249003e6618e0f001e37ba04fcf7d2042423c70c8ff91e42421484b80d509ba027c09e423f801a456401440fb801a17742fb9159038900362ee9275001a03ec66d85f70a3a014c31e886b0642160c2ea8303047d03ee07d800d9b92478c31e85dd0bee45c46438631054a003411c8267045e18ec173801307ba04a4648834100ab315474180551cfa0d8473d42a387464b0a0bdc17b0f89)))) (q (q (ReplayFast.packedGroup 6 0x1ec0cd405980fe016403b8013108501de02c809100fe01ec03c80cb0f99016603b8013012201f402c80490fea066437990f109820c748a887f880b301dc009809100b207cc071805710fe02f437c86f70f221d1c78f888305ce4a5c3348551123d01f603b809100f201f414f871f0e3a1bdc3a281990ba61fd203bc07900f601dc048807d022204bc14f871f0dee320c3f2412f898204f2088c07701c7024403d8079019707cc08c8193013b1bcc8788e3680ef004c048812d002a07cc03b887f10da03d4430855d0272219a048c0590026204c03f880d00f201f4150822f0466321c41b407f81221bcc878801300fe016441788731d1623da048c01300fe016403d8079105e21cc64188f680ff01fc048807f00b204b4009801f1026216c02b819903ee1bdc04e874710a2032a03fc12d00f601e4088807f1176320c08f868a80ff0444071812f025a01ec03f819903ee1bcc37b90f10e8e0c7474583cd078e08bc17383990e9622941c388ab058215b42b585c11e71038e097811100f601e409f872f0dee038c0cd413f81c60c7a097c111027e04bc492413f80f20674404412f915e0e1c6594111825a016440d883f003e20d433c8825030a1f1a071c01f0026015c08c87f48197066437c879100261d2c2c8886d0aa639da04ec01310cd0246009888280b304b409f8059012219e448d409180b21fc402c89151236004c02c809111ee061443940978f6a00da04ac11d04d501663fd8058812301643fd88c280b30164457407780f201f4097405980b201dc03d807d012a3b7404b809d0e96347c92c86230c4e3d5c06582c501223cb40f0807b00fa18ec25e83ad1eaa3d2c2d888c510960ba449040cb876601dc066833900f601f40f08f4d05a2038c0738347068a1c3204ec097012a016433c809d019643e403e807b1e9e07841ce862323760eb47968f4b0786227a065c09500b2025c04e869300fa01ec7ad862d00f601f42f184b5114e3d443008f58813b3b7433c862721f207ac8bf8bc6812f025433c8059012e189c68f90f90b8e2f1a04bc095012e0d3c03c807d0e9649640f183b506be37c204ac059012a025c04e805900f601fc03e8f5305ba08b403f807b00fa3d4c02c809d21da08ac1128f490c8612d433c807b00fe0e947b786051eed027602c80950cf2004c03d807f00fa43e404e8f531ece235c312839d044246ec1d68f431e723d741e1884510b608cc3e588c8813b016404a8097835206ac34840958cf201fc03c807d1bea206404a874b21f204443128252812b01e403f807d1bea20640a7921680b301fc04a807900b2318a04ac14b012e051c04e80590292078404a8679215a1d2c065838a812b078403b8151012a49ec256816d02a5054603e807903c2061c6dd8df7216e05444404153893208da0a4c627012e347c0a44097813a016403d807900fa025c0f281eb1032372c31390f90b41025e04e814700b240048678819243a044433b85a300f201fc27d84f70bc638547058097096905462a48912828f027402c807f00f201f40a38df510320dd40b7902b1235053e1af8dfe828f01640a3814b9dba05220a3c07711420a2c0f0816f095902761ca92c0812f18047094059872a4b044548149028e025c04e839500ee4384145831706fa0ec402c4149872a4b0448d405180a2113a0a3c1ab215504fe87183891152007c457413d8ff2002c401412f853e1c64419412d825e04b209dc58921bd04be902856703fa01ec03c812f10ce1f948eb8e6d104904be902856703fa154409c812f23ae204a097d2050aa2159c0fe8139025e475c3e3412fa40a15442b381fd027204bc08e9251120a2474415413982721bcc3ba813b023e14ea09dc04924d621b209cc07b00f2320c0cd811b009104b60968013120a21cc3f88f6b11ed04be3bd8731203504b6883812d0fea04b4009812f123a20fa097c883120201ec03c811f19061bcc3ba92090fd504b6009812d123a04bc41f807b00f207d408d81950de61dd4904819d10d904be03d807900ae39b441a412d84d6004c03c8867033a2474412412b95362e140e38c16824f004c56140c1960a21f450840bf81662bec20488690eb6030205ec199102502c60428087017a02fc05840058322393c7cc8f9d1bbe3cc40028f96821f03640d0410d83be0922046c607011903ee49f828f143e047450340f380262cea078ca69023e3082074c619006d02964ce809981d2098c4cd80a51322263c04c899700d61d044cc80f3131902664c980f104c6266c94b8551131e028c4c68099128204bc00982f518e9029615b92968133098c4cd80a5133203c44c880fb006e10bc2838099215a26341aa898e8133264407d80371336141c0528999085e19e41b285ad0132149465540999336256c01b85590a0e16b407890a913123aac3d689930eb20cc404c40fb933603c407d898d21521d0485689890026265c4ad804901ff0ba474440fb814a26644c780f38a0a03c44188553132e17742fb84050a7213243bb848f0d6248fc8f140a58736190c1ec80a481e303c4079899a81eb456466d851d217a411c2b38275041e06ba078c0f1132e187430b803713320f64823899d256a3bf4321823501ea076a078c01301e20122079c263133903c64c791ab080a321c11780f10aa24a5c4ce40f1a3e214e2074c993003e) (q (ReplayFast.packedGroup 6 0x9bc643400180ca1a24335800d0016399c1cd84290d1a17dc2fc8271000a15a40a1847f00060002012d1a91045001601286890cd617dc03285f904e208bc006868d0cda1d2c73382f7073600d413283030602004c17390950016036c3a0847f0152014c03080f904fe04a42148285021206444ab8c91000a0154027815500fa181407e40f98d1219ac2fc9095227d018601290a30b0204440948163231e3e1c02489d5138e255c08f806112c9036e03b868c80cb46ac032866908fe01de005856880cb19a4343866b0bee198c8f9824b1cce004c03280db244a00b403b40db80ca1a1c33582870cd217dc202868d252e198c93a91f304e608bc902839b1cce004c84a800b0e060cec07c852701b647d4839804913aa27ac21b876912ad03e634691f304e619a48b486870cd617dc2d2800b00ca1c0c7338663212a0cec14391130cda4a5c93a8269240a0cf4466850d0e0e27ac621817904221e2c0c58a5881b73f5c15c8145029901de84a841f06761c1c09440658d0e19ac143929724ea47cc125868d240a0e6c00990950896451c40f8443025a070c0bc806502520114191406581f219a4343866b0bee4254889868d0cde19b48f9824b04e64a5c1cd80130bd6193c089916f22ca019440889eb01b61e0409781670dd61bbc3c787250c42353c6908d6f00ee0bc2097cd011a16055c66540db81b604941a08c5481b71e2c0ad80da825b42541db8053227d04460bf838e818330340608c2f025a2ecc61a801302222c62096d1071869044633c818513b90306614801f186902fe1cd812d175203045ca80bf174e186c5a18111134102fe0608b95025a2ea409780bf175504be0358baa818304b45d480c1175502b684a80ac825b098c5d5410f826a1ccc3be90fd1f5e1532010c31f00421c9c2c887331f961a62060c44b021e2d9a05fc0bf018104460078ba0817f193c00f80be821f004c4d08ad9172a010c0948a27055a1464135821103ea31a2021c7fb0085039e11c80e7249617f2056c01304fa02b46438045025102b68e784010c76473c2ee9275190e17dc330810f015a1d5c3ae84bb09d21efc2bb81e700a5043e2fb824d0cc1040e0098b1080b301640eb40ff80b21b4206dc1591cb9035e2c585d081a70ba48bd8e7301bd032e36d8409042500461318010818b01fc04e80c188963ea205fc01101222eea059c1f314a5028e4f48013164a30ac7b58c148123441c03f40118022004c592809d182a102c4f480638ac637a2008c0a30022018c13589cb013a018c03f80b30c3a19e406b85b70122481c173822f00de2df2031c5eb0026027430e844b00c6162c2c48a4702522fcc20e82db08123a4a031c0b311562df2008c0a30022027420580b30026018c05f80c113c60b6c09b894c8183027420589c4817f102c18540118146027430e844b002600442b180bf10fa284a05fc09d0ac602cc30e8013215a2bf4194813700ad02ce04e861d00fe004c05980bf14e60ba403f809d0c3a102c3cd85ee817f027403f861d0166102c05f80c10f321de404e90eb1539030606d809c817f0274205861d243601fa059c013160e03fc54b40a3814602fc04e861d002602cc5d18add1512102c18340b380fe02cc33c80ca8167027400980c5018202cc58940c1a40a154404e80c120c10316062809c8183027411980b3153902fe051809d00262c9460a8bbf154a102c36c83068147028c5df807f0cf20d9c1f08b8a814702fc060809d1746102c30e807f134a158c37f8a2b215a2e7405181371771030603f86790182032e2ef8b7c8183027403f835b0182031605989d6818303047b58b56818301fc04e867903e2102c90285510c3a17ac22586ff0182295c85683670e12149420e9028818301fc33c809d0896224409d841d1e1604d452983670ec102fe04e861d00fe19e40098b0715ba07c4902804906ce0f6417c80570aa22c8c1a1813b017e030205ed29700fd027603f8043013a00dc28c8679220a30ec33c8013164a2efc60a818513d10276131807e80f708cc192404380fe00dc33c8013220a0e6c94b8d070aa2010c56e8bad17462d144d28bb91c0e4ac43b885910e663f2c3a540438cf2341c1cd8013008602f403d89e51396278c4eb87c1021e08d44f390191062258c856809c80f719e46838043017a01ec1358f6b184901ee33c8d07008602f41cd8891220a193c0fc8185169e301c5be80d3026a1c1c63b8fcf00f631fa05ec6791a0e0e6c448801316422c4c55b8049026a320411a86171645010e33c8d07252e15441cd8891220a004c0218b13160e015c55b8049026a07e456585e1017a04a410884d71c3902f602b88750e0e46ac57e827f0a0a0e6406240438cf2341c94b85510736224400980bd008602640c28b7c817b341c1cd91050c9e17840658115021e1c1c8d5909b04fe0dc41cc817302061e942fc822f0222047405e826a822340344b1410f85b6034c5298f6b1299032e06580d301c724a44e240d393962d3c523808d180d032e32787071d7646ac202827f138a0e6413589cb017b01ec062409d97ee27047b58bf28123141c1dd407f93d630b460b80131ed62c9a03ed0490c0a40d203dc26b17e6141460a40798ac600da03bc10f01a637aa02ec05d0551016602c812d0fb2004c42d8091013a016409687d90026216c03c80910232) (ReplayFast.packedGroup 6 0x3841cc8b8505d220f454d414b8012004c5888b5500a6052c05f414d80a600240098b1107362d5409d80bf01ea052e4ea80bd0b5d05261418e368173159c82380b90a3e1e9a0a3d0d108820fec022413f825231a41a0826309b504f602980bf04d6036c7f3413b9392014c05f8013160a38dc60787290cf2002494b826b0aa216da09cc263181d014e1b380528123004c04841318c2e31d2029c01300a64ad404841058466002a056c0330209027e04f8033014602b41bd412f80c61bf2096c5fb0d11009e1148026824b03a492d40cb819623b2083c1f500422b0204ac09500ad010e021906f020d048e09189f701d227ea091c0b50659044e01582c900e10446088821f0242093c6b84111822235ec01b8d848223088c0679064820f35540218107206d04260518ed4805b04740164107843e40c206dc55b0aae09aa04fc4cf018e440a04ec04f09a1010e0218227049e3562021c0db1abd000e04f80430005024e145838706fa02c404980a905161a8410a84f5070e027485c804f014d024e14588e9042a024c02a8314820b028c00140fd8d2a1a6431a8399039903e6762800281cf0e24019869081bf00cc85540dd814600cc05940ad8cea02b203fc07f05a5035606a8f9507da3bb2062ce83018a39e48378e7b044e093c6698e7f01de00f2062c121018a39fc2758e7a81b7033c8214037889a00da06ac453006d033e22c8036818b114401b40bd8aba00da05dc42f006d02d630e8036800715ec00140b38afa000a056c57f000502a60be8002814705dc001409f8b06000a04ed195053500161ea80048133002c60f406587120192048c129034d01fe2f5810680fb167400140778b3e000a039c0090ad101ae280803680cb0c5c0c1406182ea000a02ac4a30005014e48e8002809f126c0014047845e067a022c5790005010e2cd80028067161c00140318aaa00da010c11b24d6155c6c0401f8b72000a00bcb3b13fe30dc7b58c22802b4a6c26d80ab20320cfa008c011176a098c5db40119346005401b801315b600445d88031017d00560098adb002a2e6c0088bb1002e162482385670a2603540608073203205948568a86802f00545cd8013175e2b6c5b487071346084445182ad002d00560088bb100262b6c4d180b5017d004605f801315b6401c071400fa08e0302006c5850005002600f8003812200240068001177e00445de839b168a000c01b89a50c36003c5d64011806a003604880550013004c006804316420084004803324c500260068b13000600dc1e0801500122adc0218b21000200445924021801a010c5908001164a000c01b8b13078200540048060802301f45914009808600340098b210bba17dc009800d0012010c590830f06260c4433a85dd0cfa17e4285824504a50026009800d00862c842ee867d0cee000c00483f50e0e2b2a006c07f0cf200440278009001a008455081370016061461c4021801a013c03f929700420004051809d00fe00240358045026e2a7403e8aa2808b4b4404e40218736002453e813700c9003603f8011073602742258679001a2d74022806b16be2d5c1b2842f01b90036006807f0022013c33c809d182604742b18021184d0036149804f00fe0e6c04e844b0cf20f040048001252e49d405182e900ee011c2ee80c500a6438c0d18e67256a321c006881704de048c082818e80fb186c007407780124644062404f801201dc4b1807f0022279400080a3009e08bc8d580df05020264383820080ef01fc008909513c9019633c8b4f130a06145ad405380fe1bec95a40098012004c048801500a6258c02189e5129a272c3e987a880a700240218091129a004c00a89cb00ca154402986c480cb00244a680130086279416d81290122269400089e905d201dc03291f280ef42ec03f406584de31b2031c40b006d0026004809c808b2d740008b60801302f4004804500ca07cc5238f6b00c50196004804500c602447b580be808b02440598bac8013018c0228013025215440488009180e221c370815d02c204c403386fd080a11ac72e9163013d002604880130252018c02280090aa20d7c03286e102ba04d47b58b4e80cb011434e40098896393c255916300ca334c86190d900120872032c44b00ce48c48bc86a880c7004c509806305b604a41af8c6e80c7004c589855d01222b7450981f3156e04d458382db1aae49aa030cab7026a15742258687100e19ec30d8b2280ab010c5dd4053845e013e64389e4808b046408e8a468087004403f40318816018a016c161110e1b82014c26b0f66015a005c00b0736004c5858c0b00524a5c525856908962e040218263183900a64e7808d16a5005e0948c688017007c609400388960272000c013015a00040058003100a1b9c38a81d280070004014800103d607a40f280bb1cce002c3a084430b42014c00b802d0b2e43bc094803123b22f82000cc8700ca4254027874101ce112c00080030bd6193c13782710d1219ac2fb84791aaa40dc0928dfc8003321c032800300020e6c1809095001609bc34492b50cda19ac2fb8005009e1d040298211008a428c159404f80ca01dc001400583ba418a001c1c123e500060008077073645bc13187410736019418090630176078c2218c87002e399c0098065212a09bc344866b23b217dc0948045019e0aca000c0650002))) (q (q (ReplayFast.packedGroup 6 0x25494b85510cf216dc394831d03f2046408a80730736224400a802902b60d645224029806601d45bb90ab0e82041454040158012004c04a811d017e07e408c8115039e1e1c0878a4500ea2dea006d29700e61544009804900fe01040a591d5023e252c0068947002a4a6c84a8013252e00242a880490296020c8ea811f1296251c00a929b00521414413815b0cf224ec17480fd014a01f403b854706ee46ac64380cd08fe120c01a80f6802b052c009839b0092047c0048029252e15442068831064a254c11980af067d003694b80730082052c00980490aa247540068741009e1ffc00a88ab0149020e0a5801102b205e43e0407f8026012400489df13a627c43e0811509b6029403ac0330012007c05183890792059a039c073252d01c60fc82cd125d00b60fc802c80d301e46f44061810a001c17f82df0fda05f4086836301ae05da017c56101290066017801880bf1a1400c403784ea006201ac26f0031008e1398018800f00d48b4867b006e056c0c381771a0e17142e58147031a001c20e85e30d22008c04e404d98e60134127821f19b1013602f8ce28047008c02682af0185017e0678e9c80ab07740b14007803219ec8b4803702b6341c0c381770b9617140a38175118e09b4075861302c2001c3388002806f00dc09b91690cf600dc68385c50b96017c10382030bc6191402a860d21a2037202fc083010e02ca02ac0190bc60d7c009867b0c8a015430682250fbe12ba01bc0330032060c1af8691071200dc321817e806f004c5c280370149015633d85e305ad01167b58b5880873dac008402381ca46ec011403d8ace09aa01bcb891ed62b52015c0e114a100661cd8018804b4abc0c940198032050c52f8061004a098c346802b0ace00648b2872300260d040b88e4e8057009493180010032004c45681450286044c06382fd06a1009600c81450192050c344867b11e2031c326802b04ca19ac012835102f6232c316402580321a340098025115a05140a18483018e05ec01586890cf6099413b91ab0591009600c868d2432004c08092b5115a05140a18567090a11f406380c90056326c01b839502de1634344867b04ca19341288017004900de95a8090803300f400c8013256a00dc02b8049163a2b0458881f9026a006c0838ad51d7e164450e838902d2037402a908c806f006400992b5006e27cc4ea89e10f820d04020c0e7014900de95a8037256a17947b58b54807b004401e92b502ad00f62f292b5029d00de34685510026303c0478b1c802f005c0cb850516062fd47b58bf8804b09ac0098025012a0982012c01300ae1a342a891d48037045c40e4019a4c6004c34680190252159c00483410189006600c80092322267200cc68d0032006c02185cf0b86004c03080248037498c34680190312004c00d803d0d1219ac09b85f7006e3e1c7db830900e100de34685670082025c01b851700fd01068179025044e354a01bc68d0ace16b401b81231abe00ec06a403d8ace10948c49288806f1a342b3800905760dfc812401b8032006a013c16b088d006e34685cf1936498c2c585670d120444336804480331a342b3926304b601042c580090026006401e90c3016e03b4034839507122a0c13d81fb004e0a4200cc68d0ace498c12d80410b16004c00c838900d2173c1038c9b003600dc09090368037019c34685670322093c81740198d1a159c004801904e216fc931801b088a04b413d805f20490066004868d0ace019c00c85c301de01d400d917d171246ac02f868d0ace3bac816854903210066004868d0ace01042c580130032491c47991391f6e02dc0348395052246ac164818e80331a342b380410b160064704869080331a342b38041013606544b38018813700244ce40198d1a159c020819503de436400c81370026326c004868d0ace01040338551170a2a0c5bc81c9013612a41488629005a467459d419580124a240db885d09522de2021c68d0ace498c021419383f202fa0c8d025007a35520a4c16d0291011686891890089063e0e48a82813b003404e4027853208ec013418d8cf6097a02fcb8500c62e42029c05300bd062e02991c2830f014c8b1418380a646ba093c053024d02be02980ae82ff014c104417d80a60d22044c05301110176029805c82f7014c0ea416b80a605aa0bcc053108105de02984aa82eb014c380417380a61b1a0b8c053113905be02988f482db014c839416980a643320b3c0531d5100460298010817f014c05f416580a628220b1c05307790586029820c82b7014c108415980a6269a0abc053135505560298ae482a7014c573415180a62ac20a7c053168d053602988ce8297002c4a4414980a6471a07cc389014603e209dc0490236224c07d410380a60edc0b58389077d027e0058a0e81031b9c01983890146027c0404101820223ca046c0631389002e02980bf01c209ac0fb839b0026002c108812901f631a2005c0530206004c00580e10cf202fc13581f7073604ec108889106b20122005c05301c2040c05f826b03ee0e6c09d808d252e08442a8814900a608bc13189d3002604a4643800b046625846468c69015e185c055414983ee0c74357872f07321e3434f874a82070e6c5aa80e104d604ec4ea860702050386029839b027602fc0048b5500262c440a68c230296341c4ea866f0292) (ReplayFast.packedGroup 6 0x10c402c86b900da00e401d928e8037000c13189f90132155c6194019800e006c00c8079017a302a00dc00304c6001c4fc4019800e0264000800b0006098c0038c33001b04d405d88870431002e001826307362d54001800104c60e6c02289868003003400580030002098c024801b00ae157c00c801f060a018c00e8707160601ac49791e90f11007e00182631621006e00180a10036007c001800d0092009c0008021083a032c0118687030e04a404f800b004a1504729877703e61e1450b8a19024a2832012c003003e098c1a040238252000c000867b00be41c4748929b01d202aa00dc0030002003401080cb083a007c094801b04c6008c8688341004a31cc74986ad043e335a012c00d00060004010841d003e04a41318b0306820a9a011c003001a0004010841d118e00dc3344021803e04a400d800304c6003428b85890f9e21bc01b90d10682013200fd191003b000c1318ad4803704dc00cc0490736000c131800b013e2b0458e8a1d03e60082006c39b0092000c131800d00ae2c4458e810703022872006c0f50005002e001826302a5001e0008002800b002c52840038026000c0068005000e012405289d52356464420289ed12ad001e0018007001a27fa003c00d0006004c0028019212a01244b282e913e6275411880a512ae0e24643822f000d0066006800302ad001e05180d2800b001c00280030e0e0292003c005001a000c0098049000e27544fc89c7081a04dc6888964800f004c0018049001a001400c89f913e627544e3840d138a04544f0883113fa001c00f80a48033003400189fe800b000c0098019000a0034024812913f2052c08f808d0036056c0b88c68803741143fe80b903be058200cc003001a255a002c003029600344ab8003001a004c02489f918a6271a001c01307360014001800d0682006439b8743003a000c08e800d0035007608e8341017e02545c287bd0732005a00dd191170900660018005023a00345aa8c0f068243f400acb850732464400b4005800a000c0068015073204541a08ad5005205a48b0801a802b0074002839900060454006833906822b542c583890216005459d8b1d026a008c59c801f001a009468385670cde3c841bc801900c23b6c3018f22804b02ec01f88071e2a173c12d906f1e3a33fc1118f0a80470034001834115aa0454003801e800b00340028015809e2c42002c00d003a008c00a8d07167619bc19c80b90056001c017816b000a01540c581dd06d245dc17081030ace0ce48b28033212e3c8484c9021201e3fe4273802502660bb4174805a8067159c19c916500663b943298f22805f008c00a85670056007419c9165001a00cc77d40158056007419c9165000e000c0068057005e05240be8b3b02a6327400a8eff006704d458e402f805e036c5824023804600ae006800306820454014c01f15a9009e03c80bd1609008e00e833922ca001c0068b3b16722c7401f813501763bfc0138f14803b00341cd8ac0803700cc07c4017821219d404080ac802b194c32880708007004c00a800d15aa006c00680b100260e6c00a801d05e600d417d808900ba16cc33a8673062e22dc7e484ad0152000c02b852b002e31ca00ec01b05160e1c1cd800d114200748528137014e05b4049401d803601bc01188a100960a2c00680b1073600740148065046e01441f983f9097a091a014c8a105160e1c058839b012605b40b580a700a645da00ec06f1142012c14583870d4218bc468816d00ca029c26188aa8037006c009801d002a003459a8b11001a005401480410c2e00ac8238b388083005400680290082011c027c5571639011e2b38cb08083003400a802b80ae158453b815305d24a7478f4029802600540068b11003a005400683050026007405a80290e2e31d2014c0b500c632a2012c0130736054409a8010803b004c00a800d0736006c53b815305d22b046438035163a04d463c872318d9006e00a800d01e5005600a800d00360e6c5aa401b9b320054006839b16b100560068015017e053400881350aae221c37087350efe05740af90fd0fb615342a781cb01b20b3c27180ff0e760e7a00ac00d063e005400d855700f21584396878518620c6c0068d07001e30dc3378b8901c630cc49181310be22a7c023812880370054006831f0e4e1ccc607908921fa036c6838b85073200ac3378108802b003400a8c0f063e1cbc3bc86e3026a18540ae8b8514a200941c490e304d50056045831e801b4a5c2a8800d002a006c00e91d5017d0076004801d011e09aa00ec6790281006e00a800d00120e6c00980570036054455a8ab303f20104928401b8026002402b8015001a4a5c2a8801b003a004405f9251021e1dc200ec0130012015c94b855103f20074582802900831dec3b987490f1220742c888510e9500a60098009252e154400e853b1609007602b81f9026a057437086e50dc61dcc3c8874724a204f44198a71013e42b457d401b961e2c6c7f48154802b00a400a800d0012004c04a8115073619e4448801b02b6027c09d811b003a059200dc39b0cf2224403a81270736004c33c81f9158e2b2409a801b0b2205cc1e48c76805300540098115073603ec03a8aae802b003400981150736047400a80fb00ea2cfa00ac00d023a004c08a801509b601d45c14015801a047405f80090026)) (q (ReplayFast.packedGroup 4 0x6c003800b1842037c555807b081a2e4c3838c02800f001c0058c4c8037007c001855100360074060401f8aa24a5a00ec55122d230842a98c4a803700248b4851d041e034200cc013000a005e0018263014227f200ac0130009002600980070012004605080028013002403980051841002600680050002004433c8009002a27d40c28c46802b098c00480050002018c034806313f60c34130401180020014626801513f90036000800304c602fc02181568017098c00140058002000c131800b003200440748017000a00c403186ff001a0c1c4ab80df12c9001600182631ffa04ac0024017802e04e400140178006098c4f080190022000400ac11d00f204ba008c0190006098c00080110aa2005c00a8c0f0ac230c436b83af153e34645fc40178022005c2ab85530006098c07a89f2802f000c008826313aa03d406d40118006098c000801113aa000c13191d5014a039c42f401584c62782008c0030016098c3278001002a047400e801107322e2407a801702e2056c09f40118022098c64280f51861005600180190002002c13180bf181e001400a90fd0e6a1cdc394874319e61ef454d86d704d5005613180148033002c0018263000e000400c801b13f230cc04c801d823a04d444386e10e6a1dfc0af815d21fa1f6c2a6854f01b2) (ReplayFast.packedGroup 2 0x48003000a45a48238551007a004c000801b0031001600a800b000600246108c4b002600040078f6b13f9000e00a8013002e001c00680010006158401640038006004c000400386360014001826300223082003c0670022001a00dc09523a9001e00a80130002006c0058c21000e03c48ea40078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25142 : (runProg 6 (evenMask 217) (s25142,get4 s25142 0) p25142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h106 h107 h116 h117 h118 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u60 := (R u124 Z3071 124)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s25142 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4038 u76 76),Z7636,(R u1 Z5 1)⟩,⟨Z787,Z4921,Z787,Z787⟩,⟨(R u65 Z1704 65),(R Z5742 u63 63),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z6996 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4310 u63 63),(R Z7825 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5225 u29 29) u106 106),Z1023,Z1023⟩,⟨Z1857,(R (R u61 Z6227 61) u116 116),Z1857,Z1857⟩,⟨(R u121 Z3057 121),(R Z7133 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4587 u63 63) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),Z5367,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2041,Z6764,Z2041,Z2041⟩,⟨Z3489,Z7264,Z3489,Z3489⟩⟩,⟨⟨Z646,(R (R Z4803 u76 76) u106 106),Z646,Z646⟩,⟨(R Z1499 u125 125),(R (R Z5545 u29 29) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z6865,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3719,Z7404,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4080,(R Z7728 u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4961,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R (R Z5782 u63 63) u106 106),Z1761,Z1761⟩,⟨(R (R Z2692 u20 20) u60 60),Z7040,(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩⟩,⟨⟨Z292,(R Z4376 u29 29),Z292,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5286 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1911 117),(R u61 Z6607 61),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3319,(R Z7161 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z472,Z4663,Z472,Z472⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5391 u45 45),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2075,(R Z6791 u116 116),Z2075,Z2075⟩,⟨Z3534,(R Z7288 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z681,(R (R Z4828 u76 76) u106 106),Z681,Z681⟩,⟨Z1581,(R (R Z5608 u106 106) u107 107),Z1581,Z1581⟩,⟨(R Z2448 u107 107),Z6885,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3794,(R Z7452 u28 28),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4120 u63 63),(R Z7759 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z5001 u63 63),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u107 107),(R Z5829 u45 45),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2856,Z7062,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z327 71),(R Z4436 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),(R Z5326 u63 63),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1957,Z6725,Z1957,Z1957⟩,⟨Z3372,Z7193,Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4737 u29 29) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5430 u29 29) u63 63),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6825,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3615,Z7313,Z3615,Z3615⟩⟩,⟨⟨Z704,(R (R Z4851 u45 45) u76 76),Z704,Z704⟩,⟨Z1606,(R (R Z5631 u45 45) u63 63),Z1606,Z1606⟩,⟨Z2484,Z6910,Z2484,Z2484⟩,⟨(R Z3939 u107 107),(R Z7523 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4267,Z7799,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z5042,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1829,(R u61 Z6075 61),Z1829,Z1829⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7089,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4510 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5346,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3433,Z7231,Z3433,Z3433⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4774 u76 76) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1431 84),(R Z5485 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2255,(R Z6847 u28 28),Z2255,Z2255⟩,⟨Z3665,(R Z7355 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4875 u63 63) u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u128 128),(R Z5673 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2542 121),Z6937,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4008 u76 76),(R Z7610 u116 116),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4047 u63 63) u76 76),Z7669,(R u1 Z13 1)⟩,⟨Z800,Z4939,Z800,Z800⟩,⟨Z1724,(R (R Z5754 u106 106) u107 107),Z1724,Z1724⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z7014 u116 116),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨Z247,Z4320,(R Z7830 u116 116),Z247⟩,⟨(R u117 Z1053 117),(R Z5239 u45 45),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1868 u116 116),(R u61 (R Z6311 u28 28) 61),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R Z7143 u116 116),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4600 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5375 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2054,Z6772,Z2054,Z2054⟩,⟨Z3501,Z7269,Z3501,Z3501⟩⟩,⟨⟨Z652,(R (R Z4813 u29 29) u76 76),Z652,Z652⟩,⟨(R u126 Z1536 126),(R (R (R Z5558 u29 29) u63 63) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),Z6870,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3759,(R Z7421 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4086 u107 107),(R Z7743 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z4982 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5791 u45 45) u107 107),Z1765,Z1765⟩,⟨(R u117 Z2764 117),Z7046,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z296,(R (R Z4391 u29 29) u45 45),Z296,Z296⟩,⟨Z1105,(R Z5302 u63 63),Z1105,Z1105⟩,⟨Z1925,(R (R u61 Z6623 61) u116 116),Z1925,Z1925⟩,⟨Z3323,(R Z7170 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4676,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1326,Z5397,Z1326,Z1326⟩,⟨Z2079,Z6802,Z2079,Z2079⟩,⟨Z3564,Z7293,Z3564,Z3564⟩⟩,⟨⟨Z686,(R Z4832 u76 76),Z686,Z686⟩,⟨Z1590,(R Z5614 u106 106),Z1590,Z1590⟩,⟨(R Z2452 u107 107),(R Z6891 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3825,Z7465,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R (R Z7766 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z5014 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1817 u107 107),(R Z5842 u63 63),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2865 117),Z7069,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4447,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R Z5331 u29 29) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1965,Z6731,Z1965,Z1965⟩,⟨Z3382,(R Z7200 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z547,(R (R Z4741 u76 76) u106 106),Z547,Z547⟩,⟨Z1378,(R Z5444 u106 106),Z1378,Z1378⟩,⟨Z2207,Z6832,Z2207,Z2207⟩,⟨Z3619,Z7326,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5642 u63 63),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2491,Z6919,Z2491,Z2491⟩,⟨(R Z3976 u76 76),Z7549,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4276 u106 106),Z7808,(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R Z5050 u63 63),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,(R u61 Z6111 61),Z1833,Z1833⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7103,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4520 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,Z5352,Z1197,Z1197⟩,⟨(R u71 Z2007 71),Z6751,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3443,(R Z7248 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R (R Z4785 u29 29) u76 76),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1475,(R (R Z5512 u29 29) u107 107),Z1475,Z1475⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6851,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3674,Z7367,Z3674,Z3674⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4880 u45 45) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5688,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6942,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7615,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4058,(R Z7689 u28 28),(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R Z4943 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1741,(R (R Z5761 u45 45) u106 106),Z1741,Z1741⟩,⟨(R Z2662 u116 116),(R Z7020 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z269,Z4342,(R Z7842 u116 116),Z269⟩,⟨Z1070,(R Z5258 u106 106),Z1070,Z1070⟩,⟨(R Z1893 u45 45),(R u61 (R Z6411 u28 28) 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z7148,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4618 u63 63) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5381 u63 63) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2064,Z6780,Z2064,Z2064⟩,⟨Z3517,Z7274,Z3517,Z3517⟩⟩,⟨⟨Z663,(R (R (R Z4817 u29 29) u76 76) u107 107),Z663,Z663⟩,⟨(R u126 Z1544 126),(R (R Z5576 u29 29) u63 63),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨Z3764,(R Z7444 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4092 u45 45),(R Z7749 u28 28),(R u65 Z34 65)⟩,⟨Z869,(R Z4990 u63 63),Z869,Z869⟩,⟨Z1782,(R (R Z5801 u63 63) u107 107),Z1782,Z1782⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7051 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4420 u29 29) u63 63),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1113,Z5314,Z1113,Z1113⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R u61 Z6695 61) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3335,(R Z7178 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z493,Z4700,Z493,Z493⟩,⟨(R Z1337 u122 122),Z5403,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2126 121),Z6812,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3570,(R Z7297 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z692,(R (R Z4840 u76 76) u107 107),Z692,Z692⟩,⟨Z1595,(R Z5619 u107 107),Z1595,Z1595⟩,⟨Z2463,Z6895,Z2463,Z2463⟩,⟨Z3830,(R Z7472 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4235,Z7778,(R u65 Z70 65)⟩,⟨Z917,(R (R Z5020 u63 63) u106 106),Z917,Z917⟩,⟨Z1821,(R u61 Z6003 61),Z1821,Z1821⟩,⟨Z2884,Z7073,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z335 7),(R Z4466 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5335 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1974 u118 118),Z6737,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3388,(R Z7213 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z553,(R Z4745 u76 76),Z553,Z553⟩,⟨Z1389,(R Z5466 u106 106),Z1389,Z1389⟩,⟨Z2242,(R Z6839 u28 28),Z2242,Z2242⟩,⟨Z3645,Z7336,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4863 u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,(R (R Z5663 u106 106) u107 107),Z1635,Z1635⟩,⟨(R Z2501 u128 128),Z6924,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z3988 u76 76),Z7571,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4282 u45 45),(R Z7813 u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),(R Z5198 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1837,(R u61 Z6139 61),Z1837,Z1837⟩,⟨(R u121 Z2961 121),(R Z7118 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4544,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),Z5356,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2016 71),Z6755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3449,(R Z7253 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z629,(R (R Z4789 u76 76) u106 106),Z629,Z629⟩,⟨Z1484,(R Z5525 u29 29),Z1484,Z1484⟩,⟨Z2332,Z6856,Z2332,Z2332⟩,⟨Z3707,Z7378,Z3707,Z3707⟩⟩,⟨⟨Z768,(R Z4886 u76 76),Z768,Z768⟩,⟨(R u65 Z1689 65),(R Z5706 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z6972 u28 28),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨(R (R Z4019 u45 45) u76 76),Z7622,(R (R Z4019 u45 45) u76 76),(R (R Z4019 u45 45) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4068 u29 29),Z7708,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4947,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R Z5771 u106 106),Z1754,Z1754⟩,⟨Z2669,(R Z7032 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z288,Z4360,(R Z7851 u116 116),Z288⟩,⟨Z1082,(R Z5270 u106 106),Z1082,Z1082⟩,⟨(R u117 Z1903 117),(R u61 Z6511 61),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7154,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z452,(R (R Z4646 u45 45) u63 63),Z452,Z452⟩,⟨Z1282,(R Z5385 u107 107),Z1282,Z1282⟩,⟨Z2071,Z6785,Z2071,Z2071⟩,⟨Z3528,Z7280,Z3528,Z3528⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4821 u29 29) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R Z5597 u63 63),Z1553,Z1553⟩,⟨Z2430,Z6880,Z2430,Z2430⟩,⟨Z3782,(R Z7448 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R Z7753 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),Z4995,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1791,(R Z5817 u45 45),Z1791,Z1791⟩,⟨(R u117 Z2852 117),(R Z7058 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4430 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u118 118),Z5320,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6716,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3353,Z7185,Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4726 u63 63),Z515,Z515⟩,⟨Z1341,(R Z5411 u63 63),Z1341,Z1341⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z6816 u116 116),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3578,Z7301,Z3578,Z3578⟩⟩,⟨⟨Z700,(R Z4844 u76 76),Z700,Z700⟩,⟨Z1602,(R Z5625 u45 45),Z1602,Z1602⟩,⟨(R Z2479 u64 64),Z6902,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3868,(R Z7484 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4262,Z7791,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5035 u45 45) u63 63),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,(R u61 Z6043 61),Z1825,Z1825⟩,⟨(R (R Z2900 u54 54) u64 64),Z7078,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4478 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5342 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩,⟨⟨Z561,(R Z4768 u76 76),Z561,Z561⟩,⟨(R u124 Z1424 124),(R (R Z5480 u63 63) u107 107),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2247,(R Z6843 u28 28),Z2247,Z2247⟩,⟨Z3654,(R Z7341 u116 116),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4869 u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1644,(R Z5667 u106 106),Z1644,Z1644⟩,⟨(R Z2506 u128 128),Z6932,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3999 u76 76),(R (R Z7595 u28 28) u116 116),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4288,(R Z7821 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5210,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1846,(R u61 Z6191 61),Z1846,Z1846⟩,⟨(R u124 (R u121 Z3045 121) 124),(R Z7129 u28 28),(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨Z387,(R Z4562 u106 106),Z387,Z387⟩,⟨(R u84 Z1219 84),(R Z5362 u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2022 71),Z6759,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3458,Z7258,Z3458,Z3458⟩⟩,⟨⟨Z637,(R Z4793 u76 76),Z637,Z637⟩,⟨(R Z1495 u125 125),(R (R Z5541 u29 29) u63 63),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2342 u125 125),Z6860,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3713,(R Z7390 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z777,(R (R Z4893 u63 63) u76 76),Z777,Z777⟩,⟨(R u65 Z1698 65),(R (R Z5724 u63 63) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6982 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R Z4027 u76 76),(R Z7628 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4039 u76 76),(R Z7645 u28 28),(R u1 Z6 1)⟩,⟨Z788,Z4925,Z788,Z788⟩,⟨Z1706,(R Z5746 u63 63),Z1706,Z1706⟩,⟨Z2620,(R (R Z6999 u28 28) u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4311 u63 63),Z7827,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5234 u29 29) u63 63),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1859,(R u61 Z6247 61),Z1859,Z1859⟩,⟨(R u121 Z3059 121),(R (R Z7135 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4590 u45 45) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),(R Z5372 u63 63),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2042,Z6766,Z2042,Z2042⟩,⟨Z3495,Z7265,Z3495,Z3495⟩⟩,⟨⟨Z647,(R (R Z4804 u76 76) u107 107),Z647,Z647⟩,⟨(R u126 Z1530 126),(R (R Z5548 u29 29) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2377 126),Z6866,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3756,Z7407,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4082 u106 106),(R (R Z7739 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z4969 u29 29) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),(R (R Z5787 u63 63) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2757 117),Z7041,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z293,(R (R Z4382 u29 29) u106 106),Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5287 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u117 Z1914 117),(R u61 Z6611 61),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3320,Z7163,Z3320,Z3320⟩⟩,⟨⟨Z483,(R Z4670 u63 63),Z483,Z483⟩,⟨Z1317,(R Z5392 u45 45),Z1317,Z1317⟩,⟨Z2076,(R Z6796 u28 28),Z2076,Z2076⟩,⟨Z3545,Z7289,Z3545,Z3545⟩⟩,⟨⟨Z683,(R (R Z4829 u76 76) u107 107),Z683,Z683⟩,⟨Z1582,(R (R Z5609 u45 45) u106 106),Z1582,Z1582⟩,⟨(R Z2449 u107 107),Z6886,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3795,Z7461,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4191,(R (R Z7761 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),Z5006,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1814,(R (R Z5831 u45 45) u63 63),Z1814,Z1814⟩,⟨(R u117 Z2862 117),Z7064,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4439 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5327 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,Z6727,Z1959,Z1959⟩,⟨Z3373,Z7195,Z3373,Z3373⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4738 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5433 u106 106),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2194,Z6826,Z2194,Z2194⟩,⟨Z3616,Z7314,Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z4853 u76 76),Z705,Z705⟩,⟨Z1614,Z5632,Z1614,Z1614⟩,⟨Z2485,Z6913,Z2485,Z2485⟩,⟨Z3947,(R Z7524 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4272,Z7800,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),Z5044,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1830,(R u61 Z6079 61),Z1830,Z1830⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7090,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4511 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5347,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z6746 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3437,Z7241,Z3437,Z3437⟩⟩,⟨⟨Z599,(R (R Z4776 u45 45) u76 76),Z599,Z599⟩,⟨(R u124 Z1433 124),(R Z5502 u63 63),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2257,Z6848,Z2257,Z2257⟩,⟨Z3666,(R Z7359 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4876 u45 45) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u128 128),(R Z5675 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6938,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z4010 u76 76) u106 106),Z7612,(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4048 u63 63) u76 76),(R Z7671 u116 116),(R u1 Z15 1)⟩,⟨Z804,Z4940,Z804,Z804⟩,⟨Z1726,(R (R Z5755 u106 106) u107 107),Z1726,Z1726⟩,⟨Z2658,Z7016,Z2658,Z2658⟩⟩,⟨⟨Z261,Z4322,Z7831,Z261⟩,⟨(R u117 Z1058 117),(R Z5248 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1869 u116 116),(R u61 Z6323 61),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),Z7145,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4602 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5376 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,Z6775,Z2058,Z2058⟩,⟨Z3503,(R Z7270 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z653,(R (R Z4814 u29 29) u76 76),Z653,Z653⟩,⟨(R u126 Z1539 126),(R (R Z5563 u29 29) u45 45),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2390 126),Z6871,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3760,Z7439,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4087 u107 107),(R Z7744 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z4983 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R (R Z5793 u45 45) u107 107),Z1767,Z1767⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7047,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z297,(R Z4403 u29 29),Z297,Z297⟩,⟨Z1107,(R Z5306 u63 63),Z1107,Z1107⟩,⟨Z1928,(R u61 Z6635 61),Z1928,Z1928⟩,⟨Z3326,(R Z7172 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4690 u63 63),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1328,Z5398,Z1328,Z1328⟩,⟨Z2080,Z6803,Z2080,Z2080⟩,⟨Z3566,Z7294,Z3566,Z3566⟩⟩,⟨⟨Z687,(R (R Z4837 u63 63) u76 76),Z687,Z687⟩,⟨Z1591,(R (R Z5616 u63 63) u106 106),Z1591,Z1591⟩,⟨(R Z2453 u107 107),Z6892,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3827,(R Z7466 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R (R Z7768 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z5015 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,(R Z5846 u63 63),Z1818,Z1818⟩,⟨(R u117 Z2866 117),Z7070,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4450,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z5332 u29 29) u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,Z6732,Z1968,Z1968⟩,⟨Z3384,Z7201,Z3384,Z3384⟩⟩,⟨⟨Z548,(R (R Z4742 u76 76) u107 107),Z548,Z548⟩,⟨Z1381,(R Z5453 u63 63),Z1381,Z1381⟩,⟨(R (R Z2210 u41 41) u59 59),Z6833,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3620,Z7332,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4860 u45 45) u76 76) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5653 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2493,Z6920,Z2493,Z2493⟩,⟨(R Z3982 u76 76),(R Z7550 u116 116),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4278 u107 107),Z7809,Z163⟩,⟨(R u84 Z1001 84),(R Z5055 u63 63),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,(R u61 Z6115 61),Z1834,Z1834⟩,⟨(R u121 Z2955 121),Z7104,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4528,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1198,(R Z5353 u106 106),Z1198,Z1198⟩,⟨(R u71 Z2010 71),Z6752,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3445,(R Z7249 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4786 u76 76),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1476,(R (R Z5522 u29 29) u106 106),Z1476,Z1476⟩,⟨Z2323,Z6852,Z2323,Z2323⟩,⟨Z3675,Z7370,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4882 u45 45) u63 63) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5692 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6944 u116 116),Z2560,Z2560⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7616 u116 116),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R Z7690 u28 28),(R u65 Z19 65)⟩,⟨Z808,(R Z4944 u45 45),Z808,Z808⟩,⟨Z1744,(R (R Z5762 u45 45) u106 106),Z1744,Z1744⟩,⟨(R Z2663 u116 116),(R Z7025 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z285,Z4348,(R Z7844 u116 116),Z285⟩,⟨Z1076,(R Z5259 u107 107),Z1076,Z1076⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 Z6419 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z3257,(R Z7150 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z436,(R (R Z4619 u63 63) u107 107),Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5382 u45 45) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,Z6782,Z2067,Z2067⟩,⟨Z3519,Z7275,Z3519,Z3519⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4818 u29 29) u45 45) u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1545 126),(R (R Z5580 u29 29) u63 63),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2408,(R Z6876 u116 116),Z2408,Z2408⟩,⟨Z3776,(R Z7445 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,Z4094,(R Z7750 u28 28),Z35⟩,⟨Z882,Z4991,Z882,Z882⟩,⟨Z1787,(R (R Z5806 u63 63) u107 107),Z1787,Z1787⟩,⟨(R (R u117 Z2771 117) u125 125),Z7053,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4422,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5317 u106 106),Z1114,Z1114⟩,⟨(R Z1947 u54 54),Z6713,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨Z499,(R Z4706 u63 63),Z499,Z499⟩,⟨(R Z1338 u122 122),Z5405,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),Z6813,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨Z693,(R (R Z4841 u45 45) u76 76),Z693,Z693⟩,⟨Z1598,(R Z5620 u107 107),Z1598,Z1598⟩,⟨Z2472,Z6896,Z2472,Z2472⟩,⟨Z3854,(R Z7481 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4254,Z7779,(R u65 Z71 65)⟩,⟨Z928,(R (R Z5021 u45 45) u107 107),Z928,Z928⟩,⟨Z1822,(R (R u61 Z6023 61) u116 116),Z1822,Z1822⟩,⟨Z2885,Z7074,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z336 7),Z4472,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5337 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1975 u118 118),(R Z6738 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z555,(R Z4746 u76 76),Z555,Z555⟩,⟨Z1391,(R Z5467 u106 106),Z1391,Z1391⟩,⟨Z2243,(R Z6840 u28 28),Z2243,Z2243⟩,⟨Z3647,Z7337,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4865 u76 76) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R (R Z5664 u45 45) u106 106),Z1638,Z1638⟩,⟨(R Z2503 u128 128),Z6925,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R Z3990 u76 76),(R Z7592 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4283 u45 45),Z7814,(R u84 Z186 84)⟩,⟨(R u84 Z1010 84),(R Z5200 u45 45),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1838,(R u61 Z6151 61),Z1838,Z1838⟩,⟨(R u121 Z2962 121),Z7121,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4554 u106 106) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),Z5357,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2018 71),Z6756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3454,(R Z7254 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z631,(R (R Z4790 u76 76) u107 107),Z631,Z631⟩,⟨Z1485,(R Z5529 u29 29),Z1485,Z1485⟩,⟨Z2334,Z6857,Z2334,Z2334⟩,⟨Z3708,Z7379,Z3708,Z3708⟩⟩,⟨⟨Z770,(R (R Z4888 u63 63) u76 76),Z770,Z770⟩,⟨(R u65 Z1692 65),(R (R Z5709 u45 45) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6975,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨(R Z4022 u76 76),Z7624,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,Z7713,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4949,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R (R Z5773 u63 63) u106 106),Z1757,Z1757⟩,⟨Z2672,Z7037,Z2672,Z2672⟩⟩,⟨⟨Z289,(R Z4366 u63 63),(R Z7852 u116 116),Z289⟩,⟨Z1088,(R (R Z5276 u63 63) u106 106),Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R u61 (R Z6551 u28 28) 61),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7155,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z453,(R (R Z4647 u45 45) u63 63),Z453,Z453⟩,⟨Z1288,(R Z5387 u107 107),Z1288,Z1288⟩,⟨Z2072,Z6786,Z2072,Z2072⟩,⟨Z3530,Z7284,Z3530,Z3530⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4823 u29 29) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1558,(R Z5599 u107 107),Z1558,Z1558⟩,⟨Z2431,(R Z6881 u116 116),Z2431,Z2431⟩,⟨Z3783,(R Z7449 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R Z7754 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z4996,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1792,(R Z5820 u45 45),Z1792,Z1792⟩,⟨(R u117 Z2853 117),Z7059,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4431 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),Z5321,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1951,(R Z6721 u28 28),Z1951,Z1951⟩,⟨Z3355,Z7189,Z3355,Z3355⟩⟩,⟨⟨Z518,(R Z4734 u76 76),Z518,Z518⟩,⟨Z1358,(R Z5416 u63 63),Z1358,Z1358⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z6819 u28 28),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3611,Z7303,Z3611,Z3611⟩⟩,⟨⟨Z701,(R Z4846 u76 76),Z701,Z701⟩,⟨Z1603,(R Z5626 u45 45),Z1603,Z1603⟩,⟨(R (R Z2480 u46 46) u64 64),Z6905,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3875,(R Z7488 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4263,(R Z7792 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),Z5036,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1826,(R u61 Z6051 61),Z1826,Z1826⟩,⟨(R (R Z2902 u54 54) u64 64),Z7079,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4486,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5343 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6742,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3427,Z7223,Z3427,Z3427⟩⟩,⟨⟨Z564,(R (R Z4770 u29 29) u76 76),Z564,Z564⟩,⟨(R u84 Z1425 84),(R Z5481 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2249,(R Z6844 u28 28),Z2249,Z2249⟩,⟨Z3658,Z7342,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4870 u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1646,(R Z5669 u106 106),Z1646,Z1646⟩,⟨(R u121 Z2535 121),Z6933,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4000 u76 76),(R Z7596 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4294,Z7822,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5211,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1849,(R u61 (R Z6195 u28 28) 61),Z1849,Z1849⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7130 u28 28),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4564 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5363 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2023 71),Z6760,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3470,Z7261,Z3470,Z3470⟩⟩,⟨⟨Z638,(R Z4794 u76 76),Z638,Z638⟩,⟨(R Z1496 u125 125),(R (R (R Z5542 u29 29) u106 106) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2344 u125 125),(R Z6861 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3715,Z7392,Z3715,Z3715⟩⟩,⟨⟨Z778,(R Z4895 u76 76),Z778,Z778⟩,⟨(R u65 Z1700 65),(R Z5725 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6993 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨(R Z4028 u76 76),(R Z7630 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4040 u76 76),Z7663,(R u1 Z7 1)⟩,⟨Z794,(R Z4927 u106 106),Z794,Z794⟩,⟨Z1712,(R Z5751 u63 63),Z1712,Z1712⟩,⟨Z2623,Z7002,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4314 u29 29),(R Z7828 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),Z5235,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1862,(R u61 Z6267 61),Z1862,Z1862⟩,⟨(R u124 Z3107 124),Z7138,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4591 u45 45) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R (R Z5373 u106 106) u107 107),Z1232,Z1232⟩,⟨Z2044,Z6767,Z2044,Z2044⟩,⟨Z3498,Z7267,Z3498,Z3498⟩⟩,⟨⟨Z649,(R (R Z4805 u45 45) u76 76),Z649,Z649⟩,⟨(R u126 Z1533 126),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2382 126),(R Z6867 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3757,(R Z7413 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4083 u106 106),(R Z7741 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z4978 u29 29) u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),(R (R Z5789 u45 45) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2758 117),Z7042,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z294,(R (R Z4383 u29 29) u106 106),Z294,Z294⟩,⟨Z1103,(R Z5289 u45 45),Z1103,Z1103⟩,⟨Z1919,(R u61 Z6615 61),Z1919,Z1919⟩,⟨Z3321,(R Z7165 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z487 u76 76),(R Z4671 u63 63),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,(R Z5394 u45 45),Z1322,Z1322⟩,⟨Z2077,Z6799,Z2077,Z2077⟩,⟨Z3550,(R Z7290 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z684,(R (R Z4830 u45 45) u76 76),Z684,Z684⟩,⟨Z1583,(R Z5610 u106 106),Z1583,Z1583⟩,⟨(R Z2450 u107 107),Z6888,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3800,Z7463,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4203,(R Z7763 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R (R Z5012 u106 106) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1815 u107 107),(R (R Z5836 u45 45) u63 63),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2863 117),(R Z7066 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4443,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5328 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,Z6728,Z1961,Z1961⟩,⟨Z3375,Z7198,Z3375,Z3375⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4739 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1372,(R Z5435 u45 45),Z1372,Z1372⟩,⟨Z2196,(R Z6827 u116 116),Z2196,Z2196⟩,⟨Z3617,Z7320,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z707 7),(R Z4856 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5633,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R Z6915 u116 116),Z2487,Z2487⟩,⟨(R Z3974 u76 76),Z7547,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4274 u106 106),(R Z7801 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5046 u63 63),Z969,Z969⟩,⟨Z1831,(R u61 Z6083 61),Z1831,Z1831⟩,⟨(R (R Z2928 u118 118) u128 128),Z7091,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4512 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5349,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6748,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3439,Z7244,Z3439,Z3439⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4783 u63 63) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u124 (R u84 Z1435 84) 124),(R Z5509 u29 29),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨Z2260,Z6849,Z2260,Z2260⟩,⟨Z3668,(R (R Z7360 u28 28) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4877 u45 45) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1657 u128 128),(R (R Z5679 u63 63) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2548 121),Z6939,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4011 u76 76) u106 106),Z7613,(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4055,Z7672,(R u1 Z16 1)⟩,⟨(R Z805 u76 76),Z4941,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1729,(R (R Z5756 u106 106) u107 107),Z1729,Z1729⟩,⟨(R Z2660 u116 116),Z7017,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z267,Z4328,(R Z7832 u116 116),Z267⟩,⟨(R u117 Z1064 117),(R Z5249 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1870 u116 116),(R (R u61 Z6343 61) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z7146,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4604 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5377 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z6776,Z2059,Z2059⟩,⟨Z3505,Z7272,Z3505,Z3505⟩⟩,⟨⟨Z654,(R (R Z4815 u29 29) u76 76),Z654,Z654⟩,⟨(R u126 Z1541 126),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2394 126),(R Z6872 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3762,(R Z7442 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4088 u107 107),(R Z7745 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z4985,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1770,Z1770⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7049,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z298,(R (R Z4418 u29 29) u63 63),Z298,Z298⟩,⟨Z1108,(R Z5311 u63 63),Z1108,Z1108⟩,⟨Z1931,(R (R u61 Z6647 61) u116 116),Z1931,Z1931⟩,⟨Z3328,Z7173,Z3328,Z3328⟩⟩,⟨⟨(R Z491 u106 106),Z4698,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1331,Z5400,Z1331,Z1331⟩,⟨Z2081,(R Z6808 u28 28),Z2081,Z2081⟩,⟨Z3568,Z7295,Z3568,Z3568⟩⟩,⟨⟨Z690,(R Z4838 u76 76),Z690,Z690⟩,⟨Z1592,(R (R Z5617 u45 45) u107 107),Z1592,Z1592⟩,⟨Z2454,Z6893,Z2454,Z2454⟩,⟨Z3828,Z7469,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4232,Z7772,(R u65 Z68 65)⟩,⟨Z910,(R Z5016 u106 106),Z910,Z910⟩,⟨Z1819,(R Z5856 u63 63),Z1819,Z1819⟩,⟨Z2876,Z7071,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z333 71),Z4451,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5333 u29 29),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u118 118),Z6733,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3385,Z7208,Z3385,Z3385⟩⟩,⟨⟨Z550,(R (R Z4743 u45 45) u76 76),Z550,Z550⟩,⟨Z1384,(R Z5455 u107 107),Z1384,Z1384⟩,⟨(R (R Z2212 u41 41) u59 59),Z6835,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3642,(R Z7333 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4861 u76 76) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5657,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z6922 u28 28),Z2495,Z2495⟩,⟨(R Z3983 u76 76),(R Z7559 u116 116),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4279 u107 107),(R Z7810 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),Z5196,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1835,(R u61 Z6127 61),Z1835,Z1835⟩,⟨(R u121 Z2956 121),(R Z7105 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4532,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,(R Z5354 u107 107),Z1202,Z1202⟩,⟨(R u71 Z2012 71),Z6753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3446,(R Z7250 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z626,(R Z4787 u76 76),Z626,Z626⟩,⟨Z1478,(R (R Z5523 u29 29) u107 107),Z1478,Z1478⟩,⟨Z2325,Z6853,Z2325,Z2325⟩,⟨Z3677,Z7373,Z3677,Z3677⟩⟩,⟨⟨Z754,(R Z4883 u76 76),Z754,Z754⟩,⟨(R u1 Z1666 1),(R Z5697 u63 63),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6964,Z2576,Z2576⟩,⟨(R (R Z4016 u76 76) u107 107),Z7617,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4060,Z7698,(R u65 Z20 65)⟩,⟨(R Z809 u76 76),Z4945,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1750,(R (R Z5765 u45 45) u106 106),Z1750,Z1750⟩,⟨(R Z2664 u116 116),Z7026,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z286,Z4350,(R Z7846 u116 116),Z286⟩,⟨Z1077,(R Z5267 u63 63),Z1077,Z1077⟩,⟨(R u117 Z1900 117),(R u61 Z6463 61),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7152,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z440,(R Z4623 u45 45),Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5383 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2068,(R Z6783 u28 28),Z2068,Z2068⟩,⟨Z3521,(R Z7276 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4819 u29 29) u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u126 Z1546 126),(R Z5588 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2426 u63 63),Z6878,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3778,(R Z7446 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4095,(R Z7751 u28 28),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z4992 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,(R (R Z5810 u63 63) u107 107),Z1788,Z1788⟩,⟨Z2825,Z7055,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4424,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,(R Z5318 u107 107),Z1116,Z1116⟩,⟨(R (R Z1948 u46 46) u54 54),Z6714,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4707 u63 63),Z503,Z503⟩,⟨(R Z1339 u122 122),(R Z5407 u63 63),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6814,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3574,Z7299,Z3574,Z3574⟩⟩,⟨⟨Z695,(R Z4842 u76 76),Z695,Z695⟩,⟨Z1600,(R Z5622 u107 107),Z1600,Z1600⟩,⟨(R (R Z2475 u46 46) u64 64),Z6897,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3861,Z7482,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,Z4256,(R Z7780 u116 116),Z88⟩,⟨Z935,(R (R Z5028 u63 63) u107 107),Z935,Z935⟩,⟨Z1823,(R u61 Z6031 61),Z1823,Z1823⟩,⟨Z2897,Z7075,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),(R Z4474 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5339 u29 29) u63 63),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1976 u118 118),Z6739,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3422,Z7218,Z3422,Z3422⟩⟩,⟨⟨Z557,(R Z4748 u76 76),Z557,Z557⟩,⟨Z1393,(R (R Z5472 u63 63) u106 106),Z1393,Z1393⟩,⟨Z2244,(R Z6841 u28 28),Z2244,Z2244⟩,⟨Z3649,Z7338,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4867 u63 63) u76 76) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R Z5665 u106 106),Z1640,Z1640⟩,⟨(R Z2504 u128 128),Z6926,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R Z3994 u29 29) u76 76),(R Z7593 u28 28),(R (R Z3994 u29 29) u76 76),(R (R Z3994 u29 29) u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4284 u45 45),(R Z7815 u116 116),(R Z189 u76 76)⟩,⟨(R u84 Z1013 84),Z5201,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1839,(R (R u61 Z6163 61) u116 116),Z1839,Z1839⟩,⟨(R u121 Z2963 121),Z7124,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4558 u45 45) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),Z5358,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2019 71),Z6757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3455,(R (R Z7255 u28 28) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z632,(R (R Z4791 u45 45) u76 76),Z632,Z632⟩,⟨Z1487,(R (R Z5531 u29 29) u63 63),Z1487,Z1487⟩,⟨Z2336,Z6858,Z2336,Z2336⟩,⟨Z3710,(R Z7381 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z771,(R Z4889 u76 76),Z771,Z771⟩,⟨(R u65 Z1694 65),(R (R Z5716 u63 63) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6976,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨(R Z4023 u76 76),(R Z7625 u116 116),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4072,Z7714,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R Z4951 u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u106 106),(R Z5776 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2678,Z7038,Z2678,Z2678⟩⟩,⟨⟨Z290,(R Z4370 u29 29),Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5277 u45 45) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1908,(R u61 Z6599 61),Z1908,Z1908⟩,⟨Z3317,(R Z7156 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z456,Z4654,Z456,Z456⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5389 u63 63) u107 107),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2073,Z6789,Z2073,Z2073⟩,⟨Z3531,(R Z7285 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4825 u29 29) u63 63) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1574 u29 29),(R Z5600 u45 45),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2441,(R Z6883 u116 116),Z2441,Z2441⟩,⟨Z3789,(R Z7450 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,(R Z7755 u28 28),(R u1 Z40 1)⟩,⟨Z897,Z4997,Z897,Z897⟩,⟨Z1794,(R (R Z5822 u45 45) u63 63),Z1794,Z1794⟩,⟨(R u117 Z2854 117),Z7060,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4432 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),Z5322,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1954,Z6722,Z1954,Z1954⟩,⟨Z3357,Z7191,Z3357,Z3357⟩⟩,⟨⟨Z519,(R Z4735 u76 76),Z519,Z519⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5419 u29 29),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R Z2160 u41 41) u58 58),Z6822,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3613,Z7304,Z3613,Z3613⟩⟩,⟨⟨Z702,(R (R Z4848 u63 63) u76 76),Z702,Z702⟩,⟨Z1604,(R Z5627 u45 45),Z1604,Z1604⟩,⟨Z2481,Z6906,Z2481,Z2481⟩,⟨Z3881,Z7494,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4264,Z7797,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z5037,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,(R u61 Z6067 61),Z1827,Z1827⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7080 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4494,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5344 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3428,Z7224,Z3428,Z3428⟩⟩,⟨⟨(R Z569 u28 28),(R Z4772 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u124 Z1427 124),(R Z5482 u45 45),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2251,(R Z6845 u28 28),Z2251,Z2251⟩,⟨Z3661,Z7347,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4871 u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R (R Z5671 u63 63) u106 106),Z1649,Z1649⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6934,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z4002 u76 76),Z7601,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4295,Z7823,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5214 u45 45),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1853,(R u61 Z6203 61),Z1853,Z1853⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z7131 u28 28),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4570 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R Z5365 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2024,Z6761,Z2024,Z2024⟩,⟨Z3471,Z7262,Z3471,Z3471⟩⟩,⟨⟨Z641,(R Z4796 u76 76),Z641,Z641⟩,⟨(R Z1497 u125 125),(R (R (R Z5543 u29 29) u45 45) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2345 u125 125),Z6863,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3716,(R Z7393 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z779,(R (R Z4897 u63 63) u76 76),Z779,Z779⟩,⟨(R u65 Z1701 65),(R (R Z5731 u45 45) u63 63),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6994 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨(R Z4030 u76 76),Z7631,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4046 u63 63) u76 76),Z7668,(R u1 Z12 1)⟩,⟨Z799,Z4937,Z799,Z799⟩,⟨Z1723,(R (R (R Z5753 u45 45) u106 106) u107 107),Z1723,Z1723⟩,⟨Z2632,Z7009,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4318,Z7829,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5238 u107 107),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z1867 u116 116),(R u61 Z6271 61),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z7141,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4594 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R (R Z5374 u45 45) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2047,(R Z6769 u28 28),Z2047,Z2047⟩,⟨Z3500,Z7268,Z3500,Z3500⟩⟩,⟨⟨Z651,(R (R Z4812 u63 63) u76 76),Z651,Z651⟩,⟨(R u126 Z1535 126),(R (R Z5552 u29 29) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),Z6868,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3758,Z7420,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4084 u106 106),(R Z7742 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z4981 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),(R (R Z5790 u45 45) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2761 117),(R Z7043 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z295,(R (R Z4386 u29 29) u107 107),Z295,Z295⟩,⟨Z1104,(R (R Z5291 u45 45) u63 63),Z1104,Z1104⟩,⟨Z1924,(R u61 Z6619 61),Z1924,Z1924⟩,⟨Z3322,(R Z7168 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4675,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1325,(R (R Z5396 u45 45) u63 63),Z1325,Z1325⟩,⟨Z2078,Z6800,Z2078,Z2078⟩,⟨Z3563,(R Z7292 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z685,(R Z4831 u76 76),Z685,Z685⟩,⟨Z1586,(R Z5612 u106 106),Z1586,Z1586⟩,⟨Z2451,Z6889,Z2451,Z2451⟩,⟨Z3823,Z7464,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4218 u107 107),(R (R Z7764 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R (R Z5013 u45 45) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1816 u107 107),Z5838,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2864 117),Z7068,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4444,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R (R Z5330 u29 29) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z6729 u116 116),Z1963,Z1963⟩,⟨Z3376,Z7199,Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),(R Z4740 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,(R Z5442 u63 63),Z1373,Z1373⟩,⟨Z2198,(R Z6829 u28 28),Z2198,Z2198⟩,⟨Z3618,Z7325,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4858 u63 63) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5637 u63 63),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6917,Z2489,Z2489⟩,⟨(R Z3975 u76 76),Z7548,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4275 u106 106),Z7802,Z141⟩,⟨(R u84 Z997 84),Z5048,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1832,(R u61 Z6103 61),Z1832,Z1832⟩,⟨(R (R Z2929 u116 116) u128 128),Z7100,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4518 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5351 u63 63),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6749,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3441,(R Z7246 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z621 u45 45),(R Z4784 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R (R Z5511 u29 29) u106 106),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R u124 Z2285 124),Z6850,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3670,Z7364,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4878 u45 45) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u128 128),(R (R Z5686 u45 45) u63 63),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6940,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z4012 u76 76) u106 106),Z7614,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4056,(R Z7683 u116 116),(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z4942 u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1739,(R (R (R Z5760 u63 63) u106 106) u107 107),Z1739,Z1739⟩,⟨(R Z2661 u116 116),Z7018,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z268,(R Z4330 u106 106),(R Z7838 u116 116),Z268⟩,⟨(R u117 Z1067 117),(R Z5257 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R u61 (R Z6363 u28 28) 61),Z1871,Z1871⟩,⟨(R u126 Z3209 126),Z7147,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4612 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R Z5379 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2062,(R Z6777 u116 116),Z2062,Z2062⟩,⟨Z3506,Z7273,Z3506,Z3506⟩⟩,⟨⟨Z657,(R (R (R Z4816 u29 29) u76 76) u106 106),Z657,Z657⟩,⟨(R u126 Z1542 126),(R (R Z5571 u29 29) u63 63),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2396 u106 106),Z6874,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3763,Z7443,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4091 u45 45),(R (R Z7746 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z864,Z4986,Z864,Z864⟩,⟨Z1773,(R Z5797 u107 107),Z1773,Z1773⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7050,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4419 u29 29) u63 63),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,(R Z5313 u29 29),Z1110,Z1110⟩,⟨Z1937,(R u61 Z6675 61),Z1937,Z1937⟩,⟨Z3333,Z7176,Z3333,Z3333⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4699,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R Z1336 u122 122),(R Z5402 u63 63),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2082,Z6811,Z2082,Z2082⟩,⟨Z3569,Z7296,Z3569,Z3569⟩⟩,⟨⟨Z691,(R (R Z4839 u76 76) u106 106),Z691,Z691⟩,⟨Z1594,(R Z5618 u107 107),Z1594,Z1594⟩,⟨Z2461,Z6894,Z2461,Z2461⟩,⟨Z3829,Z7470,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4234,Z7777,(R u65 Z69 65)⟩,⟨Z915,(R Z5018 u106 106),Z915,Z915⟩,⟨Z1820,(R u61 Z5963 61),Z1820,Z1820⟩,⟨Z2878,(R Z7072 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z334,(R Z4465 u63 63),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5334 u29 29),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1973 u118 118),Z6735,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3386,Z7211,Z3386,Z3386⟩⟩,⟨⟨Z551,(R Z4744 u76 76),Z551,Z551⟩,⟨Z1387,(R (R Z5465 u45 45) u106 106),Z1387,Z1387⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z6837 u116 116),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3644,Z7334,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4862 u76 76) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,(R Z5662 u63 63),Z1633,Z1633⟩,⟨Z2498,Z6923,Z2498,Z2498⟩,⟨(R Z3986 u76 76),(R Z7562 u116 116),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4280 u107 107),Z7812,(R Z166 u20 20)⟩,⟨(R u84 Z1007 84),Z5197,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1836,(R u61 (R Z6131 u28 28) 61),Z1836,Z1836⟩,⟨(R u121 Z2957 121),Z7113,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4535,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R Z5355 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2013 71),(R Z6754 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3447,(R Z7252 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z628,(R Z4788 u76 76),Z628,Z628⟩,⟨Z1481,(R (R Z5524 u29 29) u45 45),Z1481,Z1481⟩,⟨Z2330,(R Z6854 u116 116),Z2330,Z2330⟩,⟨Z3696,Z7377,Z3696,Z3696⟩⟩,⟨⟨Z758,(R Z4884 u76 76),Z758,Z758⟩,⟨(R u1 Z1672 1),(R Z5701 u63 63),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6967,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨(R (R Z4018 u45 45) u76 76),(R Z7621 u116 116),(R (R Z4018 u45 45) u76 76),(R (R Z4018 u45 45) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,Z7701,(R u65 Z21 65)⟩,⟨(R Z810 u76 76),Z4946,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1751,(R (R (R Z5767 u45 45) u63 63) u106 106),Z1751,Z1751⟩,⟨Z2667,Z7031,Z2667,Z2667⟩⟩,⟨⟨Z287,Z4352,(R Z7849 u116 116),Z287⟩,⟨Z1079,(R (R Z5269 u45 45) u106 106),Z1079,Z1079⟩,⟨Z1902,(R u61 Z6507 61),Z1902,Z1902⟩,⟨(R (R Z3259 u125 125) u128 128),Z7153,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z450,(R Z4631 u45 45),Z450,Z450⟩,⟨(R u121 Z1280 121),(R Z5384 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2070,Z6784,Z2070,Z2070⟩,⟨Z3524,Z7277,Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4820 u29 29) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1547,(R Z5589 u107 107),Z1547,Z1547⟩,⟨Z2429,(R Z6879 u116 116),Z2429,Z2429⟩,⟨Z3780,(R Z7447 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4099,(R (R Z7752 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z4993 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1790,(R (R Z5815 u63 63) u107 107),Z1790,Z1790⟩,⟨(R Z2848 u53 53),Z7056,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z321 71),Z4428,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1119,(R Z5319 u45 45),Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),Z6715,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3352,Z7184,Z3352,Z3352⟩⟩,⟨⟨Z514,(R Z4708 u63 63),Z514,Z514⟩,⟨(R Z1340 u122 122),Z5409,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2151,Z6815,Z2151,Z2151⟩,⟨Z3575,Z7300,Z3575,Z3575⟩⟩,⟨⟨Z699,(R Z4843 u76 76),Z699,Z699⟩,⟨Z1601,(R (R Z5624 u63 63) u107 107),Z1601,Z1601⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6899 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3866,Z7483,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4258 u29 29),(R Z7789 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R Z5029 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1824,(R u61 Z6035 61),Z1824,Z1824⟩,⟨(R (R Z2899 u54 54) u64 64),Z7076,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4476 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5340,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z6740,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3424,Z7219,Z3424,Z3424⟩⟩,⟨⟨Z559,(R (R Z4750 u63 63) u76 76),Z559,Z559⟩,⟨Z1421,(R (R Z5473 u45 45) u107 107),Z1421,Z1421⟩,⟨Z2246,(R Z6842 u28 28),Z2246,Z2246⟩,⟨Z3653,Z7340,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4868 u45 45) u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R Z5666 u106 106),Z1643,Z1643⟩,⟨(R Z2505 u128 128),Z6928,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3998 u76 76),(R Z7594 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4286,Z7819,Z194⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5207 u63 63),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1845,(R u61 Z6175 61),Z1845,Z1845⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7126 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,(R (R Z4559 u45 45) u106 106),Z386,Z386⟩,⟨(R u84 Z1215 84),Z5360,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2021 71),Z6758,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3456,(R Z7256 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z635,(R Z4792 u76 76),Z635,Z635⟩,⟨Z1490,(R (R Z5532 u29 29) u106 106),Z1490,Z1490⟩,⟨Z2339,Z6859,Z2339,Z2339⟩,⟨Z3712,(R Z7386 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z774,(R Z4891 u76 76),Z774,Z774⟩,⟨(R u65 Z1695 65),(R (R Z5717 u45 45) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6979,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨(R Z4024 u76 76),Z7627,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R Z7716 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4956 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),(R (R Z5778 u63 63) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2691 u20 20) u60 60),Z7039,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩⟩,⟨⟨Z291,(R Z4371 u29 29),Z291,Z291⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5284 u63 63) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u117 Z1909 117),(R u61 Z6603 61),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨Z459,Z4655,Z459,Z459⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5390 u45 45),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2074,Z6790,Z2074,Z2074⟩,⟨Z3533,Z7287,Z3533,Z3533⟩⟩,⟨⟨Z679,(R Z4826 u76 76),Z679,Z679⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5607 u63 63),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2443,Z6884,Z2443,Z2443⟩,⟨Z3793,(R (R Z7451 u28 28) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4119 u63 63),(R (R Z7757 u28 28) u116 116),(R u1 Z41 1)⟩,⟨Z899,Z4999,Z899,Z899⟩,⟨Z1797,(R (R Z5827 u45 45) u63 63),Z1797,Z1797⟩,⟨(R u117 Z2855 117),Z7061,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4434 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),Z5324,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1955,Z6724,Z1955,Z1955⟩,⟨Z3359,(R Z7192 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),(R Z4736 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5421 u29 29) u106 106),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6823,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3614,(R Z7305 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z703,(R (R Z4849 u76 76) u106 106),Z703,Z703⟩,⟨Z1605,(R Z5629 u45 45),Z1605,Z1605⟩,⟨Z2482,(R Z6907 u28 28),Z2482,Z2482⟩,⟨(R Z3895 u76 76),(R Z7502 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4266,Z7798,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R Z5041 u63 63),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1828,(R u61 Z6071 61),Z1828,Z1828⟩,⟨Z2914,(R Z7085 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),(R Z4509 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5345,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6744,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3430,(R Z7225 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z570 u28 28),(R Z4773 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z5483 u45 45),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨Z2253,(R (R Z6846 u28 28) u116 116),Z2253,Z2253⟩,⟨Z3663,(R Z7354 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4873 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u128 128),(R (R Z5672 u45 45) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2541 121),(R Z6936 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4004 u76 76),Z7608,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4303,Z7824,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5223 u29 29),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1855,(R u61 Z6215 61),Z1855,Z1855⟩,⟨(R u121 Z3055 121),(R Z7132 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4586 u63 63) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z5366,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2030,(R Z6762 u116 116),Z2030,Z2030⟩,⟨Z3472,(R Z7263 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z644,(R (R Z4798 u63 63) u76 76),Z644,Z644⟩,⟨(R Z1498 u125 125),(R (R Z5544 u29 29) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2346 u125 125),Z6864,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3718,Z7403,Z3718,Z3718⟩⟩,⟨⟨Z780,(R (R Z4902 u63 63) u76 76),Z780,Z780⟩,⟨(R u65 Z1703 65),(R Z5737 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6995 u28 28),Z2613,Z2613⟩,⟨(R Z4032 u76 76),(R Z7633 u28 28),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25142 ok25142)
