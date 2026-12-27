import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 630578720528236552) (lf 57349)) (node (lf 1892519) (lf 864785690750566444) (lf 1892519) (lf 1892519)) (node (lf 58829979623499) (lf 123151745384506) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090855) (lf 8855473103149164445786) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9887797121270128132100) (lf 100061195714571) (lf 693631313126834188) (lf 9887797121270128132100)) (node (lf 62125695672337) (lf 1053936879261270060) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704818709) (lf 963875879145603136) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 1103512759717183496) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 7084324427007554584600) (lf 792716003695263766) (lf 100615582834835)) (node (lf 136901614297269) (lf 1080962874132299828) (lf 136901614297269) (lf 136901614297269)) (node (lf 745549) (lf 9150548940839411433544) (lf 745549) (lf 745549)) (node (lf 3162383) (lf 1130494776270176282) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1035911484024651800) (lf 101166881636400) (lf 2080595991)) (node (lf 5033730115) (lf 1035927976699068470) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 136347898544204) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 134701583630378) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597573) (lf 3449251) (lf 720650713075810312) (lf 1597573)) (node (lf 101166882275464) (lf 900814489111822380) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921869) (lf 1026938369496236090) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 8855491120846208843872) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731785) (lf 128649974464523) (lf 7010555458514021908492) (lf 2214731785)) (node (lf 3691421747) (lf 819754096684089396) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 8486484164185122619456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105589) (lf 1130514566540247052) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 9150395792063801491480) (lf 7453250302382673575962) (lf 18143619751945)) (node (lf 34638576050203) (lf 9150611980239078457396) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658223678075989245982) (lf 9150620998433449492552) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 134702523744288) (lf 3326231) (lf 3326231))) (node (node (lf 15101075617) (lf 8412679151501408124952) (lf 122058139484230) (lf 15101075617)) (node (lf 97926681079912863791333380) (lf 963870384271835190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 1035951066443415636) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342661) (lf 1103512762401538096) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 864774695634010123) (lf 909801897425715208) (lf 10000343173)) (node (lf 1351106279510458404) (lf 1116987273641558060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1117018059967332410) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 9150639029324633423974) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 126450682920971) (lf 1071933684510818316) (lf 14161191059)) (node (lf 101716973740197) (lf 7896071253637961613364) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332377) (lf 9150620994035402981440) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248952545) (lf 1130500273425743892) (lf 17248952545) (lf 17248952545))) (node (node (lf 6789122479188201341064) (lf 83568521330712) (lf 8781505953182282924068) (lf 6789122479188201341064)) (node (lf 69823350956087) (lf 1008906378532044854) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345490641) (lf 8456405068) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 1130500274499485732) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 1026904286380720152) (lf 8781587032269226901566) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 8855473083357955145782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098313) (lf 128651317035092) (lf 8121098313) (lf 8121098313)) (node (lf 3227987) (lf 1103489673596534846) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279751708679) (lf 666609716570521612) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 8412697176895033917484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151171) (lf 8265042170506912530496) (lf 5839151171) (lf 5839151171)) (node (lf 2007221) (lf 1130494775062216712) (lf 2007221) (lf 2007221))) (node (node (lf 12147925139) (lf 1080981565829988363) (lf 8781532965983954173972) (lf 12147925139)) (node (lf 11437512780695877238806) (lf 98961684267060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087579) (lf 1117002666804346952) (lf 6376087579) (lf 6376087579)) (node (lf 3449251) (lf 1130493676490096662) (lf 3449251) (lf 3449251))) (node (node (lf 12684894363) (lf 9150449835259330035736) (lf 909818389160575014) (lf 12684894363)) (node (lf 106115691389089) (lf 8855301946572114755638) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459491) (lf 1080987063388209228) (lf 7181459491) (lf 7181459491)) (node (lf 3244337) (lf 137999849930790) (lf 3244337) (lf 3244337))) (node (node (lf 15369347237) (lf 7896017206044386557996) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 1035933474257109050) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 8634112172065223917654) (lf 15906726117) (lf 15906726117)) (node (lf 3293535) (lf 16845045830) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 155655) (lf 3342703) (lf 7010429355525432049672) (lf 155655)) (node (lf 11208532105) (lf 1026915279751823404) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 131948912148538) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436268774) (lf 9150666044325327929434) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 139271) (lf 1026920777309929483) (lf 7453205258689818394636) (lf 139271)) (node (lf 11216124835161333661712) (lf 819754092120686644) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48934106587159) (lf 1035933474257272896) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147481) (lf 1130491476795719692) (lf 8121147481) (lf 8121147481))) (node (node (lf 100065759912082) (lf 7895981166252251250712) (lf 855766398478565398) (lf 100065759912082)) (node (lf 16711622839) (lf 8855401024664405458996) (lf 16711622839) (lf 16711622839)) (node (lf 1567305452923551820) (lf 8486511190180933402696) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3293455) (lf 1130507970409906202) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 83571340050456) (lf 882802289893998640) (lf 6375596055)) (node (lf 14161584323) (lf 100064014467126) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1035945568885194836) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244351) (lf 1130534359763107882) (lf 3244351) (lf 3244351)))) (node (node (node (lf 106663500726404) (lf 3187075) (lf 7010555456314998652936) (lf 106663500726404)) (node (lf 10994520700901422022666) (lf 8412616112101741101100) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436448781) (lf 1026940568519524410) (lf 5436448781) (lf 5436448781)) (node (lf 1085498367919390896) (lf 1117015861346893920) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 105558217064459) (lf 101164465717260) (lf 5436088337)) (node (lf 12282405043) (lf 98961684119604) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 981890280339488832) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007229) (lf 1130525561656688652) (lf 2007229) (lf 2007229))) (node (node (lf 10330573015638421454868) (lf 7379517368183718068248) (lf 84668301492250) (lf 10330573015638421454868)) (node (lf 1414162721943142426) (lf 1035926878798266420) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15034212570) (lf 1053952272424058952) (lf 15034212570) (lf 15034212570)) (node (lf 3195163) (lf 1130511269347491872) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 9150548914451132366872) (lf 1071971072872398928) (lf 2617548835)) (node (lf 125357748953282) (lf 8855419040162426601526) (lf 125357748953282) (lf 125357748953282)) (node (lf 135255434215590) (lf 123153758814292) (lf 135255434215590) (lf 135255434215590)) (node (lf 3260743) (lf 134703329247300) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 1026904284635267079) (lf 5682263784414951669772) (lf 11074117765)) (node (lf 97318390292645) (lf 1008900880974118956) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 1117019159478976570) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 1117019159881777254) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 117653516222475) (lf 7010438369321756573716) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 8633941016587685855284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769417) (lf 1053947874377547840) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 1103489670777962516) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278472) (lf 1080947480969297944) (lf 792724799788285990) (lf 828750302635278472)) (node (lf 69823216672799) (lf 1080963973643714614) (lf 69823216672799) (lf 69823216672799)) (node (lf 140752589668560) (lf 1117010363385823308) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326247) (lf 1130514568150859812) (lf 3326247) (lf 3326247))) (node (node (lf 55528894275589) (lf 1035911485635477528) (lf 107758045675588) (lf 55528894275589)) (node (lf 4899528773) (lf 9150639002936354357302) (lf 4899528773) (lf 4899528773)) (node (lf 61030076604459) (lf 8412697199984778100822) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408215) (lf 1130517868430622782) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10268778629) (lf 819754091852234763) (lf 6124994649384040972300) (lf 10268778629)) (node (lf 1564849) (lf 9150593961442522431532) (lf 1564849) (lf 1564849)) (node (lf 14698602707) (lf 9150485886046581620800) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 138001058430984) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925125) (lf 1080983764853276679) (lf 6493974572352735019030) (lf 12147925125)) (node (lf 101717107859607) (lf 1026919677798481972) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 1008916274136907848) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 134702523662358) (lf 3383707) (lf 3383707))) (node (node (lf 12684894357) (lf 7896107267041817853976) (lf 855785095679164458) (lf 12684894357)) (node (lf 106115557171361) (lf 900819986669961270) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 1053967664244621388) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 134701315194918) (lf 3375413) (lf 3375413))) (node (node (lf 125906229502117) (lf 9150395803058917769260) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416009) (lf 105561572507706) (lf 5436416009) (lf 5436416009)) (node (lf 15906676909) (lf 8855491115348650704982) (lf 15906676909) (lf 15906676909)) (node (lf 3342691) (lf 1130517869235929162) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 828744803935240200) (lf 286731)) (node (lf 12416589989) (lf 864785691555921964) (lf 12416589989) (lf 12416589989)) (node (lf 128657491845314) (lf 119852807913530) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856716849) (lf 8634103170363527299168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647179) (lf 109955995090955) (lf 7453232280287582666764) (lf 647179)) (node (lf 1581233) (lf 819754093865517108) (lf 1581233) (lf 1581233)) (node (lf 52232641470487) (lf 105561572671552) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315284664) (lf 1103475376589717516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117659959222418) (lf 9150359763266782461976) (lf 7674728322658879438870) (lf 117659959222418)) (node (lf 136902151184565) (lf 8486484157588052852788) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701911) (lf 1008916276150272072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 1130517866014703642) (lf 3195157) (lf 3195157))) (node (node (lf 35736342700049) (lf 1026904284635758616) (lf 1071953475720118320) (lf 35736342700049)) (node (lf 1017928978064244931) (lf 1026920777310175286) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6913024039) (lf 117656200593492) (lf 6913024039) (lf 6913024039)) (node (lf 3440961) (lf 1103489672657010736) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 1071957875511640072) (lf 4630585349)) (node (lf 15772000427) (lf 900814491930394668) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 119855223881786) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 1035953267077333092) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1053947873035026443) (lf 909804095509413900) (lf 1543675923)) (node (lf 12282388627) (lf 1035926877187293236) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 9150593972437638709312) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884563640414) (lf 1130488178797658132) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84122774184073) (lf 8412535036313332006936) (lf 101165807894560) (lf 84122774184073)) (node (lf 1581245) (lf 1080962875072053300) (lf 1581245) (lf 1581245)) (node (lf 6510338137) (lf 117653516222540) (lf 6510338137) (lf 6510338137)) (node (lf 3178785) (lf 134700912541728) (lf 3178785) (lf 3178785))) (node (node (lf 6644097059) (lf 8412724187497681911832) (lf 7674728344649111994430) (lf 6644097059)) (node (lf 56630151028807) (lf 8634085132875273601078) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121016421) (lf 1117018059967332436) (lf 8121016421) (lf 8121016421)) (node (lf 3195211) (lf 138002266783818) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 1116976278524854283) (lf 6272559594774731063308) (lf 13221798021)) (node (lf 130303739125901) (lf 1116987273641623596) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034097864) (lf 128651317035066) (lf 15034097864) (lf 15034097864)) (node (lf 2056403) (lf 1130480481410842632) (lf 2056403) (lf 2056403))) (node (node (lf 46732801122323) (lf 126450682986507) (lf 720657310145576980) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 900818887158333492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584173128) (lf 109956800544840) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3227907) (lf 1130517865612050452) (lf 3227907) (lf 3227907))) (node (node (lf 10404224882845061103626) (lf 864774696439644184) (lf 909828290939273254) (lf 10404224882845061103626)) (node (lf 1581121) (lf 864791189114060854) (lf 1581121) (lf 1581121)) (node (lf 140752589553824) (lf 1035947767908483148) (lf 140752589553824) (lf 140752589553824)) (node (lf 3260715) (lf 1130534359360454692) (lf 3260715) (lf 3260715))) (node (node (lf 10773348927598900822020) (lf 9150666008041444212760) (lf 114355115524166) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 1116992771602710582) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630361895557480490) (lf 8855446079352376918102) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3227993) (lf 1130534361105285182) (lf 3227993) (lf 3227993)))) (node (node (node (lf 106507) (lf 98961684070411) (lf 675616914617319436) (lf 106507)) (node (lf 1958059) (lf 9150611975841031946284) (lf 1958059) (lf 1958059)) (node (lf 14698569875) (lf 981890277923455040) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 1130511267736879112) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238650343447) (lf 1080989262411497479) (lf 6272631657866327261206) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 1116991671688069172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 1080973869248577608) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 1130514567211335702) (lf 3260681) (lf 3260681))) (node (node (lf 103364831690900) (lf 8633977029991542095896) (lf 8781505956480817807402) (lf 103364831690900)) (node (lf 7121298999747529801888) (lf 8855337975369133785142) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 1053968763756265548) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 1130534359494672422) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 819749695282135084) (lf 1368103) (lf 1368103)) (node (lf 114362699776136) (lf 1026930672914726970) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826572574827) (lf 1080981566769725526) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506533) (lf 138002668650576) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 693629115311538184) (lf 548899)) (node (lf 828759099600830600) (lf 8855301941074556616748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128657491845314) (lf 131948912214074) (lf 128657491845314) (lf 128657491845314)) (node (lf 132507192107185) (lf 8634112177562782056544) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1140957193) (lf 119852807700491) (lf 765688907164893196) (lf 1140957193)) (node (lf 16174686381) (lf 8486322028001467220020) (lf 16174686381) (lf 16174686381)) (node (lf 103367511405016791359471638) (lf 9150548936441364922432) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056411) (lf 138001058463756) (lf 2056411) (lf 2056411))) (node (node (lf 48929945346069) (lf 7896017195049270280216) (lf 1071939182068957206) (lf 48929945346069)) (node (lf 16711688377) (lf 8855446060660679245876) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418639) (lf 9150611991234194735176) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 1130493677161185312) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516225552) (lf 1116976278525345816) (lf 104465953390654) (lf 10625756967207516225552)) (node (lf 55531042054213) (lf 1116992771199762486) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365607) (lf 1080983764853276756) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 1130517867491098672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 882780298453483528) (lf 2483200005)) (node (lf 26941055131685) (lf 1008900880974053420) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1080987063388209210) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 9150666049822886068324) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 109956800512007) (lf 909804096448970764) (lf 5570224147)) (node (lf 169328347856932) (lf 98964502691892) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106505241) (lf 9150611986836148224064) (lf 48934106505241) (lf 48934106505241)) (node (lf 14093884494345342271550) (lf 1130493676355878932) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101715094462601) (lf 819738703521300504) (lf 7010555471708161441828) (lf 101715094462601)) (node (lf 1564735) (lf 100060658876470) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 126450682986572) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178789) (lf 1130494776941264932) (lf 3178789) (lf 3178789))) (node (node (lf 11476983971) (lf 1008889887871205400) (lf 999903577189695550) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8855464076158700388406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016393) (lf 1117019159478976596) (lf 8121016393) (lf 8121016393)) (node (lf 3211601) (lf 16845832280) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 900814488306286603) (lf 7231790286609372577804) (lf 319495)) (node (lf 130303739076749) (lf 8486466138791496826924) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 900825483691229248) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1130488177992351752) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 981902372551442443) (lf 7010555462912068419604) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 8486403092794760036404) (lf 65424633159703) (lf 65424633159703)) (node (lf 103972048137830297449857048) (lf 1026930672914759752) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293443) (lf 1130534358286712852) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 8265006119719660945432) (lf 1071957877524906022) (lf 14698111123)) (node (lf 1441187619047604256) (lf 8265006136212335362102) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 119855223881804) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 138001058676774) (lf 3440941) (lf 3440941))) (node (node (lf 15369281699) (lf 810742494819418156) (lf 1071967769371279434) (lf 15369281699)) (node (lf 48933703852101) (lf 963875879145439290) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 8634103164865969160278) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162463) (lf 138002265882694) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155085) (lf 1080962874132037643) (lf 8781325796003048243212) (lf 1155085)) (node (lf 1071961176731369638) (lf 9150620983040286703660) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5704933397) (lf 1053947873035124800) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 1130517864806744072) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 1080990361923141639) (lf 6494019608349008805910) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1008905279020630068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331803290) (lf 8265105225299742343240) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 1130525562327777302) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 83568521478168) (lf 999892582073565226) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 963870381587398710) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1876069) (lf 1080992560946430028) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 1130507971483648042) (lf 3424567) (lf 3424567))) (node (node (lf 1324114369164140550) (lf 8633895976193365557292) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 114362699776136) (lf 109959619084346) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324327) (lf 8486529214475047567450) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359083) (lf 134706147213400) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 5534689829625983565832) (lf 155653)) (node (lf 15503646887) (lf 94563100737580) (lf 15503646887) (lf 15503646887)) (node (lf 58829174300739) (lf 125351037075514) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175194347) (lf 1035947769519194202) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988677) (lf 981884780365135883) (lf 7453178237092054122508) (lf 11610988677)) (node (lf 62126769446929) (lf 9150666019036560490540) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544182333624451366932) (lf 981890277923520576) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577650871) (lf 1130534357481406472) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 7379472332187444281368) (lf 855785094336987158) (lf 118207768879251)) (node (lf 12953526455) (lf 1116991671688134708) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 963880279876485192) (lf 794709) (lf 794709)) (node (lf 3211535) (lf 1130496975293464602) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1053925882802569240) (lf 1071957878195994672) (lf 4228112411)) (node (lf 5033746499) (lf 1053942375476985910) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 981902372551442516) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473723) (lf 138000118513706) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3473785) (lf 828753600028393480) (lf 1335443)) (node (lf 101166882259080) (lf 7896107278036934131756) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336231399437) (lf 1080981565829988410) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419117745) (lf 1053965466563592288) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473609) (lf 131948912001031) (lf 7453277316283856453644) (lf 3288473609)) (node (lf 3959857203) (lf 864790088797077556) (lf 3959857203) (lf 3959857203)) (node (lf 135254360342678) (lf 8634058116775067467840) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105581) (lf 1130517865075179532) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233365) (lf 810731504266543128) (lf 765696604954247194) (lf 48930482233365)) (node (lf 1414164371814629418) (lf 1026919679543509044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 1035937873914544200) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408153) (lf 138001058627616) (lf 3408153) (lf 3408153))) (node (node (lf 123708011454617) (lf 8486466127796380549144) (lf 130854232637510) (lf 123708011454617)) (node (lf 97926681115941660810297348) (lf 8412697182392592056374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135255904018658) (lf 1053965465221333076) (lf 135255904018658) (lf 135255904018658)) (node (lf 3162439) (lf 1130534360165761072) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 83567984181255) (lf 936823495189987336) (lf 11074084997)) (node (lf 1351106279510458380) (lf 94566456328236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843418185) (lf 125352782102586) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 1053968765098475622) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 136347495530503) (lf 8781650055176219508748) (lf 10403111059)) (node (lf 101716973740181) (lf 8043645206227906461748) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865737) (lf 1035933475868033088) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248952513) (lf 134702523645972) (lf 17248952513) (lf 17248952513))) (node (node (lf 720660063086346376) (lf 981868287690752024) (lf 828755801064947750) (lf 720660063086346376)) (node (lf 69823350956063) (lf 1026920777309962294) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025113761) (lf 1026938369496236108) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 138001058660388) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275619) (lf 8634112137980363456536) (lf 999903577189843006) (lf 55528894275619)) (node (lf 1646665) (lf 9150620988537844842550) (lf 1646665) (lf 1646665)) (node (lf 1621357445350457416) (lf 1117024657037197396) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3391829) (lf 1130511271360757822) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205138888510980100) (lf 1080958476085460999) (lf 8191020978444014092300) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 8486484153190006341676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 8412616123096857378880) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 1130496974085505032) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 117656200593419) (lf 6272586621870053474326) (lf 10268876933)) (node (lf 11437512784544503480342) (lf 963869282075770932) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6107586635) (lf 109959619117128) (lf 6107586635) (lf 6107586635)) (node (lf 3482023) (lf 1130494776001740822) (lf 3482023) (lf 3482023))) (node (node (lf 10403094669) (lf 864774699795087384) (lf 8781559997477323096102) (lf 10403094669)) (node (lf 141300197744825) (lf 9150449851752004452406) (lf 141300197744825) (lf 141300197744825)) (node (lf 106993846205060452603936802) (lf 1117015860944044108) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260721) (lf 1130514568285077542) (lf 3260721) (lf 3260721))) (node (node (lf 12148056197) (lf 8043591158634331406380) (lf 12148056197) (lf 12148056197)) (node (lf 4899512329) (lf 1053947873035026490) (lf 4899512329) (lf 4899512329)) (node (lf 15906726061) (lf 8855473100950141190230) (lf 15906726061) (lf 15906726061)) (node (lf 3318163) (lf 138003608223814) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3408241) (lf 666607517547266056) (lf 286727)) (node (lf 12416589991) (lf 1053936877918699564) (lf 12416589991) (lf 12416589991)) (node (lf 99740291179273090748661770) (lf 136347495530554) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 1080983765792981082) (lf 1974385) (lf 1974385))) (node (node (lf 253969) (lf 1053942375476805643) (lf 7010501415318493364236) (lf 253969)) (node (lf 1369155863667154960) (lf 7084369478396991160372) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 52232775721031) (lf 1053947873035190336) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 1103472078054785036) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117657945956498) (lf 8264916047727113371672) (lf 8191210135125922136086) (lf 117657945956498)) (node (lf 136901614297241) (lf 9150548929844295155764) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 8634085142770878251080) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 1130511268944838682) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 963853888913047576) (lf 96762929397808) (lf 6375858207)) (node (lf 15235326147) (lf 963870381587464246) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1053959967663112276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 134702523875376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3219847) (lf 792708307113869320) (lf 872488965)) (node (lf 10994736873683535806474) (lf 8486403088396713525292) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12248998395249496195084) (lf 1035947767908483130) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9445818464107209818288) (lf 8634112179761805312100) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5436219409) (lf 105558753935371) (lf 1071957875780075532) (lf 5436219409)) (node (lf 12148170915) (lf 963869282075623476) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 8412724209487914467392) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941693) (lf 1130534357749841932) (lf 1941693) (lf 1941693))) (node (node (lf 10330573011789929414664) (lf 819738700165857304) (lf 828753601639006240) (lf 10330573011789929414664)) (node (lf 11584834533905444192282) (lf 8855491096656953032756) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15034212566) (lf 9150666034429723279432) (lf 15034212566) (lf 15034212566)) (node (lf 3244315) (lf 137999447277600) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 963853891597418520) (lf 122058139484248) (lf 2885984291)) (node (lf 109964384813188) (lf 981884782781349942) (lf 109964384813188) (lf 109964384813188)) (node (lf 135255904018598) (lf 1035953265466703956) (lf 135255904018598) (lf 135255904018598)) (node (lf 3293511) (lf 16443179078) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 1026904284635267083) (lf 5903624713299868942348) (lf 13221601413)) (node (lf 97318390292621) (lf 1026915279752036396) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 126452293746746) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 9150666053121420951658) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 125351037140999) (lf 675621313871790100) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 8855301945472603127860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287234073) (lf 9150666030031676768320) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 134700107087892) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635262088) (lf 1116976278525132824) (lf 855785095410728998) (lf 828750302635262088)) (node (lf 11732417495893935570974) (lf 1116992771199549494) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123709957996704) (lf 117656200593484) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162411) (lf 134701180977188) (lf 3162411) (lf 3162411))) (node (node (lf 10773132750418740527108) (lf 8855491081263790243864) (lf 936856480538820676) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 1053942376819408950) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 8855419057754612645974) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424599) (lf 138001460691006) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13490004101) (lf 98959939239947) (lf 6272568601973985820684) (lf 13490004101)) (node (lf 1958065) (lf 8486529189186280128556) (lf 1958065) (lf 1958065)) (node (lf 14430134467) (lf 900825487046672448) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 1103486371437723656) (lf 8121147447) (lf 8121147447))) (node (node (lf 810731505810817156) (lf 1026943867054456839) (lf 828750302432985110) (lf 810731505810817156)) (node (lf 105015642841239) (lf 1035926877187440692) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1026930672914825288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 138001058545686) (lf 3178761) (lf 3178761))) (node (node (lf 12684894349) (lf 8265042148516679974936) (lf 101166478983210) (lf 12684894349)) (node (lf 106115557105825) (lf 8265042165009354391606) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 1080989262411497548) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 137999850078246) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565637) (lf 810742499382820908) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973286921) (lf 109956263641146) (lf 5973286921) (lf 5973286921)) (node (lf 1080994218402152620) (lf 9150639020528540401750) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375461) (lf 138002265997386) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 7010438362724686807048) (lf 548875)) (node (lf 11879620745) (lf 864785692092792876) (lf 11879620745) (lf 11879620745)) (node (lf 14631395522) (lf 123151745450042) (lf 14631395522) (lf 14631395522)) (node (lf 7583965233) (lf 8855464099248444571744) (lf 7583965233) (lf 7583965233))) (node (node (lf 253959) (lf 5100748811) (lf 747674509863337996) (lf 253959)) (node (lf 1974449) (lf 7896026217641687826484) (lf 1974449) (lf 1974449)) (node (lf 52232641372183) (lf 8043744292016778559552) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 1130496974353940492) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1253401) (lf 774702707247513624) (lf 82469278236694) (lf 1253401)) (node (lf 12416622745) (lf 8855419039062914973748) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 8486529204579442917448) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227925) (lf 137999044771866) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293657) (lf 1035911484024717336) (lf 882809992917844030) (lf 53330676293657)) (node (lf 1613893) (lf 1035927976699134006) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1008926169741606996) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 1130511270421233712) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 7231979435594699227144) (lf 1409392645)) (node (lf 129204227498147) (lf 94563637755948) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 1026943867054456890) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 8855491123045232099428) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1080969471201902599) (lf 76971720097804) (lf 1812111379)) (node (lf 819754100241744018) (lf 1053941275965210676) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526963769431) (lf 8486529200181396406336) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640382) (lf 1103469879568367636) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 101715094462613) (lf 8633895965198249279512) (lf 828753601907441700) (lf 101715094462613)) (node (lf 12685058221) (lf 1116991672091082804) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 119852807913548) (lf 6510338129) (lf 6510338129)) (node (lf 3211553) (lf 1130525562998865952) (lf 3211553) (lf 3211553))) (node (node (lf 11476967587) (lf 8486511163792654336024) (lf 882809986475393086) (lf 11476967587)) (node (lf 56630687899719) (lf 9150593966940080570422) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040457) (lf 125352782102612) (lf 6913040457) (lf 6913040457)) (node (lf 3342667) (lf 134704134553680) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7231862348606289805445) (lf 810742494416699403) (lf 6493920523659648335884) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 94566456393772) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107839688) (lf 1117024657037197370) (lf 16107839688) (lf 16107839688)) (node (lf 2056371) (lf 1130484879457419272) (lf 2056371) (lf 2056371))) (node (node (lf 29138736029701) (lf 131948912214023) (lf 828753600833699860) (lf 29138736029701)) (node (lf 1499191) (lf 7896107282434980642868) (lf 1499191) (lf 1499191)) (node (lf 103971162662587912732344344) (lf 963880277192048712) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3252619) (lf 134700107235348) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033136959498) (lf 864774696976515096) (lf 936849888703545382) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 864791189650931766) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1053962166686400588) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 1130496976098770982) (lf 3309867) (lf 3309867))) (node (node (lf 10773348927599370608644) (lf 1080947481909264408) (lf 122052099637318) (lf 10773348927599370608644)) (node (lf 5973286983) (lf 900825483422728250) (lf 5973286983) (lf 5973286983)) (node (lf 131407411962059) (lf 9150593984532266614870) (lf 131407411962059) (lf 131407411962059)) (node (lf 3277145) (lf 134703328313412) (lf 3277145) (lf 3277145)))) (node (node (node (lf 221195) (lf 981883680853491723) (lf 7453160222693544607756) (lf 221195)) (node (lf 1564839) (lf 1026915281496997932) (lf 1564839) (lf 1564839)) (node (lf 5973385299) (lf 1008911876090331200) (lf 5973385299) (lf 5973385299)) (node (lf 7986798679) (lf 134699301781512) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 1080989262411497483) (lf 6493992586751244533782) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 98964502839348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1117002666804412488) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 1130517865746268182) (lf 3293449) (lf 3293449))) (node (node (lf 103364831690892) (lf 8855337958876459368472) (lf 7453367404769078444074) (lf 103364831690892)) (node (lf 9445602264933595545776) (lf 9150485880549023481910) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772442819) (lf 1080990361923141708) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 1103478677137915946) (lf 3522869) (lf 3522869))) (node (node (lf 56628540137507) (lf 819749695819005996) (lf 56628540137507) (lf 56628540137507)) (node (lf 114362699776136) (lf 1035937872303685690) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856929871) (lf 1117010363788755030) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539301) (lf 1130525566220091472) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 6493974564656153624584) (lf 77978150488493595035746308)) (node (lf 101166882275492) (lf 9150449846254446313516) (lf 101166882275492) (lf 101166882275492)) (node (lf 128657491845314) (lf 136347495596090) (lf 128657491845314) (lf 128657491845314)) (node (lf 141303419363537) (lf 8855473106447699329120) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214731789) (lf 125351036928007) (lf 7453250294686092181516) (lf 2214731789)) (node (lf 132504104607917) (lf 8633895980591412068404) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068439) (lf 963875881829974080) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105595) (lf 1130507969470382092) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768329) (lf 8412526029114077249560) (lf 828753601236353050) (lf 18143619768329)) (node (lf 16711622809) (lf 9150593965840568942644) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 1026930674659786824) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227927) (lf 1130494776672829472) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919787536) (lf 83571340115992) (lf 1071961177267748926) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 100064014532662) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 1117012562409111636) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 134701986283568) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 882780299661443080) (lf 4630683653)) (node (lf 26941055131661) (lf 1026915279751970860) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1035953265466703930) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 1080989263351119972) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570256915) (lf 109956800512011) (lf 8191264172823892541452) (lf 5570256915)) (node (lf 169328347856916) (lf 7379562419573154644020) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882073) (lf 1026926276613275712) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018097) (lf 1130494775867523092) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954912905) (lf 864774695634288664) (lf 792723700276658212) (lf 88520954912905)) (node (lf 35738356244535) (lf 100061195747382) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 128649974677580) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 1103475378200330276) (lf 3195173) (lf 3195173))) (node (node (lf 12013887651) (lf 8486529178191163850776) (lf 1071961172301365310) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9150611981338590085174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098341) (lf 126452293746772) (lf 8121098341) (lf 8121098341)) (node (lf 3244369) (lf 138003608961118) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 94563100622855) (lf 666609715362562060) (lf 581639)) (node (lf 6936768500368374268044) (lf 8855401020266358947884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 900825484228100160) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1103469878763061256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981044251920580612) (lf 1026938369496236043) (lf 855785094202769428) (lf 10182981044251920580612)) (node (lf 11437260579116744491030) (lf 8855337974269622157364) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 1035937872303718472) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1130488178931875862) (lf 3318163) (lf 3318163))) (node (node (lf 14631002258) (lf 8412580072309605793816) (lf 855775193363628070) (lf 14631002258)) (node (lf 175926222913568) (lf 8412580088802280210486) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024067) (lf 1026943867054456908) (lf 6913024067) (lf 6913024067)) (node (lf 3457325) (lf 1130507971215212582) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 7379508371979579588652) (lf 1071978764487606360) (lf 125905692565667)) (node (lf 5436416069) (lf 981890277923356730) (lf 5436416069) (lf 5436416069)) (node (lf 9224435015574619766954) (lf 8855464093750886432854) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3211615) (lf 134704133701702) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9887652990688889487364) (lf 98964502642699) (lf 6125012663782550487052) (lf 9887652990688889487364)) (node (lf 1450033) (lf 1035922480751755308) (lf 1450033) (lf 1450033)) (node (lf 5973385285) (lf 1080969471202000960) (lf 5973385285) (lf 5973385285)) (node (lf 16712130775) (lf 134699301928968) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546404981246148614) (lf 1080992560946429959) (lf 765694405930991638) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 1026919677798547508) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126020317460381850) (lf 8412679177889687191624) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 1130534358420930582) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 963853888912982040) (lf 1071950177185234986) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 981884780365316150) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6778806309) (lf 1117021358502264908) (lf 6778806309) (lf 6778806309)) (node (lf 3522871) (lf 138000118366250) (lf 3522871) (lf 3522871))) (node (node (lf 10847144912192639614982) (lf 8855256905078282829868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 5637767226) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 8634103167064992415834) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391851) (lf 138004682096728) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 5903624711100845686792) (lf 286725)) (node (lf 11879637157) (lf 981879282807029804) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 126450682921018) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 8855491117547673960538) (lf 16175194343) (lf 16175194343))) (node (node (lf 11543879812) (lf 1008906378532012043) (lf 693631314334793740) (lf 11543879812)) (node (lf 1369129474381414416) (lf 1080958477025542188) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1761367) (lf 1008911876090396736) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 1130485979237498892) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782161559) (lf 774702703892070424) (lf 101165136805910) (lf 118209782161559)) (node (lf 136902151184567) (lf 98964502904884) (lf 136902151184567) (lf 136902151184567)) (node (lf 794701) (lf 981894678385999944) (lf 794701) (lf 794701)) (node (lf 3244303) (lf 1130500273828397082) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 1080947480969445400) (lf 855780692129726512) (lf 6375596059)) (node (lf 5570650179) (lf 1080963973643862070) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260036) (lf 1008923970718318676) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522875) (lf 1130525563669954602) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3506553) (lf 7453250292487068925960) (lf 1597587)) (node (lf 1400875) (lf 8043681230626878980140) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 117656200593466) (lf 5167996941) (lf 5167996941)) (node (lf 1153054011731837136) (lf 9150666047623862812768) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5435957257) (lf 131948912001035) (lf 792710506137124876) (lf 5435957257)) (node (lf 3959873587) (lf 900818886352912436) (lf 3959873587) (lf 3959873587)) (node (lf 135254830145686) (lf 8855419045659984740416) (lf 135254830145686) (lf 135254830145686)) (node (lf 2105533) (lf 134699570364428) (lf 2105533) (lf 2105533))) (node (node (lf 48929945329673) (lf 819738698957897752) (lf 8781415875692177211418) (lf 48929945329673)) (node (lf 1414164371814629402) (lf 8855473082258443518004) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373654) (lf 8855491107652069310536) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490073) (lf 1130507970812559392) (lf 3490073) (lf 3490073))) (node (node (lf 123158188531864) (lf 8634040080386325397528) (lf 111063023157322) (lf 123158188531864)) (node (lf 125907571876035) (lf 8486484158687564480566) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 1080987063388209236) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211591) (lf 134702926594110) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 83568521052167) (lf 999873890375893000) (lf 13221568645)) (node (lf 1351104630041640972) (lf 963864884029325356) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192781) (lf 1053968763756265530) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 9150666050922397696102) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 136347495530507) (lf 5903633724897170210836) (lf 12013723795)) (node (lf 99517816152213) (lf 8412580087702768582708) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972287513) (lf 8855491103254022799424) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 138001058529300) (lf 17248821441) (lf 17248821441))) (node (node (lf 828750302635278484) (lf 1026904284635545624) (lf 828759099599880230) (lf 828750302635278484)) (node (lf 69823216705591) (lf 1035927976698921014) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490593) (lf 1035945568885194828) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260711) (lf 1130507971080994852) (lf 3260711) (lf 3260711))) (node (node (lf 29140078338053) (lf 8855473066865280729112) (lf 1071961172301512766) (lf 29140078338053)) (node (lf 44535120453701) (lf 1035927978309894198) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361844068057160) (lf 131949851967572) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3490133) (lf 138001460543550) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205143286557491204) (lf 1080958476085461003) (lf 8781316788803793485836) (lf 9740205143286557491204)) (node (lf 1450155) (lf 8855419034664868462636) (lf 1450155) (lf 1450155)) (node (lf 6107586627) (lf 8486403099391829803072) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 1130500272620437512) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147957909) (lf 1026940568519524359) (lf 7010456384819777716246) (lf 12147957909)) (node (lf 105015777091751) (lf 981883680853688372) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586587) (lf 963880277192114248) (lf 6107586587) (lf 6107586587)) (node (lf 3514795) (lf 1130496975025029142) (lf 3514795) (lf 3514795))) (node (node (lf 12684845205) (lf 900803493458673688) (lf 7010555475006696325162) (lf 12684845205)) (node (lf 141300197744817) (lf 864791192469504054) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 123153758814284) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 1103496269055787046) (lf 3309873) (lf 3309873))) (node (node (lf 15369412773) (lf 8264952087519248678956) (lf 15369412773) (lf 15369412773)) (node (lf 5973352521) (lf 1080969471201902650) (lf 5973352521) (lf 5973352521)) (node (lf 16175177957) (lf 9150621006130030886998) (lf 16175177957) (lf 16175177957)) (node (lf 3342687) (lf 134706147213382) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548871) (lf 3457393) (lf 5903633718300100444168) (lf 548871)) (node (lf 11879637129) (lf 1080958476085575724) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 8456339514) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211025) (lf 1117012562812010586) (lf 7584211025) (lf 7584211025))) (node (node (lf 647185) (lf 1080963973643681803) (lf 738667310608580620) (lf 647185)) (node (lf 1450157) (lf 7379517383576880857140) (lf 1450157) (lf 1450157)) (node (lf 52232775720983) (lf 1080969471202066496) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754200477940) (lf 1130493675819008012) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 963870386017198226) (lf 8412490000317058220056) (lf 8781505945485701529622) (lf 963870386017198226)) (node (lf 12953526453) (lf 963869284760207412) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 8855446071655795523656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490065) (lf 137999044624410) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 981868287690965016) (lf 909823887658270768) (lf 1318945)) (node (lf 14161633475) (lf 981884780365381686) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 1080981565829988436) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375425) (lf 138001058758704) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 855785093397463048) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 8855337969871575646252) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465227) (lf 1053962166686400570) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011731607728) (lf 8855473108646722584676) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 82209907429036952849055752) (lf 963875879145439243) (lf 7453340366678639755276) (lf 82209907429036952849055752)) (node (lf 12148170899) (lf 981883680853540916) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 8486511185782886891584) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058959936815292) (lf 1103464382010146836) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10330573015638421454856) (lf 819738700702728216) (lf 7453250305681208459296) (lf 10330573015638421454856)) (node (lf 12953559221) (lf 1053941277307781172) (lf 12953559221) (lf 12953559221)) (node (lf 14967062742) (lf 1080973870188331080) (lf 14967062742) (lf 14967062742)) (node (lf 3277083) (lf 1130514567882424352) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 8412697165899917639704) (lf 130854232637528) (lf 2886000675)) (node (lf 125357547602052) (lf 8412724203990356328502) (lf 125357547602052) (lf 125357547602052)) (node (lf 1108016365720846502) (lf 1053967664244621396) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342663) (lf 16845832262) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 1080947480969019403) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 130304007577771) (lf 1035922479140995116) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353737) (lf 1080992560946430010) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023603) (lf 1117021358905032810) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 125351037141003) (lf 693635712381304852) (lf 1220629)) (node (lf 9002839869819446395028) (lf 864790092957876276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769369) (lf 1080969472141819968) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 137998641971220) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 83571339903000) (lf 882806693175001126) (lf 1269787)) (node (lf 12953575607) (lf 100064014319670) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668512) (lf 1008926169741606988) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195179) (lf 1130525563267301412) (lf 3195179) (lf 3195179))) (node (node (lf 10773348927599370608674) (lf 9150638986443679940632) (lf 111056580591686) (lf 10773348927599370608674)) (node (lf 48933703852103) (lf 9150666024534118629430) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098538) (lf 9150566962934502342742) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3490135) (lf 1130525565012131902) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13490135177) (lf 98961147199495) (lf 6493929530858903093260) (lf 13490135177)) (node (lf 1400999) (lf 8634103141776224976940) (lf 1400999) (lf 1400999)) (node (lf 14430134419) (lf 105558754033728) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 1130507969201946632) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1026943867054456843) (lf 7010483406417541988374) (lf 1237015)) (node (lf 135802505322647) (lf 1053941275965358132) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 1035937872303784008) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 1130507970141470742) (lf 3211529) (lf 3211529))) (node (node (lf 12684796045) (lf 8412616101106624823320) (lf 1071957877793341482) (lf 12684796045)) (node (lf 106115288670369) (lf 8412616117599299239990) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 1117018059967332428) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 1130525563401519142) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436549) (lf 819749694074175532) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 109956800512058) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 1053959969005453398) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 1130525565817438282) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 675614715594063880) (lf 286739)) (node (lf 12416491657) (lf 8412580083304722071596) (lf 12416491657) (lf 12416491657)) (node (lf 15705137346) (lf 125351037141050) (lf 15705137346) (lf 15705137346)) (node (lf 1657386792661942320) (lf 9150612004428334268512) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647199) (lf 5637619723) (lf 8191102043237306908684) (lf 647199)) (node (lf 16174817457) (lf 8043600170231632674868) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038939215151174) (lf 8265105220901695832128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200461496) (lf 1103478675124649996) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 18143619768341) (lf 810731500911099928) (lf 7674755344256643710998) (lf 18143619768341)) (node (lf 16711622837) (lf 8412724202890844700724) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 8634103157169387765832) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277077) (lf 1130525562596212762) (lf 3277077) (lf 3277077))) (node (node (lf 10625612834976808763408) (lf 1053925882802634776) (lf 104465953243198) (lf 10625612834976808763408)) (node (lf 46734412161093) (lf 1053942375477051446) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1026940568519524436) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 138000521019440) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 855758700689211400) (lf 2483134469)) (node (lf 128654404575394) (lf 963864884029259820) (lf 128654404575394) (lf 128654404575394)) (node (lf 5302214727) (lf 1035951066443415610) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 9150639028225121796196) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 105561572507655) (lf 999876089399001100) (lf 5570207763)) (node (lf 1482805) (lf 1080962874132086836) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 8634103152771341254720) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563509310) (lf 1130491477332590612) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954929289) (lf 8855256894083166552088) (lf 7010528450110397169700) (lf 88520954929289)) (node (lf 1548469) (lf 864791188308705334) (lf 1548469) (lf 1548469)) (node (lf 6510338081) (lf 123151745450060) (lf 6510338081) (lf 6510338081)) (node (lf 3244321) (lf 1130534359092019232) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 8855446045267516456984) (lf 936853181466984510) (lf 12013838499)) (node (lf 56630687883331) (lf 8486529194683838267446) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121098343) (lf 1053968763756265556) (lf 8121098343) (lf 8121098343)) (node (lf 3391821) (lf 138002669437008) (lf 3391821) (lf 3391821)))) (node (node (node (lf 73735) (lf 94561892663303) (lf 828743704692031500) (lf 73735)) (node (lf 130304007577741) (lf 8043744281021662281772) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962577) (lf 131949851967546) (lf 16107962577) (lf 16107962577)) (node (lf 1859795) (lf 1103464381204840456) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 131948912214027) (lf 7453250299084138692628) (lf 46732801155093)) (node (lf 30239992635415) (lf 8265042163909842763828) (lf 30239992635415) (lf 30239992635415)) (node (lf 103972048106303450790821912) (lf 981894675969966152) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260675) (lf 1130525562193559572) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426501148682) (lf 7896071238244798824472) (lf 101166210547750) (lf 10404369013426501148682)) (node (lf 175926223028272) (lf 7896071254737473241142) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1080983764853276748) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 1130500274633703462) (lf 3326251) (lf 3326251))) (node (node (lf 11611185315) (lf 1116976278928293912) (lf 130849266401350) (lf 11611185315)) (node (lf 48933166964745) (lf 105558217064506) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498250) (lf 1008923972731666518) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342681) (lf 134703328460868) (lf 3342681) (lf 3342681)))) (node (node (node (lf 352267) (lf 1026919677798285319) (lf 7674521151578461880332) (lf 352267)) (node (lf 1958055) (lf 8634112148975479734316) (lf 1958055) (lf 1958055)) (node (lf 48933972369429) (lf 1026926274868248640) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 137997836664840) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 1117018059967332363) (lf 828753600967917590) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 963869282075836468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868874) (lf 109959619182664) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 134700241453078) (lf 3326217) (lf 3326217))) (node (node (lf 103364428988556) (lf 9150485864056349065240) (lf 882798991359115306) (lf 103364428988556)) (node (lf 9445602264933595545760) (lf 900819989488533558) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772442787) (lf 1117019159478976588) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 1130500274902138922) (lf 3359031) (lf 3359031))) (node (node (lf 1324087979878400006) (lf 8043600165833586163756) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13490487432) (lf 1080973869248479290) (lf 13490487432) (lf 13490487432)) (node (lf 69826572574823) (lf 8412724223781565628506) (lf 69826572574823) (lf 69826572574823)) (node (lf 3309929) (lf 1130534362313244752) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 828750301493461000) (lf 1204357)) (node (lf 96768164659336) (lf 864785694911365164) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 8456405050) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 9150621011627589025888) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473613) (lf 125351036928011) (lf 765688908372852748) (lf 3288473613)) (node (lf 16174817457) (lf 8855256909476329340980) (lf 16174817457) (lf 16174817457)) (node (lf 135254830145746) (lf 8265123235300205346880) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056429) (lf 1130511268005314572) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233367) (lf 8486313005409049673752) (lf 747682206444732442) (lf 48930482233367)) (node (lf 9150449853405433594008) (lf 8486529193584326639668) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 105784551419033653416149022) (lf 8634112164368642523208) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 1130496975696117792) (lf 3277079) (lf 3277079))) (node (node (lf 12953329817) (lf 8043744270026546003992) (lf 107764488273988) (lf 12953329817)) (node (lf 55531042021381) (lf 8855401025763917086774) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 119855223881812) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 138000521166896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 774702701744422923) (lf 936823494653034504) (lf 4630814725)) (node (lf 24741897609229) (lf 1035922479140929580) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1053967664244621370) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 1117018060370149476) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 117653516156939) (lf 8781559983183671934988) (lf 10134659219)) (node (lf 1387137825643986964) (lf 864790089602433076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 8634112159970596012096) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 1130496974890811412) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094446217) (lf 900803493190123544) (lf 1071957877390688292) (lf 101715094446217)) (node (lf 69823350956091) (lf 963870381587251254) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288929) (lf 131948912214092) (lf 6510288929) (lf 6510288929)) (node (lf 3227941) (lf 1130496975964553252) (lf 3227941) (lf 3227941))) (node (node (lf 15235113123) (lf 8855464059666025971736) (lf 909831584239665214) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 1026920779055136822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584129097) (lf 1080992560946430036) (lf 7584129097) (lf 7584129097)) (node (lf 3260753) (lf 134706147819630) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122313) (lf 94563100622859) (lf 7453151215494289850380) (lf 1122313)) (node (lf 8707709976289488486564) (lf 9150548925446248644652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 7896107289032050409536) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1130491476527284232) (lf 2040053) (lf 2040053))) (node (node (lf 10268876947) (lf 1035945568885194763) (lf 101165002588180) (lf 10268876947)) (node (lf 11437512784544503578662) (lf 9150485879449511854132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087635) (lf 1053952271081635912) (lf 6376087635) (lf 6376087635)) (node (lf 3350935) (lf 1103469879702585366) (lf 3350935) (lf 3350935))) (node (node (lf 10805797013) (lf 8486367048604578218008) (lf 855775194571587622) (lf 10805797013)) (node (lf 106115691421881) (lf 8486367065097252634678) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024035) (lf 1035951066443415628) (lf 6913024035) (lf 6913024035)) (node (lf 3178801) (lf 1103489671985922086) (lf 3178801) (lf 3178801))) (node (node (lf 12148121765) (lf 810742496027377708) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 1008911876090232890) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444022773874507946) (lf 9150611998930776129622) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3244383) (lf 138002668585030) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9887797105876965343236) (lf 100059450884107) (lf 6272586616372495335436) (lf 9887797105876965343236)) (node (lf 35737416605713) (lf 8855491092258906521644) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385237) (lf 1116998268757835840) (lf 5973385237) (lf 5973385237)) (node (lf 16712130743) (lf 137997836812296) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279848181766) (lf 131949851967495) (lf 828759098526138390) (lf 84023517546408279848181766)) (node (lf 12416639157) (lf 1035926877187506228) (lf 12416639157) (lf 12416639157)) (node (lf 794715) (lf 8634040106774604464200) (lf 794715) (lf 794715)) (node (lf 3293453) (lf 1130491477735243802) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 981868287690899480) (lf 855785096081817648) (lf 4228128799)) (node (lf 1597507) (lf 1008906378532192310) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1117024657037197388) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 1130514568553513002) (lf 3359035) (lf 3359035))) (node (node (lf 15503515811) (lf 9150404810258172526636) (lf 15503515811) (lf 15503515811)) (node (lf 50033081294923) (lf 117653516156986) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291535) (lf 8855464095949909688410) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441003) (lf 1130534363252768862) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 6493920521460625080328) (lf 548869)) (node (lf 12416508069) (lf 1008900880973905964) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 128649974612026) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040943847) (lf 1053962168028708954) (lf 16040943847) (lf 16040943847))) (node (node (lf 139275) (lf 1026920777309929479) (lf 8781343810401557757964) (lf 139275)) (node (lf 1369155862660481040) (lf 1116987274044571692) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 52232775721043) (lf 1026926274868314176) (lf 52232775721043) (lf 52232775721043)) (node (lf 2039929) (lf 1130488178260787212) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 774702704428941336) (lf 855766397270605846) (lf 118209782145171)) (node (lf 12416639129) (lf 8412679166894570913844) (lf 12416639129) (lf 12416639129)) (node (lf 696397) (lf 8412724213885960978504) (lf 696397) (lf 696397)) (node (lf 3260687) (lf 138001058578458) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 1116976278525280280) (lf 8781505959779352690736) (lf 4228112407)) (node (lf 13624713411) (lf 1116992771199696950) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1026938369496236116) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211583) (lf 1103512761998884906) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597603) (lf 3539321) (lf 765686709349597192) (lf 1597603)) (node (lf 58827831877675) (lf 8265042159511796252716) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1008926169741606970) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 1080987064327864416) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288604689) (lf 8456192011) (lf 855785093665898508) (lf 3288604689)) (node (lf 3959840787) (lf 98961147248692) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568553951382) (lf 9150566950839874437184) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007277) (lf 137998105247756) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233353) (lf 7084369463003828371480) (lf 8191210137324945391642) (lf 48930482233353)) (node (lf 1414164371814563866) (lf 9150620987438333214772) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269373654) (lf 9150639012831959007304) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162395) (lf 1103489671583268896) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 8855401009271242670104) (lf 114361558040656) (lf 1335331)) (node (lf 125907571875973) (lf 8634058111277509328950) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387704486) (lf 1117015860944044116) (lf 130857387704486) (lf 130857387704486)) (node (lf 3227975) (lf 138001461477438) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 83568521052171) (lf 5534689831825006821388) (lf 10000375941)) (node (lf 1351106279510409228) (lf 981879282807242796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553310987325458780586000) (lf 1080990361923141690) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 1080990362862747750) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 117653516222471) (lf 6493929535256949604372) (lf 14161207443)) (node (lf 101716973625493) (lf 8486367063997741006900) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 9150639008433912496192) (lf 66526426865689) (lf 66526426865689)) (node (lf 1157561459784024256) (lf 1130507970007253012) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 828746454143238280) (lf 1053925882802421784) (lf 7010555472807673069606) (lf 828746454143238280)) (node (lf 69823216705567) (lf 1053942375476838454) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345375905) (lf 1080981565829988428) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 134701180829732) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 9150620972045170425880) (lf 936856480001867844) (lf 55528894341157)) (node (lf 48933166964805) (lf 8855491097756464660534) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 136347898544212) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 1130514569895690302) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143287027277830) (lf 94566456066055) (lf 6051207673089068548108) (lf 9740205143287027277830)) (node (lf 1450151) (lf 8412724198492798189612) (lf 1450151) (lf 1450151)) (node (lf 102157552558725185994768402) (lf 8855337980866691924032) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 134702523547656) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190661) (lf 1026940568519524363) (lf 8191048005539336503318) (lf 99516071190661)) (node (lf 105015777091735) (lf 1008905279020564532) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107521051) (lf 981894675970031688) (lf 6107521051) (lf 6107521051)) (node (lf 3547567) (lf 1130500273559961622) (lf 3547567) (lf 3547567))) (node (node (lf 10805747853) (lf 900803493995544600) (lf 792726998811541546) (lf 10805747853)) (node (lf 141300197744801) (lf 900819986133090358) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772459235) (lf 1035953265466703948) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 1130517866820010022) (lf 3326257) (lf 3326257))) (node (node (lf 15369281669) (lf 8412526040109193527340) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 1116998268757737530) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 1035945570495938646) (lf 16175177901) (lf 16175177901)) (node (lf 3514795) (lf 138004682096710) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 6493929528659879837704) (lf 155659)) (node (lf 12416508041) (lf 94566456180780) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 117653516222522) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584210993) (lf 8486529217773582450784) (lf 7584210993) (lf 7584210993))) (node (node (lf 253963) (lf 100064014286859) (lf 828753600296828940) (lf 253963)) (node (lf 16174686381) (lf 819754093328646196) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1116998268757901376) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315284664) (lf 1130494775330652172) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117659959230615) (lf 8855211858086892765208) (lf 7453367393773962166294) (lf 117659959230615)) (node (lf 106115288703129) (lf 8412697181293080428596) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825498701915) (lf 9150593976835685220424) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 1130514567479771162) (lf 3178773) (lf 3178773))) (node (node (lf 35736342749209) (lf 1008889885857841176) (lf 999895880608448560) (lf 35736342749209)) (node (lf 15235375299) (lf 1008906378532257846) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1117010363385823316) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1130507971886301232) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 101164197281800) (lf 2483101701)) (node (lf 11611234467) (lf 9150485875051465343020) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 1080983764853276730) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011597390000) (lf 9150621013826612281444) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1204243) (lf 981890277923356679) (lf 855760900920426508) (lf 1204243)) (node (lf 12282388643) (lf 1026919677798334516) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 8855446067257749012544) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826438225983) (lf 1130485979774369812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954929301) (lf 7896026202248525037592) (lf 855785095008075808) (lf 88520954929301)) (node (lf 12953559213) (lf 9150666023434607001652) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1117002667207360584) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 1130517866417356832) (lf 3293467) (lf 3293467))) (node (node (lf 3422871587) (lf 981868290106933272) (lf 882809985267433534) (lf 3422871587)) (node (lf 125357748953220) (lf 8486511180285328752694) (lf 125357748953220) (lf 125357748953220)) (node (lf 7584145509) (lf 1080989262411497556) (lf 7584145509) (lf 7584145509)) (node (lf 3162443) (lf 134703731900490) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 1116976278524854279) (lf 6124985642184786214924) (lf 13221666949)) (node (lf 95119232770189) (lf 1080958476085788716) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430984) (lf 1117021358502264890) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056419) (lf 1117024657439916144) (lf 2056419) (lf 2056419))) (node (node (lf 29138736029715) (lf 126450682986503) (lf 6493974571253223391252) (lf 29138736029715)) (node (lf 9002857884217955877012) (lf 900818886621462580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426767385) (lf 1116998269160849472) (lf 66526426767385) (lf 66526426767385)) (node (lf 3219847) (lf 1130514567077117972) (lf 3219847) (lf 3219847))) (node (node (lf 50031738740763) (lf 7379562404179991855128) (lf 101166210400294) (lf 50031738740763)) (node (lf 12886466742) (lf 7379562420672666271798) (lf 12886466742) (lf 12886466742)) (node (lf 1153045214564843680) (lf 1026940568519524428) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244331) (lf 1103512761596231716) (lf 3244331) (lf 3244331))) (node (node (lf 10773348923200854310916) (lf 1053925884144992280) (lf 1071967769371164742) (lf 10773348923200854310916)) (node (lf 5436416071) (lf 1080963974583681078) (lf 5436416071) (lf 5436416071)) (node (lf 1630363545428901930) (lf 981902374967394390) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3178841) (lf 1103512763341062206) (lf 3178841) (lf 3178841)))) (node (node (node (lf 109961364447364) (lf 98961147199499) (lf 7231799293808627335180) (lf 109961364447364)) (node (lf 1564843) (lf 8855464070661142249516) (lf 1564843) (lf 1564843)) (node (lf 14698569923) (lf 963875879145537600) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 1103489669972656136) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238247673875) (lf 1035953265466703879) (lf 720658409657204758) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 1080962874132234292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 1053952271081701448) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 137998776188950) (lf 3227913) (lf 3227913))) (node (node (lf 87971266199692) (lf 8486403077401597247512) (lf 855777393594843178) (lf 87971266199692)) (node (lf 141300197630113) (lf 8486403093894271664182) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007363) (lf 125352782102604) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 1103512761730449446) (lf 3473717) (lf 3473717))) (node (node (lf 8412526040113556504708) (lf 7084369473998944649260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13960290500) (lf 1008916274136809530) (lf 13960290500) (lf 13960290500)) (node (lf 62129856929895) (lf 9150666042126304673878) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457381) (lf 1130534361910591562) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 675614716802023432) (lf 548883)) (node (lf 12416589961) (lf 8633941012189639344172) (lf 12416589961) (lf 12416589961)) (node (lf 15705260235) (lf 126450682986554) (lf 15705260235) (lf 15705260235)) (node (lf 132507192107217) (lf 1026943868799320160) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961593097067841011718) (lf 117653516009483) (lf 7010528436916257636364) (lf 9961593097067841011718)) (node (lf 12953460909) (lf 8412535051706494795828) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 8412679173491640680512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 1130500272888872972) (lf 2056427) (lf 2056427))) (node (node (lf 13745439023113) (lf 810731501447970840) (lf 936831191771381782) (lf 13745439023113)) (node (lf 12953526425) (lf 8486511179185817124916) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451407) (lf 8855464086054305038408) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 1130534358689366042) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884619280) (lf 1080947480969510936) (lf 936853188446388286) (lf 10625756950164884619280)) (node (lf 55530505183301) (lf 1080963973643927606) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 1035947767908483156) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 1130514568956166192) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 855758701897170952) (lf 4630618117)) (node (lf 1417261) (lf 981879282807177260) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1053965465221333050) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1053967665586847844) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 109956263641095) (lf 7674755338759085572108) (lf 1812127763)) (node (lf 29140480991253) (lf 1116991671687921716) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882121) (lf 8855464081656258527296) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884026638398) (lf 1103472078591655956) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715631349911) (lf 9150404799263056248856) (lf 765702102512386084) (lf 101715631349911)) (node (lf 1548461) (lf 900819985864540214) (lf 1548461) (lf 1548461)) (node (lf 53332690018385) (lf 125351037141068) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 1103473179177041956) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 9150593950447406153752) (lf 104459510792254) (lf 15235063971)) (node (lf 56630687948871) (lf 8634103147273783115830) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584145481) (lf 1080990361923141716) (lf 7584145481) (lf 7584145481)) (node (lf 3178833) (lf 16443179096) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 94561892663307) (lf 7010429357724455305228) (lf 188423)) (node (lf 103915460010125) (lf 8412679162496524402732) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430984) (lf 136347898544186) (lf 131956429430984) (lf 131956429430984)) (node (lf 1859763) (lf 1130485978969063432) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 136347495596043) (lf 765693306419363860) (lf 46732801122309)) (node (lf 34638307581975) (lf 8412616116499787612212) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 1008916274136842312) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3285391) (lf 1103512760522489876) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 8043645190834743672856) (lf 999900283486847014) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 8043645207327418089526) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 1117012562409111628) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 134702523793446) (lf 3391789) (lf 3391789))) (node (node (lf 12148056227) (lf 6715425585324827770924) (lf 999910174259609674) (lf 12148056227)) (node (lf 4899528713) (lf 105558753935418) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234498218) (lf 8486529212276024311894) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3293533) (lf 138001863344196) (lf 3293533) (lf 3293533)))) (node (node (node (lf 614411) (lf 1026919677798285323) (lf 675616915825278988) (lf 614411)) (node (lf 1958079) (lf 8855473077860397006892) (lf 1958079) (lf 1958079)) (node (lf 5704933445) (lf 1035933474257207360) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 1130514566271811592) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 125352782102539) (lf 747680007421476886) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 981883680853753908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868826) (lf 8043744296414825070664) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 137998776336406) (lf 3178765) (lf 3178765))) (node (node (lf 103364831641740) (lf 900803496814116888) (lf 909820589123387434) (lf 103364831641740)) (node (lf 9445602264933595480224) (lf 100061195894838) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8634112179769926238370) (lf 126452293746764) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408183) (lf 138001058709546) (lf 3408183) (lf 3408183))) (node (node (lf 1324114368157466630) (lf 8412535047308448284716) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13960290440) (lf 1117002666804314170) (lf 13960290440) (lf 13960290440)) (node (lf 69826572574799) (lf 9150593986731289870426) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342697) (lf 138003608223832) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 7010483398720960593928) (lf 1335429)) (node (lf 101166211170440) (lf 900814488574951468) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436448843) (lf 981902372551442490) (lf 5436448843) (lf 5436448843)) (node (lf 132507191877809) (lf 1035951068054077536) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 128649974464519) (lf 8191120057635816423436) (lf 5435957261)) (node (lf 1466419) (lf 9150404814656219037748) (lf 1466419) (lf 1466419)) (node (lf 122060220809366) (lf 8412697187890150195264) (lf 122060220809366) (lf 122060220809366)) (node (lf 2056381) (lf 137998105100300) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346057) (lf 8855247886883911794712) (lf 765696603746287642) (lf 48929945346057)) (node (lf 34638576115755) (lf 8855464075059188760628) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 8855473093253559795784) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 1130500274231050272) (lf 3293463) (lf 3293463))) (node (node (lf 15100813465) (lf 8265105198911463276568) (lf 12348751942) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 9150548930943806783542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 1026943867054456916) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227973) (lf 1130525564072607792) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 83566776221707) (lf 74772696842248) (lf 9463472261)) (node (lf 26941055082509) (lf 1080958476085723180) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1080989262411497530) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 8855491124144743727206) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 126450682920967) (lf 999876089399148556) (lf 10403094675)) (node (lf 169328347742228) (lf 864790090139303988) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769429) (lf 8855473088855513284672) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 1103478675661520916) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349897) (lf 83567984459800) (lf 855774095059959844) (lf 101715631349897)) (node (lf 35738356211743) (lf 981884780365168694) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332287299617) (lf 136347495596108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 1103478676735262756) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 9150611964845915668504) (lf 936853182003937342) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 8634112154473037873206) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121000009) (lf 1117021358502264916) (lf 8121000009) (lf 8121000009)) (node (lf 3342673) (lf 138004682702958) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 981879282806915079) (lf 7674512144379207122956) (lf 9739988966106397196292)) (node (lf 8707655931444491223180) (lf 963864886713696300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 8043681241621995257920) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 1103473177297993736) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190675) (lf 1053959967663112203) (lf 855765298966937620) (lf 99516071190675)) (node (lf 11437512784544503578646) (lf 900818889976905780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087627) (lf 1080973869248512072) (lf 6376087627) (lf 6376087627)) (node (lf 3416479) (lf 1130491477466808342) (lf 3416479) (lf 3416479))) (node (node (lf 10805797005) (lf 8855301930079440338968) (lf 8781505954281794551846) (lf 10805797005)) (node (lf 106115691421873) (lf 8633941017687197483062) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181459523) (lf 1053965465221333068) (lf 7181459523) (lf 7181459523)) (node (lf 3211569) (lf 134701315047462) (lf 3211569) (lf 3211569))) (node (node (lf 11611185285) (lf 810742496564248620) (lf 11611185285) (lf 11611185285)) (node (lf 5973286981) (lf 1026926274868150330) (lf 5973286981) (lf 5973286981)) (node (lf 16175177963) (lf 1026938371241181270) (lf 16175177963) (lf 16175177963)) (node (lf 3277151) (lf 16442392646) (lf 3277151) (lf 3277151)))) (node (node (node (lf 81000834017446539126980612) (lf 100060658843659) (lf 7231817308207136849932) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 9150638997438796218412) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 105561572606016) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 1130525561388253192) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 6715389545532692463640) (lf 7010555464011580047382) (lf 84023517546408279781031942)) (node (lf 101717107974297) (lf 1053941275965423668) (lf 101717107974297) (lf 101717107974297)) (node (lf 745557) (lf 8855401035659521736776) (lf 745557) (lf 745557)) (node (lf 3326221) (lf 1130493676758532122) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 1026904284635693080) (lf 936849889374634032) (lf 6375612447)) (node (lf 4765294659) (lf 1026920777310109750) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 131949851967564) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391803) (lf 1130517867088445482) (lf 3391803) (lf 3391803))) (node (node (lf 1499303) (lf 819749698637578284) (lf 1499303) (lf 1499303)) (node (lf 58829040083011) (lf 119852807847994) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503521126143666995278) (lf 8634112174264247173210) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3457387) (lf 5460866824533992112136) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p39662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ac0518e78a5533c140c08ee6a54f3d0c11c8f76a54320a438b4eab80ae3aaa93fc057005e028408d926f80be49b604b926f0dd50ec6402872c8127024c1348fa281270ec4049869f0d3a09ec137825c94131274085486790ce1cfa1d8ca0905a64a8404982531f464a9c74180a300aa0ec479a824f1f1209cc0b38f711db249ec016873f0d961bac02f8fbf022e0b9c77d4a0987623cd4504834e87630ec49538e8287634a84049824f1f1209cc7b881ad04a63e8c03a926d069e0d441d8526da542024c1298fa3049e3e240d682d324da49fa953c2151f7d4a96414873ea54720ac39452a1812609a494fc69f0d3a09bc130529d8d3214b294dc8290f454a6604b92978e524a3641587028127024c7df52898e62065a941c73f10521cc293cc6cb0dd6017a755c0b7012e1c0438187050d961b3c36987310e521c6c0cb81530a1a03e2049c09304de3e2403a827304d23dc47d181ad04723d44755834f06a20d8479a83b1042a3a0a1d8c3b10226048408d8ed91df6498605e81088763029c93c8059032a1cc439a86cb0da61c0439f86ef012e07dc03383b11fcd3aae1378f89012609a47d182391ea208ec75582731ee206b416982e71df60854741926d1e6a057c0b39260a4db01640fa873f0d961bac051927924da046c001805ea4db016408d80f724d707d4931c71d100a1d12930cf17016e060402c8ed9042a3a0c08b802d014647ae07b805f0e2e219e41486ea90bf1ccc172c82b0e21024e04982e5069d1b8624e810e81270d441378f890d321b8442f809300ea47aa370c09304de3e2403a926d10ce1b841a891eb84d23e8c9358f3514130d847df46e1869e28241378f8924da09cc1a786971502283c04992630dc2194c3238efb05ea498418482fd060e117c54389eb122619a48f182a323d6206c4188810a4db4a0c1a880930d3201d49448ffd04e609a47b88fa300b249b2944d28925194a4e01f8084a5131a6434b928125114a0e941928d81261a6477d928d1ffa4a5c137852d1f121214930d293015e02dc9305297a51a3ff477d805701261a641a8826904de3e8c7c4807524db49ac9368f3523ea3fd2946cefb00ae024c34c880d0a2a4a3403b84eb1e2e056c13780af1f124a4c1a8809304d23e8c93592751e6a027494ac15f1d554a4e02b834f05a609cc07f8f7125231c7c0d681f5251f1b6c3a3528d8d321a5c7f784e11e2e4a2e0ad802508354a2678b84eb082e3fba943c8330ff720b43fd52858e8e025c36d8708a50728241a752818d3249da93ec2e706c20d3a93cc69902f205ec93c527b835a07d2049c0930d3209cc137927b1ee23e247fe81ad0a5a14a4242927d069e0b4c0fa87450dae1c749408f1702b602bc06180bf1df63b6407d81191ff54a060c0927f94123bea931c69905ca0d3c139826904de3dc47d18f8900b201d4931927b1ffa14a493ed27d1e2e05e40d08f34a4fb1a640ad81a101863cd40bd8efaa4f71a640c4818524f33bec78b92778186056a931c3510d3249ac79a926d1fea47d47fe880d24ea02740518eab1d06498c0425275850a49ce04b92718eba49be4148700a4db02ac142875d0d961c0404b842f1fcd49ae34c80a7050a1d743b186cb0dae1c0439b8097101a3ff4934c52924cf14bc0cc480d88763f9a371c6e310194996285854ea4c71a74327863f008601142c55261a4ba3c5a172ca0905c9497e0f2921ca4bb1a640ad42e585ca3dc47fd86510c9e191c77d85a5094649742478fe6a4bb29643bdc5971fcd1b86370877a85cb0b947df46e18dc228261738fbe8ef73bec7fd86510c8e128c7f3848f14ad1b861a789f714e60ce433886b314120a947fd88350dc21de47df8361062e0b7c79a811d12191b9e373877aa46f48dc3be46e58dca209292dd2430dd31ba44175259820a0bd292bc6650d6948be917877ca4ab0a8c929c68b0576494640e924f905a1daa925c661249549363c883548dd31ba440d868aa4970aa416543058cfa197435f83050d211a3e32e86bb0d1d492632e86bb0d19491e332868aa48b1ba43c652438ce21ad2920c19306ad48fe374878d06ad48f61ab82df24771e343bac8310ee91db63b683570dc21e4291cc82f246f20c43b4523585420aea919c06d07ed48c607982de902b205431d47258dca1c92917c831103548b632e868ca45706842a852298dc21de416f47c790621f1a913c8210ed9489601180250aed488e141819106b54886338834105b9487e00e802507554876330830d065a0b2290cd2192437486c2d785bb1ae9486e6be85b11ae548666b68d6b0b6a359a90bcc03181616ec604503da07a410c1e7903e8d2b1af434a503d87ca0f4c81e5215850e1cfc909c8290eb9484619786ac827704ec037520f800e000c000842f079a123c1dc80f90f524836402871c836f06d40db865aa4171894135862ea413192432a84a0a40f1afc34a52058cf21a4a901c4db23ea47ea3ecc8290fb1480632e8694a3ff1a5c62844a58f4620a43db449f894a192c24f51fd8a8e1ab22a0c5410d5947ee73b84eb1cfd47e633081e50b1947de1c38412a3eb150c29451f387da01ba8f8c66b23df133434551ed86621ab23f6c82d0fd947ae2ab863aa3d31acc8f3c81b23cb20c441751e38cd212ec34551e18cd61a2a8efc68b0c6a0ae28eec2a506760c8a120c27f0481) (ReplayFast.packedGroup 6 0x39dc7f880a324292826940869f02e61b6c36b80930d32282452c8433087e10f47ee91f51fc5282634c86510c8e02ac051809d1d4639448fa813500de00745044a59a53e4b7436d82730c8e193c2d692810dae024c34e869b14b218ac954927d04763a7c75183d1253a394293ec69714ea29ec2f892c694b349f496992810d361a6432886470c7e47d497a823b14c629ec5158691093a29e452c8515096e3fda97ac0751d1e3a1c75492f51fe14bee0bc809700fa4be638088290ded4bde0258084a5bb4b741378e631ef64bdc975c3d51f054b7636d928125394aae34b8c4b0be2311294ec69f240601bc09a813102e1480e34f8fd7807e01040ba46db84e64b4c323864f0b5a024c36b83c31fae09bc36d8e931ea63dec04e843d2406398c036869d0d36191c31f86270d1a3e0c3078db7138a131c722520380564ac403181f70dd6006436587a307751b6e9408fd704de4ab41e182730c8e193c2d680930dae1a6434b9203253a4aac20b86daa55701b4975529d8d32029c051809d1d1239448fa929ca4074aa4055809d1d453f5e1e182730c8e193c2d692810dae024c7eb826f255a4bdc90192ab2551480e96b86db8d321a5c36e86db014e028c72e8e591cee480c2e48dfe8dbb10e421e8fd88db74b4c34c86970db63d847868fd91fe217243a18c451bfe1b4c0a792f28db71b747f8874725621b6c73b87ab25b91b7634c86971e023d8c2e48383188a37fc1dd814f0f5a025c36e870aa5631cfc3a386cb0db61bac3d592b0a5ef09cc13792d301261b5c7a98f7b1cc610f405192d71efa0e0c1dd87a30f561b2c36d86eb0e8e018c00281f6a5eb1d0c0c286d325e71c1404b52ed812e1c0438286cb0da61bac3d392b1a562018a7ebc2730c8e193c2d680930dae01b47eb92eb25d94bc604b83bb0e0a4bbe40c87a6a5db01b436b80930d3a1a6c313860f0c8e1a6c31f868d138a36dc72284c704de3e0a975d2d30c8e193c2d6869d0d3618fc313868d0c1e27149758db71c8a1d7426386cb1ed61cfc7f852e98e8e1f8c3d552a980ea4b4c323864f0b5a1a7434d862b25524ba47f8873f0e861b2c369875d0e0a4bac3088fdd1e223fcc21e8185012d4bae34b8e3f188e089c14352e980ea1a5c7b38f011eda10cc30881851c7e311c04b82270e124b9e3b28286a5a7016402d8f60a55301d434c8697255210cc3088e3f1c02311c11382870eba1b2c380873f012e3fc40a78f00a5531a647b38fdd1fe210f49734fd7878609cc323864f0b5a024c36b86990112023405380ab1fae4aa49698f671fba3fc4973c7470db61eac1df92df890a14b2969c69d0d361a6434b91f50c4e4b5c796860f0b9238fa954c69925be47d41378f1c9faf02ac044929d25523f5c96992df84de3dfa969c06d007e1a7c34e86530ca2193c323863f07da161424e810f02160b4c1738023017a07e410d82cb1ea6093c0f752a984de3e1294ec0a7253a3ccc93e8fbaa53b029c0448fd71fe23c6c93e8f589fe306b40fb4fd78156029c04680890e8e1b6c3d58fd71e5649f47d64fd787860eec1df837f09163fc41f68fd68daf09cc0498f55253a4aa404386d704de3dd496992dea5bb0e0c1dd52d3807e06b496987410d9e4b72972d2d100b21a6496b8f9725c714b42428f9525c316741c183c0a5a7016496952df9cca028478f927d04414b763a692d71f2e172411592db846e021296bc699259b1a5c20b46d7a552022c94e82731eaa0164773826f1eea06b496b8e6501423c7c0af92cd1e0a07d405b87450dae1c7407b811702ce3b0296bd29d04de3e3401f869f0d3a4b5610a92c8a59f089c62352c984ba0212954d29d04e63d5404992cf04de3dd496492a925a94b260d6805925a64a0478292d100b21a643a187470da61b6c38287ab012e4b5c0c28f1f1f3e47d49648f98a59f01d496752d5a5a2016404b87050da61d0c1378f75035a4b4a967c26f1ee94b3616992cd069d4aa696b92a92597057c78f529d81264b441398f5500b21a6474b826f00e23dd494e834f259e4b5404b92d71e3e4b2c77381891f3e4b660d08528a59706b402c869925023c147ca81850b3a3e7c0fb91f525963e6296bc17902f63c149408ee6a5ab06b402c87050da61d0c969c59503ed4b3e94e834f1d2e026c78f92cd86c23e3294ec2730126193c32385a5259a3e647aa929f04de3dd40d6805905a607d43a286d70e3a1d0c36987051d2e01c496886990ca61944323929d012e026c04c8f1f1cca47d49678f9f05ea3b9c10a8f41047a16547ce84a1091a2962968c43d1f294b3e74b80710d3247d47cf843f012e026473281350d3247d4940869f0ca2191c0ba80bd14114a7634c929d25023c140c281791f3e47d478f52cd9eaa09bc7ba81ad00b20b4c0fa87450dae1c743a186d30e0a3a5c038809f0866025c94e92811e0a06147cf92cb8e8e1b6c3d592c98866016434c852d090a3e747ca83cd0b3a0efa94ec2d31eaa016477392a9031249747cf80af017e4a74760848501f604647ce52c78d2e29dc53e85f915094b1602f800301ed0a26055843305114b0e03d828525831be495fc82b0ebd4af640c871aa5771a5c6668cc50bf232fa95cc69d0d36189a95bc71b256b20643824289812e184438482890ecb1b6c3b252b38b2617fa958c00707754abe02d8eeea55b01cc03a8f02a557)) (q (ReplayFast.packedGroup 6 0x39b47c780d91d3608ec7bc8933836608d206cc0a3266e4a0477681631d8e02c408b86cb265a036218fd339037308dc34f869b0d2e0ce418f8a9b05a60a941a2833b199224cc7818235004606e41328f0106e60b5c18b81091db524ce34b8339046e194c5d8921d165a24cc564c23500464972499c63f0c9e1a7434b89331e792a6e18f8339054e1df441887690d3e194c323869b0d2e2a6c99a833d1592388c94082f316be0a441b95335863e0ce499d92811c452b2631f864f0d3a1a5c99a830305fa2b2415c81c10b0e4cfa99ac63f0c9e1a7434b8b5f266a0ae40e0934095370c7c19c86530c8e1a5c54d42a78ca6191c34b82a706720c7c19482a515370a8c711928126760cf499e8a9b040e4cd417c8b5e95374a0434f863f0d32194c323869705e62a6c16580bf02b54cf632986470d2e4cf499a921d05e62a6a99ec69f0c7e194c34b8ac916be0bf41644e23846e1a5c7818235003e06cc1328eff1e0a08fc0428e86863f08dc18f933d1c460cf49a18eff1e0e4d1631f864f0d3a1a5c2c3933f16be2edc0e39334a67f0c0c17e8ac9038e32d2711c63f0c9e1a7434b8bcb267e3bfc9a282fd1c454d1634f863f0ca6193c34e86970592388a99fcf07046e4cfa99ec31f046e1a5c1a2833b19924cf49a1cf07267f0844782823b25523a1a99ec63f0ca6193c34e86971dfe4874711cb2d1267071c2c38e36863f0c7c19c869712660d1419d8cc91762388c34b8317139e194c90e8b2d250218fc34c864f0d3a056c05f91ef0b0e38dc0e38eb91e3147be112836d02be1b3c74b823d1e81388e34f869b06ea057c74c823d1e852ec634c86971c0e1a7c34d8ba706ea068427e8e22974f070434f869b0d2e084418c830d062e0ddc7268b2d139e0ae40d087731c461e6441391f092674a0418f83390d3e194c323869b0d2e4cec19e933d03822e9c103821105f22d7c99a8319062e0ddc5e48933057219943b981a10f322ec441391ee974f4a0434f86990ca6191c34d8697174d4cf6940869f0d32194c323869b0d2e4cf45d3c2f3174e2d7c1ba81a109fa2ec299ec6530d2e4cf417e921d16bd4cf6940933b0c7e193c34e8697267a2a6c5af8319062e2f244998665267e4d060e38587176d4cfe34b82b90ee61e64413868b098e2e5299ec63f0ca6193c323869d0d2e0be418183090406331c2c38cbd0b6232d299dc63f0ca6193c323869d0d2e2f2c17982f90612081c1018e4d0b0e390c2d88e36854f0c9419382a7054a0a8c3885339a6663c22388c71126663c2473692811dda4ce474d816302be3b1c792811525023bb40af8f2502f6058c763805701ee1c5c38e8829100a1c3c3a280d924f600e47ad82091e894ce611e823b1e8a084c7c747118d324ccc78492811dda4ce4792815b02be02fc74d8ec70132045c3885339a5023bb4050811b0e234cdc02a805f0dd61bb4414882b0e7e1c4493d8f5b01b23a6c11e823b1e8a08147c740d982c603647635337805600b474d81631d8d4cd6181830d15354cce13b933184d20d82997c2a5068a0c92417c831105e495a996c71110561bb2995cf030b923c3a8fdd1fb1cb14ca69698f531ef6165c0fc532784f60882992d2d71fb14c8e21d8f60a64302fc92e4eb99d720454770531f84f60d8298ec2e702114c4e414874a8d9f4c4c3678e92a6370d4414552f580b249ec97a81f8a63320643a15317822e03da98ac0a3013a3942989c23f04763cf2988c735261f206437746cb80b21b2a986c5c91ec549f621e8f6094b3015c04b92b701fd1b5e34c8485092614b47b643618dae09cc1b092d71ec51b5e96b86d68db702ac04b46d78dae0d847d846d780b20d8404986d704e61a7434d864f0c8e49f410a86270b4a4b5c307859504de3df436d8a58a58f20c43be527d8dae09cc049869f0d3a1a6c32786470c4e1694963826f0c1e165412e8f3d0db649f2963c69d043a1a7c137825d0c1e4b1c11c823f25263a4a79cc3d51fd52cae05380a31cb90d861b080930dae09cc34e869b0d321a5c32786470c4e169430785951c0238fc2008d728ed71d3436fd2bf050d1b3e11c8e8c8277010409d436184e60d847ac46cb805a017a1b0c09304e61b5c1378f530b920ce43658f1b06c20d3c18482fd0d3a1a6c34b864f0c8e18fc31385a50c1e38fc6268e4b16564aec2d882a306ae38cc3c785870dbe07043b582b88d97024c13986d70d9e09bc7a985c91dc6015c21c80770d3a1a6c34b80a702f6025c38086cb0eba189c3079273051608e41a88f39069e08541838e610236272a985c60f24e54c1e7b193058b3a3f62367c6cf260a4c1a984c82b0df149ce9398286a60f09cc04985931ec14c16367859501254c0e169927aa603165478052ff8d32029c0558f1b23ea3d9a97ed1e50fd54bd62ce8f7aa5bb01d402c81ad1fe24b3e1158741256b20ac3a64a09a56a1d0a401c1a106f51b4e02c8ff08d9f4a0404986d704e6193c32385ad25ba282436782370472183c96b86d30b924aa47a446d38dba4b4c34c86971bfe17fc40186d30e863fc478084e71ec54aa602480848db71a5c9678e3e8d9f4b7403a827325a64a0404986db1e0206b47f887410d9e1d3411585c925ae3c3a94fc5f11c051b6e96e86db04e64b4c323864f0b5a4a0404986d725ae4a7c307929d14b14a7e34c86970b92139c6ff4a599ec6) (q (ReplayFast.packedGroup 6 0x10dc04b527f9f1e0b5c7735251a57a1caa922c01b012e4a34366523f8e1208a43f18752a3ff47fc78b424983660922909c7a7077147fe1908f888f3f20643cf51ef84ca3d4a79ec0bd26391eb63c587ac9db74be404b4eb18e06025a65ec321012e4a5c0a84c379eea0c847c742498d2e092411a4bcb97820d147234bc980aa026403d806117634c3c37d4ba780ea08a2596d25d017e05da540c125023e3aba53ac33d06a929b60c4818724ae0c9450bc8330eff20b43bf49f9a57a1cd24e7c8050ea1251e3df878b0dfd22c63f186fc913f1f343c846d98fc61b6241ccef90d5e3bea40fc8050e0d1b9637287c48efb48fc3be47cd9042207a3e1c709012d1d2e78492811dd91b7e3e687e710710c7e41687c28513045415d41b985460aea06cc0d903724ccc1449281063e3bb43a58f2502f6015c7c7869902b600944588f8f1ef201d405386990d2e106c7e3889f04ea3d6c96e81ad0b1e08ac304874d0c161b7a44fcf8f1ef201d4053889f1fa122c69408eed02f6029c02b86990d2e09c420b8fd11f8e01dc44fc43926151d2e18f92811dda015c7c786990d2e056c0af8025017e3a6c7638071013a00cc03d86f90dee20ac41487030ebe1d2c44f827108360a1c7e88fc70c2210e47e4809723ea06247e6489f9d3601c47bc822b035a06ac7ad8f45040e3e9a377cf8f0d3e1a6434d835106ee056c0af80bf1d363b1c038809d00664b0a18fd2810d3e193c323869b0d3a1a5c377889f063e251c1b9837706320c340af826104c6081c0f082710b4a22c44e78b2d17960a8c5d349cf91621a5c1a28bc9176e16c45df48b18d2e313c61e85b11889227e3298647113d1bbe3298647113e0d4434b86ee85134ccc34b8f0911620a241a886ef97621bbc8ff428981b24ccc78488b1063e06e4782869f0d361a744a3837305123c0c95689f904ba3c0410a81ad1cb208ac051888b8e96484c14242898d361a7c0dc93331e1222c44a3837706e60c5c1868f0501b21a5c13682711e023c5c02c8a8105122cb44e78bcb05ae3b6c08480bd14da3ac2144c6990d2e0d141a386af11163c5414491f51e21251e34b8946916306e478293331e12036432986470d2e0b4c0ff8f0105e2016418182fd060e285c11282711e2e29d477e817d06a6029c4589275087a3c3253acf171e0a1a6434b8a8114ea33241a386af1e2a47d478888b105112a0678b8f050d321a6c34e869723fe1abc78a91f51e2218ac53ec611189929d634b833d165a273c15183290efa20c43b482bb14db03546e04a1780b23c0c95681ad259e49ea4fccf090d3e1a7418f825d040e3c1a4a3cbb117c50c7e34b8c37141506e606c9333051a0c7c78481b90c7e194c32786470d3a1a5c540833d068a285c4fc829d060629f417882050406161c53a85af14d90c7e0dc86530c8e1a5c940831f04160be44a38bb1052e30de540834513f12ec634b8bb106760d146644bb18d2e2f2c19e8b5e928f193c31f831f04221a742c392810ca6191c10582f90d361a5c4a38bb113f22edc14c8bc70b7648b45e44bb1837209ec1528ab30649251e34b864f0c7e084434e8587128e082c3238a17196a0a6466285af0b5232f2559c35514ff49143be4947852e0c6414e8a7d14da16ec53f431fa50206e432986470d2e0bcc18f82971502251c4fc431f8ca6191c17981b90d2e0c7c5af8cc9128f0d147d3431f8ca6191c17981b90d2e3e9c19e833b179506e634b828d14150366999831f037247fc31f86530c9e1a7434b80d91e123c1c1088eff0b0e30f40e38ab3243a0bf45f186ef86822d1a06cd1ff0ca6191c34b928101b20bcc5a382911e7a2f8a06cd28104f647fc31f86530c9e191c34e86970416084417c8587168e30f406c8be306320a7462785bb18990366940834106aa3bb47ad878f05aa493c06c431f837247fc31f86530c9e191c34e869726660c7c940927f0dde3e3c4a38be306822d1c17c82fd040e2acc7a08587038e30f24a3c23715363dd49408ee71f1e49fc34f869b0d2e0c0c1bb8b4723de0b5c1038f548ddf49fc11b8a9b0d2e1a7c34d86ef17c60c0c18c830d062e0ddc5a38c4f1566251c150815f03421b3c61b81c123e2228692882b88ddf49fc94091ff0ca6191c34b86ef06822d1c44fc1ff05f11bbe13e823715364a0434b88a1113e3bb47bc8bb1047208ec7ad8f451d3606b410a8163045a39b4763874f266e045c40c86ef00bd49fe94091ff0d3e194c323869b0d2e0dcc1798be3168e3cf61a08fa6863f3c1c7828697046e0c7c77f8239047e3c0c7438235003e0212388c1a106ed0c7e0dc93331e0a1a5c11b8207042a396405189331e023c2478286971142227c8ff8f0304f206b4116874f0e9a206441587430ebe49ec7f883410b1e0a2c305860883734ccc0dc42a78cde144435a41b9863e06e4153877d10621e343888f8f1e7a08447a2835526893cf60dc8fa68e230c7c0dc8f0925023bb411b8a9b1ef20a9c3be88310ed208e411d8e9b02c63b1c05887111c470a8c15c431f83720a9c3be88310ed208dc152831f26662a6c7bc80d91eb63e9c5d8c20704163d1411c8f8e81b34ccc11b8a9b1ef201d47d380d9047208f47c78e9b042e39b49408eed0d321a5c0ad815f004a3c940bd927f083609ac564cfc708723f4254dc697159103667d382370d2e3d1415c82150422) (ReplayFast.packedGroup 6 0x1c0c41587b10e521c0441487b703061a6434b9343082e0f44217841100e64dcc9b893070b3a10347b68f1b0bde4a5a9a1c4410d36153c20886991ffa3cd49c2853b26854dce2088073002e054a998c3b9077e0df41c1939f260e3fba7b5c2651ef1301e2458f6a88234dcc60384110142028c052936f04d24e5a208d387266210446038fc4a56f025c95b80f8a70f301c20882771f8910469b986990a5a1214603807300aa10449c382751fa209cc21e8fcb26de0f540bc8127012e1c04382882910321bac3d38061000e0ee29c3c411270e301c9b9807300aa4e447e8843d1e721e9c40c8705012e05e41b0936f8d324dba9c8d391086a1a64603869704ee4d929c8cc0727220f5413b8fcaa72310449b986990a5a121403980552732025c38087051052206437587a727220ee29cccc0726e61a640bc827726df3f248fa8f2488234e1c34c93730a5214bc2968485180e01cc02a842f07a2104413a8fd104e63e3c308844b0f761efc40c878b0f4e1c2c1df8097029e4dea208c3d1085e4e1c34c93730a5214bc2968485180e01cc02a93a11fa24e640a7809726de10429ccc6470c9e16b49cc939ca7430f44217805504ee09c47bc8f5b035a4e6c1dc837d07064e7c7e3539b8d2e1e8c3d588290fc61edc3a3844b03ee182c2c78608a70f099c9c344a58b1e12929c3cc0726e601cc02a826b1fa210f49c38f390f4e2064382809702f24e6c1348f24a7371a648fa82691f913ce621e86990a5a121402a939b06fa0e0c9cf93071e720efa9cfc6990d2e106a9cdc43d0d3214b4242805507720f041ea859d1ed54e1e603826b1fa24e1c2ce82691eb54e1e02a93730d3214b424285290a5e301c1358fd107a24e6c208843d0c8e193c2d68073270e4e7621e92ab094b0efc252844a882310f434c86970e0a20643d383b9077e0df42089306a7370f44603826b1fa210f4323864f0b5a1a649b985290a5e14b4242807300aa0e0c1dc87a30f4e20a440c87b70e0a112c223840118a24e1e0a7809698a3182c34b8c510bea4dda9b7c70510321e9c38088290f6e0f4402a869907064dbc1dc859d090a3d542938611270d4e662ce937b1ea94dde9558c46980f4dcc34c8c07014202949bb8fdd23ea3caa9bbd373180e028405280a3272e4e3419086990d2e099c20b86990c9e191c34b826b0b5a4ddc8fa8f2d1e6a3c6c2e48c44a6ef3fa47fa85c926ed4e5e34c8f1f23ea3e629c6c699271a47d41328f1ca71b09947bf53778c9e191c34b93771ecd301e34c8697082e301a9bcc43304ea3f9a603d373271a4e547ec9379271a0c841fec69707fa101460353958d3214a4297818300aa10d421786dd1e723fa48fa8f2d1fd609ac0938f9706a6019c988819aa71b4e549c6536380aa4d8a9bfc18300e64dfa9cad37900e6060c02a80970e0a20643d3870310560c849b9869909ce14b42428f3907721ca4039801702a14e4e02a9391800e018a9c3c52f08954d1e9839346a703165c7f853798d321a5c20b937327021b740c1937300e6015404b870510321e9c9bc826d1efa3dec136838300aa1a64296848525d60ee29bcd38726e64de49c6c4e71fb14de6039818300aa025c38288190e861e9c38088290dd64e347b1930703ee07e400c800505a60b5c1e0805f1de212149bc538d80e6015404b870510321e9c34c8383271a14b424283b907aa3daa9c6c38300aa025c38288190f4e1a649c6538f834e4a129c6c59d25be0f029c3d37327023fbc36e818300e6015404b870510321e9c9c38fe6a717121452c538787064e1c9c4c3d51ff54e1e02a869925be0ee29c2c2651f114e069c09383a7064d8621a9360a703060c0398055012e1c1440c87a727024e0e1388f7aa7031a64296848500aa4d841c183b907aa09c47c1537f816e4df616b8a58a6f71a6c34e8697088218443158c550bf231329bcc113021d4dde2d68c458b3a31127e8c0931fa14dd6242810ea6e71a6434b841709c2139c7f6536f885a01541c1936ea6e301549b7c3d107754db605180991d2d4dae051843b0b2e33229b4cea104c208ec9a65367890a044c0855365882e3f1a9b1c58f25094d861388f7ca6bf3ff42498efa9b9f194432384a70d323de47728f851f12124c3578dcea6173e14275930aa6bb3bec7e880b70642055a9adc70b012d47fe77c84eb1de120e6956869923fe30c40ab80b7107147fe8ff83211dca3e1435784930a414d6604b870110521bac0315357822e03e29aac055023603e2995c0d926563c5a9a9c5c908194d4698787baa5db0c8400b801902ae101c1164cc987ae015497645f38d2e17cc2fb8cc88dbb1b747f384351fdd4d3e3808096a69b0d4c1908a00a697025c939870110521d749628f7904723d129a4d2ad1e064d1e0d69284a68b10ec7865271812e0d4c938828aa6870c8461353418b3a3fc2942d28503ed4cfe32786470d2e16b4622533d887a3caa409c82d102618ea458c07b11621d1a5d5c69917560cec1a08c3096af1a645ab8ca9068a2f6a1a5c32106954cee050933980aa019a99ac07500ee4c2e96b8f7ca4f3015493c52f9805600b474781631d754b3e02a803107c60182962c35305154a5e29d844aa3d7015494b87e30e8e07d400a800523d54a5e02a86f30e3e4b12406c43f1019282650481f897571a645d5833d167d49e693c8700a51b)))) (q (q (ReplayFast.packedGroup 6 0x12949b1807300aa4bac04b870510321d0c381882b0e52301c79c83211eb64d047e84f39882201cc0aa4c078c8e4bac32785ad094a4d8c61b841100e6015434c8697180e3d6c7bc8fd10b3a37fc9428e03034e17c411a823724e5301e20884a525d64d8c0398055012e1c1c40287df0e0a20643d3929f1ee23ce46038f6ca53f104425292eb0c8e193c2d6936300e6015404b870510321d0c38088290eba30dc34b92f5253e182c939828b046e2eac11a82d3034e07d294fc6470c9e16b420886990d2e4cc42ce929f1c094cc60398055012e1c1440c87a7186e4cc49b58ffca5eb1a647c492f50b3a30ac1a28e02a5d712949b192eb26ce3f149c0c07300aa025c381882b0e52104494b5367894a4d8c61b827127720fac7c15363830605e49b79342a5d74bac208807300aa025c381882b0e524d8c94b8f5aa6c71c1440c874300aa4e02975cc3704e23de40c192eb277130de1da8c3706c209dc61bc3b5186e3e52992c5a51c0530de1da8f8f030601cc02a8c37012e1c1440c87a708224d8c1369324a6c73e8c79c93a0986f0ed47c78183082201cc02a80970e0620ac3948271186e0552992cf7526ce0f547ce44a5a64a1292776c32105ae2cfa252c3b51dda0d842524c2f867a0a2a252d363094a4e447e2826d08820ed434d869d1dda18ac25284110d323f9c7bd8611064230ba9c8d36308820ed434d869d1dda18ac252841127214e4e34c86110d5e382a9c8c64f0c8e3f9c2d693baa6c70ed42528f949ddb09dc13a84a5273e1294776807300aa1a5c9c88f5b04e23de40d693630c12182c9398237047608e474d92a91e894e4622083b50d361a74317807300aa129404b870310561ca420886970c124e441908157002a4d8c7b05391894a3bb413883e927713bb61da8f94894b11041da84110d32193c323869b0d3a1a5c776862b094a09cc04985ad277638147aa859d253f4a7c6ff44a588820ed434d869d1dda18ac1e8841100aa1a649c8826d27664e4c0c193431fa214b429486112776121429784a4a7273bb49c8826d082201cc02a86990d2e025c381882b0f624e4c7e88f79276f4d4c9b253939dda4e44136807300aa025c381882b0e521c0441487b70dd610441da84410d361a7431593b307a24edc1909392a76f1a647c486111c16112c357852f0a523e129c8c441076a1a6c34e8eed0c56104403980550c9e191c2d69391012e060c7e893bb1f1d4e46323864f0b5a110434d869d0c560f4434c87010e0a20a440c86eb0f4e1d0c9c884850a5a4e849db93bb8c2238129dbc48500aa3dc49af806300ce001408981f505a6043a9d0c6470c9e16b434c8f8f1eaa3e8c7cf86af0b3a380a776c27704ea1a647768183268614b429484850a5e4e82776c3d100e601549db80970e021c0c38288291056206437587290f4e1d0c9c983211eb649ec031806705a6001c08983b9090a03cc0878eeca6cf01cc02a83b5012e1c1440c87a70e0620ac394870110521bac1128411186e055c0578017000602dc1dc806126ce3b9a9dbd3b707a209c49dcc07300aa025c38288190e861c0c41587290e0220a43ae86eb08221a5c7a98f7926e2018c2c78003000a18240ab81f50c160cec14553b7876a4ed61388f74a7271044039805527254ece34c8697186e3e8c6168c310be230ba9d8cf9f09263b9a702c6990d2e382c70285f91c014ebe7c793ab1f450ed613383b4a75b4b5c7f45325885e10b499253ab8d320c843578c30a753025c9cc8702a74f154429453a5894614b29d1c41100e63ff47c292d71fda4d4e1c19352a73f060c7e2539382ae000c0315343830606147e643b584d20ed2504ca09012d0ed61da841104d63f147e88f5b0d32193c32386970b3a16b46ff8c2b1c0617c41328e011ef20a3c1138a62876b0ed41358fe18d321a5c20b86dc876b4d0c1da818300e6015413580970e0a20643d393311e721c0441487310d3214a42978fdd23ea3cac7f09389824e065a998c6990a5a121402a8fe727124cc29a1c4110d3209ac9a18f6d1ee21abc618832123dd4d0e0c1807300aa09ac04b84110d32193c32385ad270e4d0c2ce8c2b1c060c849b9c6af04ca3e12603cc070a410ed69c993731eb60ed420886990a5a14a413584850a5e3f447e286990c9e191c34b83d1272216742d687a31c0637fc41485f10f6e112a9cec7a5273320ac3d85373a6e64e4e217843304d63f9a9b9c3b50d3214b4242826b00e6060c02a80970e0a20643d393910e0620ac3d8870110521bac34b8fe71fc20f9c9b984171fb14dce208807327264d4c9b9539180aa0f4499843b5876a3f141da841104d64e1e34c8fe31fce1abc618832126e709947bd537180aa025c38088290dd6018c0029284a6871c0c4158729030610440399385252f0c840aa45218d5e14821dac41100e6015434c864f0c8e1a5c21783d104d616b41da8fcd1eb63f440c2859d012e380c6ff87010e0a17c441488190f6e1e9c225851126610ed613583d1085e1044039814d00aa1a6432986470d2e060c04b87030e0a1c1c4158819100a1ca43d387df2662121494b83b50836009413288390222042c09b82f0876b1c1440c87a70e0620ac3d886470c9e16b4217841100e60ed49b89343260e16749a991eea6873ff42458ffa876b1a641c183b51fda3fbc3578e02a52f09ac38288190f4e) (q (ReplayFast.packedGroup 6 0x1a7c34c869b085a10143bd8b5723ea0dda779c0fb00ce3e7494087a30d32056c05f827100aa3b347a992f91dc63aec7b68075022e4c8c9374ecd81f6019c7ce92810f461a640ad80bf1dde3bcc766406784ea019c9408ed101f61e8c34c815b017e09c412491eb9ec63bc47678ef385ae045c8f54ed182aa1a643238651274a0ed23d1c0a101464b2c9b64249870610d403b869902b602fc057928100aa025c38087030e0a20a441588190dd61b3438d874304921e8c36bcee31d761b5c9ab47a38d32056c05f80af250201540d6801b005a3abc16b927a84931a640ad80bf25023af477282491ea5019e0aa8f0f04ea0e0c21a80fb02aa3c140518f0104e23c0c0d68ed11e261a64294852f0a5a12140aa805507aa0ee43d1939b10523c4437591f500ce049c77e4ed182aa3c0403b83b526d63c523bdc77b1ece3bcc7688249822e1b2a07dc15501b21a6434b826b01f63c247e8815b004a09242e48f6b88363f1a124cf6b01f7099c0aa86990d2e092407d841b1e1a0a3e012815a81f70924135815501b2015434c86530c8e3e74940815b05f202bc05f8265051e14b42428fe3252217247b18ef11d9e06b416b811701f61c744028745260a07ea948d2811efa3b940c38ffa9fc7015477d8f891ee2061c16b92911fc10a3e132869902b602fc057928102aa036402a83b5185e3fec7bd8fe31ec63bc476781ad0d5e0b5c08b8b4d01ee089c38e89ff100a0a3c3a28bcf0bde07ea7fdc69902b602fc057928102aa036402a8077087217247a98ebd1dca045c16b80f70e3a201438380970142026478e815f1d2530be0aa83b50d32056c05f80af250201547c48ffd1fc201d4406871d100a1c1c6178096849309ac0aa80550d321a5c7fd852d090a092420d802506fa497478b8f01260210f41e087ab0fc61d1c132815500aa3fc478142498d323fec296848504d6191c32882492502128a124c6dd02aa015478b8f011e1e4a542ce838304920f0477f87ab03521f8c3a381f69ff74b5c323826b0c9e16b40aa80d90ca6194436e929f25020be42538265128601d496885c9260e3fb477886af1ff54b4634c815b015e4a040aa83b51df64d7c7b882d714b230be0508099185d4a7e132929582aa4caa8f7c07514b13fee2498de69287191c32785ad1f0a30ac4a14fe180aa3bec76c8c311ee13e760aa8f0c9ec3061c77d8ef11df317247724c3185ae4c5a617d2951e6930ae7c4859d1ea5250e7c48f531dca1abc16b8bc48f63124c9ab477b82aa028404c80a51e5e3a8c0af8f108e2300b4252c11700bd104694d86ea876b061c0c58ef925023c520aac155076a09dc1b043b584d205561da80a5014602842088155094a1c449cb93af1f3d1c4613384a5082205543888fd125ae3f1c2e48f5b1fa21a6432786470d2e16b47e2859d1bfd1c4634c8411094a0c840aa8c310d2e30b432786470b5a30ac2fc877b1ee1129620883b5014602940aa80a10d3212949cb8f8f1f463dd47cf826d0d5e3d5438885951c051c461da80a3094a05547ba826d1ec112967b58267076a47bc05080a5271a05549c28411270e1a6432786470b3a16b49b98e0282ab0ed405184110d3e1a6434d826b276a3e3c19082751eaa05545ab8b3f06e649fc18b8943021202f47ce81251d81055613583b501464ed47c78321082209d47aa808b02a90ed61da84a506c209dc252452186a62f6a252c5211fc209d47fd8fc51ff6129461787b1076a104434f86990d360c8438891f506ee2f6c1a98f2a8e231c4434c84110f620c8429083b50d3e1a6c7b6929f167e2d5c16b83731df20c5c4a18109017a3fdc0928ed4a53f0c84208929f1ed91c463d8832108221a6461885210a26309c99183b50d3e1a6c968871116ad4b46208929f812a0556039805505a649ec3a387e30e5e05527fdc5210d321a5c21a93650a4210ec21a8ffb25ae4e527fdd2d71fd93ce611d8a04894b12947ee8521094a10d49d64c2f876a30bc7ca4b5797562d5a617c521076a10d496b8f968f631ec46174e0b86a62d5a6e7c69f0d32194c323869b1fa23e247fe826d23ea0ddc79a8ffb06a6049c5ab8957186f0c1c1784c2f9fc21482603d2d11f451ec629082711ef64b5c9b04521876a14841b082770a431294208807300aa4d8c04b870310561ca429087b11f8a4d8c61747b18a4230dc252936300e6015404b870310561ec420886990d2e301c9db8fd0980f1484252936327011486603826d1eee14847bd48398c1e382a290cc0704da12947bf8f79186e3e249b1807300aa0ed404b8707100a1f7c381882b0f621ca4208814d0d3e1a6434d8dcf17562d5c1bb91f510724e8c09b93750a41373e13680730d320b4c1748dcf1dca14b405b938a986f09d46034c2f80e64a5a603c4a526c630dc039805525d6025c38087030e0a20a441588190dd61d743948743180e3ce47e284110d321a5c1908c2d25ae30bc9868f70985f12949b1807308220c840ab8003015e1a64618805524f63fc402f82d3185e044c084935c9e73301c79c8fc49ec3193c32385a49e73301c7b08c07094a4d8c039805525d6025c38088290eba30dc1da84110d321a6c34e8697253e3ce47f38c2f1c0e17bc3138e0a985f1a6434b85f90bea30bc616529f980e3dea79cc0970e0220a43ae869714124a1416981a7175608d411b8284980f) (ReplayFast.packedGroup 6 0x60c0398f751efe3e0c0558e749b9f1a6429684850a5214bc02c869f0d3a1a5c1308ea90642373c7cc8ea30476282c50284011405373e02c818300e610b475d8e971d4e02ac04b87051032373c74f4ebb885a0c8402c818300e6027c210809726fe280c380823b047a20a47738f410f6e04d40218447078601ba754c6990a5a12140c180731eea3a4c7bf8f83013a39d621680970e0a3dec40c8dcf87060f349094c2b80b2060c6158e750642373c7f9842d1d51373e615803f0d3e1a746e74ea980e63e7c05580970e0620ac74dc72902ce2eac76a4e75807e1a7c34e8f851b9f13ac617d2d5186130ae34f86990d3a09846158321188a30bc7cc8ff3047613ac5024c458d3e1a7413086991d2e3aa42758a050d9e0854618c69f0ca6191c34d82f106e62d5a617c6990842280c5ff823b09d63e7a615c69f0d3a098434c86530c8e3dd47498f851efe13ac2108a3717fe35643678345042a0bc45bd4c278d96255c34f86990d360ddc5e493a700b2060c0398c27064206b4615870310561d341148c2d846e4a4a615cc2b1f323cbc7f980a7251930ae2168097015602a478f4c278d36153c34c8f751e3a3e147bf835309d614ec64e4bc98d3e05ca4abc18300e6019c7308e791cc6399402c80ab085a0c840d680970e0620ac394874d045208ec728895702ce394c5d5c0b302a1255e19086990d364e9c4ab4b47837e00a2540c4212431255e34d854f00ce1a648fd8e7f1cf2397429d8c268e2f1a6434b8b470e2e2cfa365c2650d9501fe76d807e928713ac8ff82d71ed91b2e03386cb0e3b1c7473646cb8c8e09ac32785ad12864cac32986cb05f20c844ab8f631de23fbc98382d71689255e4a1826b2656194c32386cb05f20c8434c869709ce30b459f85c91ee20b5c7778efb0ef6167499f494384d64cac32986470d960be47bc8f7d1ea63b9416b86990c9e191c7bd85ad1856139c5d2471d842e3e9a38bc40116711c46329864705f2019c34c8e611cae39b48fd8eec8d971c44135932b0e3a18fc34c86530c9e191c34e86510d9604d438b9203253a127410991f5042e161c1f782f10212237601283ac8d971c7434f92030d9605ca3d1c3c325391c76033864f0c8e1a5c7308e6d1cee3a0c19085c90b5a311473a4717826a194c323810f042e0bc238ac72909d6019c94b8e6c8e23019c73182171eed1b2e146808482ab08a400a81ad02ae3d8c2758f6c81f7201438a4067a666055434c869700ce3c240ad80251ed6055403380d901f63d6c1368f790b9209d47e844a5886a3f1207dc07702aa019c3a58f090d32056c05f8ec7022e03ec3d193370d961bb441586f9094a06240bd8fcd1e4a4dbc0af8e9b084201f2252c0fb00ce05543a58f090d32056c05f8ec7022e1e8c36586eb10521c5c3808077015e015404b80f9086e12142968fcc80cf1a6434b841700cd0926308844880cf055406c8067094a09b494a92811ec2019c252826d252a1a640ad80bf01f61e8c940815501b21b5c124805500ba1a7c34d87111fce3bc47678f7d005a045c03a9279012e4de440685fb1fd23fb48fa8377267a0d4c0a189628e23019c252826d252a1a640ad80bf01f61e8c940815501b21b5c02a805d0d3e1a6c03b877b0e22025c21b8439080a10b476c8ffd1fea045c8fa83771e6a050c1a989568e23055406c826d0ef6015438088290dd61c742e487111d791c7638088290dd601543888ed8894b09247ce9281094a061c77744a581f609247ce869902b602fc3d1928123d6019c07d82491f3a4a04329864705f2055406c871d044a12946038437087210142168dcf1fe9129654d80770d32056c05f80af0f464a0402a80970e021c1441488190dd61c6c7f088dd12864be477184a51d75250e03b8055012e1c1440c87430e0220a43ae86f7046e055406c828724ea17bc5d5928503f2100400281a905ae01fc770824f1d09237602a8ee71d8230c47aa471d8d32056c05f80af25023fec7f1424980ce03ec0aa80d9049209b494a92810f463d8494a871d0d324a04323865127491ec61a981948e3b4a5434c815b017e02bc94086dd02aa036402a871d00ee025c38288190e361dec3d885c926be4d5c76c47b180aa3af43d88f848ef73be477d471d80aa3df47788ecf1fda01d408b8493256d1b5e7cb8f750b923e8a124c06701f61c749408ed101f6019c38e86990c8e4a0432893a500ce03ec38e92810f461a640ad80af017e1b7402a88dd012e1c1440c871b0dae019c07d871d2502237434c815b015e194c32382f90f461b74124877b153608dc4a148dd8ca2191c253864f0b5a01dc7f78ef11fda4c1c24988dc9287191c32785ad00aa4b4493a92730b3a4aac19d8a088ef73e5c93f8ee7276201dc52c42498e3a4a043d186dd00aa09244a18c2f00ea4d1a38ec6470c9e16b436e81550d321a6c34e8f171e0a3c3c780859d0e3a05f41da8efd23ea18ac78893770c220d1c723471d8b3a01dc0aa8f0501463322033c27500ce03ec0aa86991f3a4a040ad80bf04e21c74047818702fa0ed47738eaf1dca3b7c016815f23ea3bdc7428fdd150208ec1f38bc88e3b03ec0338f9d25021e8c34c815b017e09c405780551de614b42428ecd1ea63b8c75d8f6300ea045c07c87170e3a20a440286eb0e0e1dec04b526f889a18ba3bdc6530c8e0be407d815501b2))) (q (ReplayFast.packedGroup 6 0x19c32986471d063dc47fe8059101a13ac6188b57027e085416982f91ea206a40d281f50a5e1d1c3f1872f0fc2054c28e80af090a042a1fec1550d96193c323869b0d3a0ff47b18f971fde3fb435787518c4e169430785951c8d0ff634d86cb0d3e0dcc11481550c9e191c34e83fd0ea23db4370c6270b4a1b823a8c3fd04f2193c323869b0d3a0c0c31385a50c1e16545e593768dc31a6434b84eb0d5e381470385ef1c050ff6033863f0d32193c323869b0d3a3a0c7b88ffd027e085427583030c4e16942c385f305ae0ff477d45f3974a2ea42d78ba287fb191c32886e084f33e8c7cf84eb0d5e3e8c7aa86990c9e191c2ca932484531a6c34f86cb06ee05540c180730d3208a47b18f971fde3cb402c8353014e09e47f6852924ce1cdc40287070ec6025c2f992c484f33cb40c18073101a025c38088290e62066429c8fea84531a6c34f86cb06ee055434c822907fa09e45e487871e363cd43d18f230a5214b4242875105061a6c0338e5d007e154479a8f1b0c7e193c323869d0ca216b479584a30b3a04e403791f3042a11342c28f291e3215f471647a39e6a3c6c34c864f0c8e16b4795859d09ce32823a8c059267a060c03987508f0f060c039869906a6029c3c38f7124fa14a49338737100a1c1c96980968f0f029c1a9818300e61a6402c87870872025c38088290e6249a23c3c059014e0d4c0c180730d3214a49338737100a1c1c04b84351fcd1d4604b870510321e9c9708f2a84f31a6c34f86cb06ee055434c87510f460d4c3c38f7124fa3db427588af04f11e8e34d86990d3a3cd479984eb0d5e189c41c47878d361a7c1bb86990d2e0d4c3c384e7194632a42f892b919491e1e0538059030601cc7fe880d09d6025c6188e0b0e0a0b4c40c8743042a07d40d48f508ea3019c34c8e831cba47ec73f83530d5e32a21fec69b0d3e0ddc0338e651eaa3c7c6038fa300b209e47cf83fd0ea23e542ce92e525d21ca23a8c697034e06a411a824f1e811ca602c81f687fb01640c180730d323a5c04d80970e0a20643d392e284f3060c03986990ca6191c27586af18622d5c65482f9027226bc0c981910a3e025c40f87de84531b2c13c815584e21b2c0c1807300ce1a7c34e81551cee3d8c7be8059035a0c841fe82292526097410a8fb08e2b04fc7d8471180de1c440d24709815610c404b42299efa3e5c34f86990d3a0984750823b013a28141148a0f0e9a20ac38180970a2e3fb48fa8fe9085e3f621fecf7d06423d8c02c80671cee3e5c0c1869f0d321a6c1bb8f2d06a6029c1fe803f0e1214a429785510e222f4c037811303361cd439b8819100a1d0c3b18ff10b6e4b12388c64f0c8e1a5c2268ea68e131a645ed8be90d363fb4287854d17b90ff67be8f970d3e1a749b441558d961a7c34c869d0e1205548fa87290f462154388803f185e1e8c190869923ea060c039869f0d3a13ac7b680590e2a20ac38187410f0e0ff404b8751128609f47dd8ea924f5250e19089568ea31a648fa81830d3e191c34d865106a20dcc1a5813f05a61b844a1471580e63a6a388c69923ea1b2c0c1807300ce398438891fb1cfe01640d68c310e2a04dc41587410f0e1d449818b568ea30c840c1807306a20d2c1698109003a02bc0ab872d100a1d4496d822890ab0c84365818300e61a7c34c869d0d2e09845a38c45047602745028855141613ac2028f6d012e06b491f4b4780ce1a648fd8f391ca11e8e190869923ea019c34f869d1cca3e7c2758c31042a09747a08a05047a4a4c74b47298d3247d40c180670d3e1a747318f751ea63e1402c843709d630c4394803f25a91ca60338e6300e63a4c04e80970e021c0c414882b0dee1ca404e807302a6085400186cf00f50556365869f0d321a6c34b837702aa3d4c7aa8f1b0ea70c843a941558d361a7c36583770e1201cc34c869d00b205542968485179230ac19081ad1b9e39d45a38c271d3e1e8c4ab827d1e4608a43a788190e8607d4754c341141e085412e4e9f886a3caa3d1c059030601cc04b937f0e061c1476f882b10321ca43a687a70f463caa73ac0670d321a5c72e875386a62f8c3a98bda9b9f1b2c34f8bc900ce1a74732803f25aa3e324abc69712ad1e8e97687a3077130ae34c85290a5e3dd478e8353014e30aa5a3c03f0ca6193c323865118622d5c17c8107020a47cc1c88215168d30ae0c1807303321cdc40287072706025a613c69706a6255e5f1875388022f52290c707012d055602c869b0d3e1b2c1bb818300e61a5c2908bc90ea60c84613895709d63ccc1a980a717c6101404b870310561ca43a6815504723d3410a8fba92af00fc34d869f06ee18fc34c86530c9e191c34e8c3116ae2f6c17c8353027247cc10a858b1e52255c78c4c27807e18fc34c86530c9e191c34e8f9f09d630c45ab82f9027247cc10a8f930b163d044abc57d18511d4e34d869f06ee060c0398f751e3a3e1498580a71c1610dc04b82d30e0a20643a193288a43019c34c8e631cca39748fd83210a411c26365869f0d3a255c3848f5306421d4c949825d042a3d623a9cf551ea63d9c34f869d04c23a3c210823b14051c263658957030601cc34f869d00b2309c6158dcf1cea0c840d69293046e097474f8229042a1d4c3f187091f6a1b6e21686da9d4f16a43044e9f8d3e1a7412e82151f1939d634c852d090a) (q (ReplayFast.packedGroup 6 0x395c98a8e511ca6015c0c38033050201ec37c882b0e061b6c04b8e79086e47d473f428180ce08dc11d8a9b1cc5098694080671cca2cac72b8e5d030e0d4c9908e530162045403392811cae015c03b8699032a1cd439b8819100a1c6c38380f9012e121421b852d1cfd03de058811501ed05560338155041608347344155829e4a0403386530c8e0be40aa871d04ca053406c928105020a44135826085030db410b8280868f019c734428196ae019c7308e771cae0b5c140415580ce055438e427984f22d5a130cfb116ae1dec200826105ae3d4c2e48f7082ab053c0aa82170d3e1a6c1ba814f2502194c32382f91f622d5c940814d01b209e62008eeb04f20982140c40104c109e616b8f5884c31c5c5a8422980ae01647714155829a03640338e7704d63a0c2e482651cc5053e033814f02aa39641078f0682ab053c0338261045206340a7826d0d3e1a6434d869d02aa09e41908281041e082412e8fb1068e47d43178275076a1a6c34e869923ea18bc323864f0b463efc7da937b26ed0ed634b86d71f464e5c3068c4c868f0c8434c8f8d1f7613ac50282391e850a060aa8229029e09b413a80671cca39dc34c869b0d3a3a0c3d191f50c561b8213cc14f04da019c731820f1eed08a6114814f00ce0986736820f1f4d08a634d869f02aa0ddc0a7826d0d3a1a5c1148f971e5a3df41a9832117d22f8c13a8fef0be2189c5f24229829e055434d869f06ee08a41a383b5240609b434e86dd04c2082496442618642060c13692ad0c9e191c10782090b460a0413c869f0d3a09847d18f350d9e4d321dac1830d361a7c1bb826d255a1a747ba8f891e3a10e405383530412189c30788b3269509e613c85c918a10d1e13a814e84f309e41a38f1f013a3a221a3c0a701363a5a140c05b1f5909e604b870110521bdc13c8f411d2e00d411e807a84f31b3c939422984da019c34c86971cc639943a98e5c82ab099c0a7c6990d361a74365814f1e123c3c7828077045205548fa8f11085a02ac13c8f170c5618447838f171e0201640338e590c9e191c10a8eff0b4a06a42ca8e47250a0d1c9bb42799e0a1a648fa8f11015610b478080590a5214b429784851e263c341c183cd077209c49cd81ad1e050556114814f1e1e01dc3658f091e2a055478b86af04f23c1c78b8f0500ce396431f864f0d361a7409f8215094a3bfc31385871e16183c2be8e3a84f33c5c3578f0f1e0a036434d869d0c563c449c98611080235fa0aacf0904f2139c7838f011e0a3c549a283b500ce396431f864f0d3a04fc10a84a51dfe161c785857d02aa0a0404e8e87007e1c42140c05924e608e41fe41559e0a1a7c34e860b02aa0a0c140827104ba2852273cf011e2a019c72c869f0c7e193c323869b0d3a19441b9813f042a129477f8f0b0b163c4c2be8f0d093a16a42cb848b1bad09e678a93451e120ed478080591e0a019c72c8f1101561c2438088290f6e09e44068f0687fb09c478142799e120ed478280591e2a1c2438088290eba02ac1a88613051508a60a78f0100b23c3c03b86cb1e123c1406c86971dfa05f41a980a704524cac78b8439012e1c04414875d24ea4b1411b85ef271e08d2114cf091e0208a421a8f0c8453029c0be80770452182c0aa4229814e05f402c927082ab016434b860904e2163c9a4414f8d961a6434d869d00e605547e38f5b1f1e08a40c682791fa22b241fe91f526de18ac055814f09ce3e9a0a7cfd11eb6193c32385ad1f8a4eec2ce814f26ed139e0338e6d042a3d140d480590b2a4a121fec3fd04f306347ad8f8f00ce39b413c936f1f96139c7a282151f4d139e34c852d090a14a429780ab085a01640d48fc507060f349cd83b884f33d6c03993431f9a10dc2758fa700ce39b431f864f0d3a04fc10a8279094a3f0c2c582711e8a3e3c34f86990d3a3de412e82390afa2982252c04523e509e60338e6d042a01647e482711f1e02ac7a28f790472184c939422982aa1b2c7e3822909ce09e21fecfcd09d609e67e88f8f0c9e191c34d869d0c4e16943078e0484533e9c7c78f251eb612941388f79014e05e402c8073012e08a4053805900ce09e473642298e0a20643a1822884f308549a5422980b21a5c30586090b1e3fc20aac0730d96019c34c818302aa08a413c91f507fa39dc7b18f971fde3fa402c84330156184404b870110521d743db870b0e2a0694901852f0fc11c2e98d8f9687fb1b2c1fe84e718610ff63658155045209e434c91f507fa207c3a884390d361a74315818300e6019c41c87a71cc24bfc7b3813f0c220694901852f00de0f0c22587bf0f161c2c36d88a3067a23f23d3c6cb02aa08a434c827923ea1a6c34e862b07fa207c3a888390c9e191c2d2860f0b2a1e9a41cc64f0c8e169430792ba8e2f1c5c19e8b88903f060c0398fa31ee23fd402c842d0156025c38088290f6e3efc05580671d06203609f81a5240614bc30987e180de1e1e1e1844a8ea31a6c34e869923ea18ac0c6864f0c8e4e5c2d2860d09ce3812370c0670d2e398c73c83210b9229f21fec69925b109e60aa86cb04f23fbc7f686af1fde3e5c7b1864f0c8e1a6c34e875084f30ff411481550d961e1c13c86e11eda193c323869b0d3a189c2d2860f0b2a4aec3d3d377067a391a370c64f0c8e1a6c34e86e08f47019c73191fb275639fa3c3c18300e6) (ReplayFast.packedGroup 6 0x18441ccbb100f920c631d86e705bd20b691d83549057159c2c248298c46188435648218aaa15fa0a8c321012e4c4c0a880150459207e024881984a602120a8c321030605423d3c1ab04561e9c0e7481786fe0ee240ac7090e91204605e8110901f4c24399480d8e5200641dd42ed85da0bac32d48098b2a183c2ff4807a5d20efa402c09702a5200615183228fff388c91b83228ff3109c03e47f78b2e42c23fac2b9249e1e3c1aa47ef81f21fa6906801a84af096412b86ac86c70d8c35647e78a7212340cb89f901f11f9690a87288fc7124c07f47e18a7e1f7e39b92888faf03840eb80288fab11fc06d47d381f249440a940fb81b603ec00d4797814608ec3cb47d18cc2197418e47cb8daa1da23e2c57d039d1e262f1825c84bf00cc03d425b84be1aac12d476b8ed608aa011c023018a0b2c0f7442d847601d43c4800508591f0638e83568f7f0e2c1c4865a8f6b0b743d9c7750ed11ebe35d92008f4f1cec3a74035813a00d411f87888f470bdc08547a1809a03aa17bc68305e10bbe177864d05ed1e760fc8799a5d20eea3cbc02b00f51e2e0c28eaa8f1301c496140d980e203623c2c05925091dee02c8a088ef3026c97d4773808203aa3adc18114d91d5e02d92b08ea701dc9a9475182f64d52031c05500c5017e02a805e80cb0154032406180aa01820a8c07302a107d602c81f4810301c4040422b80ea08aa0a9c07302a5055e0398156877b016c1de43bb80b60eea03dc07100f5102e03b840a8773016c1dc43c180b60f021dfc05b077d07ee02c81fa83f301640fc40ff80ae03fa07cc05701f103f602b80fc881301dc204407d80e201f2116c0750459103603b840c869719741a5474d904220523a5c8210f951d1e41087788e8720b43da473f905a1d5a233c81908cd1b4640c86d08e7b20643e8473b90321cf2389c8190e251cde414934e8d9320a4364472d90522002393c8290f5d1c763cc87968e371e643c247178f321dca056c7e701591c563f387c48e23203c3ff470d901e1fba36ac8310da91c2e41887f88ac71e2c2b147098f162022383c78b0fed1c163c587e48e071e2c3ea47018f161efa37ec78b0f411be63f188068ddf1f8c3fa46e1900a1f7a36ec8050fa51b6e40287368d9b20ac36646d990561e7236bc82b0e7518ee40b863a8dab204431d45638fd2158a284c7d70a11119e3e08466815b1c34056401b8daa006a368c6d100351b36366801a8d931b2400d46cf80b249ea202c17908091a5632e86948d97197490246af8cba481a2c3c65f0b0d0b3633082cc859f198416745d78d2e175a27bc69909ed176e34b85da89f31a6427c44fb8d3213ea27ac69909e9161632f85848b1b197c2c645898cbe16222c5c65f0b15176634b85d88bbb1a5c2ee45d58d2e1752165c66105950b4633082d08593198416446938cba1a4a348c65d0d211a360998f3c8c7f19e4924406780ce39f2315c0671ce114960338e6489cf019c736442d911608aa203c12f24c110160398baa880715cc01443fd848a1dbc1dac80f0eb50de6197825c86e304d4084434b8cf61a32140c0a706a60a1213cd2bf0e9909862a185248453273c39641f780b2060c1a5927b0e8620643c4415586f21a941b8414f8f161eca04bc8290e4d01fe04b8fb100fe025c7d340d9813a49ec11d88b080ff08a40a7815d02be01dc0a686530c8e4a0404b82f301b21a6c0aa869f06e60a045ab8405080207dc1368eeb00ae061c13082090d9e3d0c7628e990072027403f426182aa025c7c64229812e3e9c0a78155012e0d1c03b814d0ca6191c94082f301b21a6c34f837316ae10140fb826d041208a47c68f23030e015c0538353254e49d2114c07725024abc1da41f7829e053432986472502025c17980d90d36055434f837304f1025e0aa814f2502019c04b8e771f8e3e5c778820f042a015c7b18f4905ae06a40fa87470fc61bf40fb815f1d4201c404e823f006a01ea0fbc14f02aa025c0338e77041e3d8c10a8f4903523f1c9408ef100ae0b5c0fa873f10521d74329864705f23e5c0a680d90d3e1a6c1bb8f2d014e0d4c59a8285044e08dc54d8f7c812f053406c92810d3e18fc32986470d3a01dc130820f042a0be4114809702be04fc131815d15360b3c0fb83fd0d9e100c1a881a10dde01dc34c8187080e49d421b84050a523db416b89f4880f193c31f869d0b0e02ac04e8e8f1d463a3416b84a513ee15f474e44038c7e191c34d868d06390ff634e869f04c608a4329864705f201dc34c8f551d823a5c7a08f7524fe00e411e81a903ea27d43a384010fc61bf404041f784523b8c7738ee11d0a3abc36781a9013a00cc03d86fb0df22064415873d0e861d7c0e781f701ef16bc1434097a50208a40a680970e963d6c7928f8f1e8a05ec053925d035201dc0a680d9015e02fc763803907fa4a140fb840301ed0ff62cb8fc4812f1a6c34f83772502194c32382f900ee053406c8b57080a101c9408229076a1a640ad80af017e025c78d8f191d6a0b5c0d4803903ea03de00d86d90e8d025e34c815b017e061c940822901ee029c1a9809724ea1c0411b882915361cc40ca81151d7208e475e40f784523d547608f4124fe06a493580f6876b4a0476f8ee71dc205f4053835324ea08dc11c8a9b1dc909860338e6d04c20a0603b815d02be4a0403386991cca))))) (q (q (q (ReplayFast.packedGroup 6 0x2272928c2170c5148fe2ce8756a47b01cc03a8baaa453071c122521586364802909c50710dd484627885dca40f3ccc203520590de141c43852038cae16a28ffc5670bc2161a8fdc37f077920460878811029529f611c82808eaf29f43ab51f5835a07ea8f9c5bb0b6a30ea8f5c39b1d5519ce33986690cde39228efc5bd0b6e1704717503d92ea16d44b74fc79f8e40f2690cdb9073635d2689c5af0b7a16ec69044ef9a323ae468940c9819213ba07ed26301f945c632d87bf224f15c401443a1807a0f6c2be83a0a22313c429450fd81864c727e5c3370d823f2a873c0211eda0aa407550e5895e12d425d8da6a197167439446e98dd21ac2850c7410e51422e0bd80a71d3d065604d8194a0eb062424980f8a0e313840a9506f8422161a81cc16b0d5940be03a81ad0d99404634182f89ffb00cc06d4ffb8b2e029c7facb3507823fce00980190f093fc633f85a89fdf1bac02f4fed8a3a1c143904feb863e120a7f4c1a903e93f9e11391dc9fc717d41a08ec69fc319a43454fdd87a60f7c81c43698d8a1ab41b4854c9fb30f8c1f591c89f8f0f5c7e34fcd835a1e127e5c5e70d593f2640e924f24693f1e1f483eb23a106be0d881af0da93f163d492ef241a4bcc00780f89f871b0c8f64fbf8aca161a7ddc6550c92128a3bcc0730ef1186e30d86ac8b57493c15f45a78b5619242d34fb58236432a7d8c6650d613eb60d48784881301dc1c193a908113e8e19e92569f3f0e0c2044a7d8032001453e4f9d8bca1612564cac900f93e662f486ac8feb0a843fa4f97a05e04748084f9583f6498c07f4f93866206927c7c34124863e361aa8f898e3a20ea7c2d24f05753e0e2b285a88eaf1d5c3944f7f8302060c91e4f7d86fe0f1c1dc4f7b83521ca27bcc03f00dd13be277815a9eef13ac0ab4f75830202dc07f4f7180ae06243e14f6d88d618b61c7865a825f04bc08546298c521a8c3164f6b830e03fa7b3c181016e04543e94f6398323d862838c088ba7174c7adc38f08293d567a9850109fe34f27a9cd990a0e35527a8c5071a8d3d360a683fb09f13d260a683249e8b1a0c32d4f438d8a48427a0c67d06121a4279ec2ff1d19024e13b8092915f1aac0b988af02e13ce62b285849cc7161c2c280511cc53cd62b382310bad3cce341849c9e5f17bc2ac85ca9e5b0e941d380289e570c4c03681469e53007446e4f2586820d5a791d14322a217248ac4e5d8cf23b6a3f9ce5d0fe53c7e0ee825a9e3b07741684f1ba1fa451416b917c9e330cb41644f179e2e41d420e906e9e2f108421191109e2b068c1bd4f1380da0522788c3451d0d3c3e2f286ac9e1b17b43594f0b8c02189a784d24f03713c1e2638f0581aa494a781c70d0edd3c0633f84a29dff08f411c90a09dfb20749278e229df7422c11d91389df319dc91845d18aae089c20085d09def1c443c14a9b886a2a6a777c66b1ddd3bce3bf87769de348a441a4eed9dda0b7a777c2df0d163bb63738826994719846514eeb88d213ea773c66b054a0aec3d982de9dcb19ac152833b24793b8e33d86909dc31d3441a4e7f865e39fa76fc67b1db71afc34841bb837606f432d4ed9866e021276ac43507060f049ce840c887310e41c1859d07813b462ce83be9d9f062c9794ecd84960212763c66d0d653b061ab878f0f22493c3e691de9d7b010c0374ebb8b7e16ec68f4eb98b6a16e42d88d169d6b20bc40d4eaf8a0e3602755c5570afd355e2838d5691a323448f04a6da0c2047c82342e3885e0f4453683be85b70b6c31a82e29d5313ac2044ea78b3a41c23aac7090ea91f5601d87d49d471c4c06d4ea187c211fc030932d01b53a7e02b92b69d3b01440144e9b8cf63a6635e922c974f15bc340865a84f30a1413c8ba69d2f10f42c983ba9d274b041434e8f81860442746c2a9066a0b2a744d2270f213a1e11385f122e13a161a2925a9d0709a41bd4e7f852e0dea73ec3190d5d39e607282ca9cef07741644e758d7e1ab2738c46909ed39b62f886b29cd3177c3564e658d761ab21d7c5e50c5d0ea61d48021075d398e1c383aa9cc348b432485869cbb1c5c15c4e59831a153272bc33d064d394e0f482ce9ca313243454e0b8d860a743134e07865a07941684e05898e1a2a701c6c10d59373e036814a997b1b04226855099530a841a082de994b19542c3858500a20e241d54ca3865a1ab2628c2a90599313619682ca988b142c92b454b833e152a618c781244e06e2617c5f10b9d30ae2b385d4984f06841ba4c0780da0fe25f1c6c3053a0dea5e5c81d0d152f262b585690051234644f8356848709fc12148c19182141c4684bb183ca0b225d5c2a306512e9614b837296af1f343454b478aae1742195c2a5068a0caa59ac0590f564bbc94792f300221ca2407c07708721cda0cac195101e01ea595cb3503022caa59acb3521ca06248934b35830e060c0c590e6965706140c1910a95934c243d24a9b87060f5c53ec3bb14db10440314a0b8062028c1f18062941342f42ce90b0940b183495949f980f6203c0cb41b78cb606dc014856903dd273e234852309e926be0a581088ed708e40d5876a880715d4201495780ea32f24a1c335059123f6025836f8f7e0eaa1b5c36f06d61ab212ac255010922ce3248690900f201c0fd48b185520b22457c0470109228e2a181a4911700ac1ee842710ab) (ReplayFast.packedGroup 6 0xaeaa18c14d02e150be18c8e5ca85b0c54349542b83262702a14d26724724cfaa13c66f0ce22a4a649c50f19254a7e94f94258aae1732185c30b0d21490692094239d120aea099c133026e05c2a10c5051a6d507e5c8899101e6361aa0ec5eb0d5950460b88173096b011c07544b18962339425a896699f3504467c84af12d547a68f4868a8997132c679541b862639e2a0cc30f1cf12ec618a8bb0a82f07942c4541588d6196aa09c2e50f49504625584c5133d12c625884cb131507b607481ed059d503e9f6940d809605d2a05cf2d0b0950262f892daa80f0c243494da9874e16226b2cd651b51501613e85209ac3141c6b04af98a0614145704ae795f2141c57354039ac6140c2828d3e9ac7369c2838d62a80314146984d3b8a0a34ea9ffc1fd0b514ff62d493fb84120fd29fcc6a30b194fde2b28588a7eb0a8416f53f38bca3efa9f8c5e50b194fbe18b814aa7db02140ba5011820a40426a6ca310b7229ea00fc01f004e0eaa699cd4d1a654fae668850519d14fa6285937aa7cf079c2c653e1a7c24ac29f2c4bf0986131c4b553e38ce21aca9f0c4c1098a343a9efcda9099233d29eecbb3097a2dca9edc1f127b30a8433582dc9dff4f646424b1b9dfe2b7458d84bd16053bfe9ed8eff09922b429edcad509862be29ecc4c918b54f5e5c784c316d54ac64db8975097a2662940d3d925024ac49eb53d9a7ba4f6c9ec53dd9b0a369c25b8ce8a7b712b42618cf8a7b3343c2558dd2a7af363c2588cf2a7ab1994335866717894f4e2b581d90b154f462ac85ef0b994f3e10085a8a79b141457753cb8b822b629e4c1a502e14f1e13f8354a78b079c2c4485f81b6217c0cb53c3870e10529e0c66524a54efe2f88fb0a72f4e5c20a4c938a22324a9dec5e51cc94eee7c686b2a7734b6c1a08f8ca76f0e3c2c253b5a49e1f2268ad3b50b76170468a53b59c6616fc69253b384fe071c3fa44a78212129a6a7c50519b913f628284fd1a9d4ec61a082a6a75f08342d353ad8a2a143c6e953ab8542494a8e3c3e507be0f4c8e353a98ad607642c353a78cfe196a9d2cf031d554e8e0fe8571037d4e860538fac8a630d049cf853d0a620d5c7c49242a73f0d048f092f5103614d49cdd1e524854e5e2f292caa72b17e499892871d8d4e4e5bb850117194e462808c6ca71f365c2808d389b3b36742808d40a71b36542808d36a7170d043fa4d358a0234fa699cd330a0213f469a4d939a7214146d04d339a6614146c94af795ee4e262808ae0a70f4cc4943937a994f13fc653538589fe141c6a753838df21eaa6a9c4ff0a0e354a9c0c4ff146d2b9627f8ae4a6ff13fc2838d589d830634760537b8bf219b43584bcb8542204c5e54ae58a0e2b926a6c4ff0a0e140c6a64d658a0e35929bcc9ff14be03cc48953778c7a19042d15375889a18a29b9c50714811bbe37787aaa6df141c547536d8a0e2ba29b4c50715d54d9e2838af2a6cb0a8433a86d4a6c712fc58b5361853a0dca781cf03057d4d7e7c692daa6bb19ec924535788d23cca9aac565264b1a0499253538aae0a84338933f0ede1da438686d508ee3aaa9a7c1c7260f4c1c8f048a185422284345534d8a0632aa240c68b103a1fb49278eab09020afa9a5c6bb1e814d2626191e0a68f0e6c0e3855505421fcc2bf5345853a49aa9a1c27b0c514d060e3933f85420ae2316c38d0c594cf62d382050c514cde0e382bea66315642fc85ca8c4b1134312532d88fa0afa98ec2a126394cae14c825ca65309ec12e532185424c82992c2030b514c8e14c930c8aef0e3c2bb53218b2a0b7298ec1c105714c6e0a68e70a62f113497153158cfe168a3e0c7c110754c360f0825ca61719943368e2ea60f0a844505207a40e127a982c6790b594c0e0dc82bb05422d0a980c67f0b5916ae2d5868aa5ff16ec2df8ada9a4f16ec2de8d2696af19945ab52fb82ba153297cc33b11a14bd61a088d0a5db130c56f52eb804a008407542bd85420af2974c65d0d7a1ab2972c46b00514b8e3608548a5c30a6413152db8ce20d0435952d98406169a96ac67f09394b4e91b8800a5a31c543f852cb871e0e1c2c241bd837a06cc2c352c9897e130c68552c5897e130c68652c3a4721aca95dd2bb1b794b0633d849ca57f19e42d152bb8bea36d295cc5f10bf2347a95bc5f10bf236da93fc4c124fd4ace2f885f916494ac625984c919c916ae2d5881ca55f11b432d4e658cba3992956c63d0d59204640881489ceb197473a4bab975648dc71152ab8bde36ea75aceb50d154a9e19e8c409f933f248f0529f8e2220dc359529d8bea3b1a94bc5b91c1d4a563bf91dca52307842c6528d897a12fc68c528983c2161a942c06d02854a0625e84bf0952340293fc4bd095225a293ec4b3131549ee1a2932f24f3285c3595275964a17e45984eff897a12fc56e4e858ce23a124fcc09b13f11f5e0f187d68fcf05fc3f349578306255a011c0bd0045036602c80d89df73bfc77d4ecf80b23b3a938c0a127110b8e05282e2940b10f4502442d813a10b27fec0b31ff940be02c902e9fb30f5c7ec4f77830a3dda937c19f0a993b4621e8ed09d7716c475d47f9813e1fe2935c6c124dd222e04f888aa4d3029c9624753886a1d4a73cc3351cf13cd62f18f34a4cf0d049214e07861a381a615c5e11855498635e8ee29e7b039479e525ba47a)) (q (ReplayFast.packedGroup 6 0x148c738539189fe4e42957caa90a0e2a9a503c23906a92796923881b23ca20749278a07067a388c92b89e50a1e278a503ca030a0a281a8c8c6010bad459e11c8800a2cb19fc957513b84da169a89ac6a502ed425e2f2858680a7038c0294ca7994e323a77dd16b230208ec8544d659df6459484b823f226935066a08d64a26f1794652939709e943063528626a11b42348b390a5047a44ea84ed19104764302846d08d047208fc84e508da11a08ec89b49ed86820cf44f654fd867a0c92561cabf09fe2b0a27cceeb0a5613e2a7dc5030a0a31b2a7cc0e503492a8619d8aa0a9ef192c2d4548f82b2523a7a2c4691e892cb659686aca9eb099413585d6a9e701442c247f9806e1fe2a78c0c30211531e2f285671cc65322490c94b139a248448890ef844e2eaa596cb2d02e543461c38028a017402c5f784c31825402e25f94c6883310642b483870b153ed687790d11f6a402aa77c0b101f143be8109017024243ba810c115022e40829ebc5c904550e361c6841296d74f5c2648b6a8edb1db415c54a38d6a490ca5154ed8efe204c2748324a8e719cca3954eb866a195c7dd8e790596038408454c1a9822a1aa69d4d314a153a63388ca8a9cf315c19d8bd0a9cb127c94054e3867a0d5aa70cf3d05521e8aa6fc2a91e8953762078c2a8f471e8c177503f879240faa6dc47102b2105427d54d9882a13d2a6bd33f0f6632a25b5cb6916d612fc5b954d588a218ba776c6651dda491aa69cc8f183636fc58194d1844e525aa4fc6812962196a958d49f2561533e19e8b36a99b00b403049af935e0502a65c2352993180c61554c789922fb2a62d185227e08e48b754c3991e0cf460d4c1198220cf464140c785ea031c32d54c19c9a089c62b54bf8d064aba6a6cd4d150d52f62c386570ad215ac16794bb81c200a2a5cca27097e2882a5bca5d0a2229a2a5ac2ab055a00a2a58c2af296152ce0808142a9630ac401454858d82380c313827700fd25ae4b58967099a33a24b5c4c7097e25aa8f4c66523d11ba633286e8a7c3302c7118af0a5632f9c1a28b629b9b14446e64da78a1613d2265d3e12562132c6d34327867a1ad450b832696bf2d7c2fc8b5c92c352144b054a78d0611b4158865aa94b056c0ba53dfa94e52949ef54af983a388c58254ad98ae2eac59954ab820a0bbaa54c0e505a14f7679986830cb20bc277fc33d24f20c9a59ec33d06822cf2658d3dd173131a625f8b3a897b3bfc6348c8f097a32c277fceff098612fc63054a79a5e371c25e8e28a94b130c25f8d10a94719b45e1549da5b65274359527fa33246041a99130992b0cf4191494d86762532258d27f0961324e6498c94a9432f5c1a28b52a93f0d04a4ec33d1695526e5ed850117a952663a38834a8a71994a2954979c460cf49695495834a05ba944c341151d46862b385e3251132b606284a2993b0cf494e4c9598c232746568c950a2a0ecc8d0548f88e213da6f3c6671bcd2a8e545834515454c4e9898730a91b178c34b8f428957523ca4684c5095626aaa47cd91133612e467a4955a92a523c26284ab12a952566408c5b0972254a4b0c961191d524e0cf8cbca90b52142569485098e2552a48c4ad097614044bc4d838a1615224cecd83095a131c4ce548f929e12bc62e548d9a0612bc4bb4f13833e04141838f12a91306342a854878976265aa42cc810976254a6c1c98d0976360a4b8c971290d520ea429483098a12bc6804c999b8627442578dee92c3326425789609207522426184c71205522651084cf120d291626184cf1315242652284ad098e2422522ca450976241a6c5cd8b09762652511d489098612b45115489948a12dc5104cfda912130c2568cfca91333bc25b8d8a99ef316c25b8c80934b269426184ad19ed26966c184b719cd25c6a4489a5095625c2a45ce8f0285522626284af19f9521e6c58995097233baa42cd8f133212e4679548392ea12ac4d4548194a22974257891093fb03cc4fe547f8212128a512ca1f0a022892a3ec6650cd237c2a3dc6650cd62f3aa3cc5b10b762c92a3bd2f702ed51d635e8f40a8e719b46f24add965e16f456e54718aae172aa37c2211d7a086aa36c5b31c8951ae22683f6a8d308540a15467861a2f8a5bdc4ff0a0e2deaa32c0f32209518e2859266a4cb0634932447b8cd211eaa30cd990a0234f2a2fd447059151761a08354a8b711ac7b68390a89f0e6ca274aff8a0e2bfa57bcae515ed516641a92daa8af19c4a2ac34128a94dfe2838d7c9b3b4dfc6ce54558be209fc9dd54538cde19c45cf54519f121aca6cdc3410f824b6a6abc6791d3134d66ab84ff1a69355e6ab8d9aa89f0e646704b8f899a26425becb8f0a0e2df2a26c5030a0a2ddaa25c67f0cb6449e2b79126a7ff15c49ff5361838e11ea36fc6df092d45c633f91709d6b199475a4b578d864d82153c2a716ae20d2a24c4cd273d1fce3f98eaa8f97071c15087caa88f075c0f18028a88b1a0410194438ade16a2a20c277287f09cc2d34d418a0614146a0543d854219c43a65439862e2f8a5d3c46b174d4e96a1c8d9e9797140ca10472780da0fd237bc7270ded12063358bca88f7120423d847d2749267e26384ad133d50ee3d982baa873141c6ad535f868217c49af53b585764ed424b54378a421b8428e543584fe3e323e5c6770f964cfaa19c2a101aa) (q (ReplayFast.packedGroup 6 0x126c030549188763df2a39c42f091e3df2a34c43507060ee242ac3e108462152a33c53902fe49c2750c02d1d411f8e0c487e2a8470dfc1e3847f073d431e090811b218d4fae2b385d6a7134e243c753e1a2aa0b5c8cc53d38146018a9e2c66924a94eb691c81b8a33f467c2cb91549e930a947a45391887a06a43cc53898efe4dc61518324a65b053499752ed822a0d5a964c2a30da94abe152833b05b9474e2f386c30536189a8c8c5df2321469e19a94a8a34b0cb4a33518d8bca4f9a0f6c33503d9462635e926e84bf026c12f41db8bd2076a097c0bd025d0c2e33e86bd06153dfe0bc8f7e8f1701cc3c54fc580ae3f123ccc59d0f32432a8a4c3dd00620182853c23b214d44de020806e9cef0ccc73b511d8b0a4ea479650ef80da114a86ecb950a0e2e0a866c3330d5942961488154a07f508ca71500f80da04140a34d4d85620abc2b294451e5a4f14a584cfda59233bc2648da299ef012c027816e81b3179406c833503ca161c32b81ed2979335e19e93ba992717e48d64c119fb240fc81d4c0f820e3eea596c10705e9288e8e983d720892796a5894be934b138492b497184120bd24aac2930c0a18a2481c64b0c9a032a47ec2930c0618a206cc5e50cbe036419b81e1053216342c382630c9e195c32488fc8ad70cc40d08be289574e44638850719050afe2c685870ad20eaa0dbc121022a403a0cac2ef040a161c32b864905e503662f2865f194a531c0ca93d327ce16342c282350382193c32b86490ad20a4c9cb84ab057e0b4c042856b0d82189c2f6827703fe0be40db8c37017a536c08380c300de14b406c9483134a5244511898b099e339206cc0d9214a46248a4918d2316463c8c2902b00e210d41e48597031602649b8456b8bca06549f38293010a197c2c685850c9e12aca6a86a5120615aa490c1051f75240e2f281950526531c32f8ca527a64f9c2c685850ad20afc32786490cae0c1c0db810103fe0bd215fc64f0956192432b82bf0d82189c0428275036e240c0cf80dd02de030ca34814492070c74a3744ab86621b0c70194d489374a8c37642bfaa1234ca0cad4c70bca197c90f849b0d820a4c9cb8627057e09dc0ff807f1c06065402780eb02d2540c183854d295614b20cac49b0bca197ca638293272e1b043178627057e4d5413b807f1c060cc40ff827125ee17b490f8ca5032a129410e81c1124227940b0854309f63ccc4b8948312aa12ac48189a52922288c57a94d1181d288e26384c312d127960b7854d029a056c2858523165a12aa490c293057e531c24d86c10bca18bc313935503fe17b497b827104ee197c9cb807f1c060cc40ca84a5043a07041698ca5124206340b084fb13ca036606c8d9d1a6a1ba492391e909c22074608924f0a0e2b947118bfe81b3448c842911d219a00cc06c492185260afca63849b0d821794317862726aa07fc2f692f704e209dc32f939700fe380c1988195094a08740e0921f02de05340ad91370a46142c0858fb512421ba44e485b912ed06560898307033e52ac10d816f038205342a6850b032a288c596cb2d0cca51ca511ccd714465304a564a2399fa288c64990ef1839324e26184ad1a052cb63588833249e2cb4a69850727c12cb63bf924f19ee33f45118e57255e4cb460b85b917d90656854919924fe44c486e8efb006605f40ca42bf89361b042f282930c5e4bdc313921f057e37dc252836f063a2b0e13a82208d3f168432d436f866206840bb42bf89361b042f2829325ee189c2f694c7272e487c652865f165a067c34f8ac30a9a142c1b780cd009e540c1d580270ad20acc2c3865b0382198c6ce8c930cfe1ac4419924f057e34d45728afd0b722b4266bcb0525da2cca649c6b11066493c15f8d3515ca4e244d2436f833e1b042a6865f0bca2cb434f921f02de056c291860506dd2b0e32f85e509361b0414992f7165a067c31385ed298e4e5c56195031b3a153428586e91a692c6e285854c9587197c2f2849b0d820a4c97b8b2d0d3e067c313921f298e05bc302815b226e148c1b7c685022205140a1821500d2161c32b836e93cb367469a9247103a209c927871d06b62b0c711949a924b0cf4492449b8bca126c9aa829329aa1a949d692f716360704a83856b060e324c94089e499270c1c228862904ee07fca5549e5a98e14ac77d913723563534a5b89e519252c6e2f294d50d36197c2c386570c920dbc02281ff043915ae0d287a08937487c2f28ca50cbe0a4c9d6834f27d607040f3858103b2398c15994c900fe196c331856b093645c429591371a6515ae58d84bd27be15aca1494d70a1603b4a72449b8bca0a4c9f585811cc65324652865f275a0d3c03f921f03b20acc32d86852996182c69991370936335c8d2919f2332441403b805b086a061c8c092f708a23bec85491a7013e49ca66bc21508a2335a9f5c65f0bca161c32786570c920dbc022821d04ea50529d6c6c329a9335e7e38cb1a7d6140c2838cd696d733d427f8d048ad72dac65841db8ad6076c2c347a182ee05cc05f87a09bef013c0754dcda75a37346fb5509a9b600a2a73d4e7199d541e132827128292cb6360819f1659505622886289bcf1a0ca0a46738ce6379aa82c6050b454b0e19e92c31c45395e1138e56aa07013c0b283ab071213eaa80c52329fe05842a64cf799ee12b42618c5ca9ff) (ReplayFast.packedGroup 6 0xd6e05e810c868f03547c241038d26031e520835b147e16ec2e085b51476287c51e865f0aca0d1c79c85890d3a07040ec81e7020627c41018681288a353401480c7060e2172081c69314820d6c51f85bb147616d451e83470aca16240e088a102064c1c4ee43478d2629041ad8a3f0b7628ec2da8a3d0aca170450f88a1068e28d4334810313ba0e4c1d38a3310b627c4372890500da140c51c819f05424c1c92981c1019a161c355948b27d9216e3498a4106b628fc2dd8a3b0b6a4d5451e435b91421a4c5208347146a19a408189dd06b6287c2df85b91476467c51e435b8d2629041a38a351d82241442d8a1123c6209c38e88b31472280c13d835b031a32f2501c8b31472113442d86931482284445086290bda290c8f4833d140521763498a41068e28d4482810313ba22843348ca90b55216e08189dd0d26290492588a1068e28d442d8a3b0bca16340e08fe1103a493c8c6485b853a040c4ee869314823b044828347146a16c451e91e3103a493c42d89f10606080c99e821a90b71a4c52085b1020627749c081c9038615ec1a38a3501e6040c4ee82a10d262904450866910ba216c8f1881b0eea0b8439487410902118423186cca703040c4ee88a10d264c1c5204ec191421a4c520810313ba01b47608a11053a0c5c110822303824e0451d85b1147a080c98389f0a7030a7403683170442179413a8e0a9d8322841a38a350d262904925806d29ca28e47f08ec113e2206c8f293b114853b06450810313ba0d1c51a86931482492c0368fe1103a493c33483071d8228ec2d88a3d0406087c99ec1c1231b388c5014ec1860e01b42f28f9d231a4ea42c686570c9215a401481c1020216ac17980cd06723b040a0524b8d262904519839311420d1c51a810313ba1b944828503292628e2372c45b01aa120c3728fe0a3f3116c240857b260d369e0ce8331287122861a38a350d26369c52043478d2629041a3867f147a16e42da8a1f147e28cca81869314820d1c33f8a3d0b6228ec32485b5147e17942c381c10d0627c43318103114227721a3c69314820d1c50f91f9098628ca8fcc347020627743498a41143e170451f85bf147616e451e8a430cca467e9f981c111424d544f843478d2629048cf8a3f0b6a28f42dd8a3b0aca16a41a393fb0b110d1e1a3869d0d2629048cf8a3f0b6a28f42dd8a3b0aca4ffc32f8f2d195b11b465643478d2629048cf8a3f0b6a28f42dd8a3b0aca16a432f911d0b0e11b41038209068e32b6656865aa33f1a4c5209171147a16c451d85e5275247e44828a330d2629042638693148216c451d85e50a06467c51c51f980da0fd4796846d2495467e226926b07ee083410b919ea2e3181451bc2010b4d1a4e51b8a351d3628e4349810313ba0c6c1848319120a27c450882a114860d049208ca981aa28ca51bc69302062774519831b061224144f880d50cee290c150831b0632241450880f3287632a2349d2010d7a22cc51c43018cf61a4a081c10314820c540968a3b06021aec51f85af0d9628f2459c50314650c060818a41062a4802096c31503ca04b416486ab0d4a22cc2c3412d8c9a195c34886a30b0d040e0818a3d0b6216e42da8a3b143e28fc0f285e523fe47e49d483a51e5a28cc27f94db146d040e18089f1270228ec2dd85bf147e287c096943f1422290c0f195070cc20d0499e890500da0c4c1a3946b14720a9c51a931507ea3eec32a8657020645c2153c4b3054d4cf6a248a39089a4cf2a83c5ed14860d048f49503146550fe196830d16ae1814a1f412d825a284414e9317861a080410d412d93e204b433f8a35262e20d43e691e11b4f12b4519412d93e219ac0968a332a06478440d91e50eea369c2d281f1255e280a6d3c5ed25b6290a096c9f11466154c32a8da72a06478440e88250e4a541c51a84a307ea0fbc076805d00da11344828a39032604b2a83c66b08b6204c1528a029b4f541c32b8a332a06369aa83d50714654c5e33f8a3514864ec49338a390a164c5aa83c66b2a06478440d87751b4e193450192af03e216a26d3cda7009e0cd41674da7875a0e1c1c48da6aa0712fc2638a39292624126d3d1e11036479427f8a371486369c9335381860227c433081e50aca16249f98587072628fc34e86ab0b82287c1d383a5296a28cc16482cf0626033448284c723c2207418f848308b2116c32d867f1469492e08184a29763142c7c74301a7022904180867d0d221a94458924b009a541c51f82a9176228ec2d78a3d288a080ca23802305e94e0615482fd2a064e0451e550385fa0aa4340820305ea543451d85bb147e5114a8181e3288e0cd4011550d83ca1594a85c2c90d56161aa83c3010d1d540e149821aa70316c42dc85b51476287c51f81e523fe179416685870b1a4ea479680bf14663d6c9c054e5889a0fe27adc6551eb613eaa6bc2dd05c2061c07c4ee19dc21ad2485d4d7121612fc4834a6994a229a42608910a9af13342638a48a9032424a4047db8a3a054c95187daa9ab30cc1a28bac906f20cc41b87fb0dc63cbca69c41f0c29534610186810ada1692a56c32d2959532e19681e52959531e20784f4a97f11b425154b7838a388a17dc2fb249552b617d88b0a957014486854a98ce2535aa4dccab0a06321a778c6711de2490a124c0ab04914d6602a9358893700b405980a102a6)))) (q (q (ReplayFast.packedGroup 6 0x559e672850719a555962838b66aac733d4ab0c50719c53446688850519c547461ed91d0aabf080c1104c5185fe3142aaec27f1565556e8f0922f23b9458e8b19266aab30a64313555783ca250aaaac64d0cae168a2e2c02b0b8a4e0c38386f4aaa7089c5595551822e436a81fc2a3207d553e32b8588aa9b083c2d452038c9a480aaa5d04d0afa4162aa4c2030b52195c1785547a58e4dc2a85c6490c9a542aaa2c027004a0acaaa1c1dd234d39962f38e64aa830ccc0ee825ca8a30cf4a2894e2aa7f16c44e2553d8cbe1984a9dd479163a16d458f553984ce1692a9bd29b0f9d54ce51983beaa5b0194208c41128d154ae0d0854caa0b0e1c1d6543987aa54aaa00c3a91f514fbe2088064a6cb0e7c28284d2a29315549b24ac9813e51a42108ac89f83061ca774f91814a45227aec47d09a53c9e0d194389b271a8435386268fd3197c1d4447588ea364c3f48cb10cbe130c2df84c91b3d1fa623a87e907a60f7ca9647e9a7de500423a8d930fd2197c35086a71e4e11fc67585b12a6633b2793d52d0cbe18f435486a10d4e190c251849d020a54d42a183a9052650e4a828f270c4e3e4413a82771eba3f042cb835317c14fbea0084751b261fa4066863d0d52190c9f7896b2a6a128c24e85230a8649dc0b855358d421a9c90553ef8cbe130c9f74d938cbe364c1e983df2a5554ce30295318526189aa97c3a91cdd54b632f952b87523f4a6c9c65d08fa33ca3f4cd9308fa197c32e87e89b27197c23e8d930b7e546e2e08daea9ab131c4b985bb12d94fbe26785bf1321364e32f8b8f99d616ec67847e99b62370c2de8cf288eb197c32e866108ea1fa447a8b8f263a364ca8d531d8cbe19747404b8f8fd223d432e951f280523d632f8b8f098e4c74a8f88f513764d4e2da89bca63b131c25f89b30b6226c25c7c65f2a4e547c85285b1171e367a852cda1099a264a6c9cd93164216bc59749b3897e131c4d948f5aa4e16ec2d888f4a01f12fc26389b49d0336c46e185af1b71364e32f865d2a3603544e88d4d8b5e26fa47ac4c713891fa6320863d279d157613a85a888eb190431e93cf2802197423a855d08fa36e22aec0cd0fd2157447a847d2a4d23d6036865f0d42197435386612a3e0a4c6a6862704ea180c10e81c111ea364a735c5051a7123d625f8b171c3e4d4c70c455d8cbe19745c98bc3176a12fc2dd8baf2a3e2f0223ac0cd28021fa432e94d508ea11f45cc44758cba198423a847d160511d6066806d202219d41e194010fd215742d785550cba0a84852900f1cbe1654740827711ea39ac3b486d508ea323c19d8c1aa01f0334036901102260f0c01680650de21b7426a8475201d4296350865d0d4e09d4133862708fa370a808c19d27dd403e1508675078601b406694010fd215742aa863d0c861b5440987690eee403c17080ed0945403e0f885970b2a3f9447ac65d0cc209ac98e95028abb500432f865d0cc236c4590847501a2035c808865d0cbe2eec71e85f50ab91fa6183900e8abb19b432e865f11ea19845908113054242943598833106a204c3a3855b0b2215743f450a58cbe197419c83411972067418b90a4a023044c32f86450d4219743538e390b8a0a4c38386270dea09dc13a8065202238f47358bbb068a3102a6ac0cd00da197c31e86430b6216d4a9684bf2a56128c24e83f701da041428594d52a3e150c5dc8e3b02960a847788317068232daa6ac65f175a0a8470b94d51de154b632f95272a3e5086a108d9eaa57197c3308b152a3e2c7aa93c65f2a4e54a62da85bb1b55549e32f95259b5e16c46db55238d5205daa00c65d280211f46c75521852607fc110540188fa197c6c385bb0b7e3634672951f28023612a8fc6a10d4e1134905551d898e2682a8dc65d0cc2271c06a8b26aa0b190431e9504a84700eca11551985460ca61138328aa2f178ca8ac56d0bad544e1868b56974b0c645d25329867647741aa8225265154462f481e91f7d267e4cf898eaa1f0784a83c5e90b0d27964f28028aa07086c10e806d06395396234838ca073197c81c85e925ed405602a805700b64052a6bc05501461482a45c6990d593ec62878fb08dbf19bc36f86b490bf02c40bd885ea8930d141528322a32315b48c8543f817e030427b543b85fa22c2a03c16f1db205c29fdc6a902e146568ca859722954fce6f289c7095e36e23cec5970f394fae33f93ff288600a25f0ccc317c20d145ae523f887a48fa9c1c09900c52ace8ee833b1565473e3a3874b05be18e424c51639f123c928b0d1cf22c2164c8b151cf8b2e16548e74799887a0dfc1e38798a70310f43cc4763805e01820ccc1990db61d8a7cbcf97024e046c882533da546054a925c0b701f1467e05b8152a31b0cc40b9428584760a1280cc3d307ae4062863c5970ead42861c18435077541f60158060a00f0fec27a4325854a0c920dbd0c7036e401a52ec07500e641f213cc1ab047209e24fec91113fa2972216c5c9085940be08a90549fe712942a846fd8dfa1bfa7c2c67d280d3ce619b85e325d13b0635e85509c1f030c0854d4d9c1e36ac25f8e2e995316547bd87490e0e170a59acb351fe60eea51ac0ef0fb528ce9c185fe9407179470548a18bc24faa42ec05700b20b8242dd02f21410de62f383788fd30b84a6b80570fd11b9695e86d108c253ba349c31716ad) (q (ReplayFast.packedGroup 6 0x3fd2124d59104f2411c0c4905b09263fd42ce9065120601d4124490384f2411c0c4905b092607d60578a6d1d3d055e0ab8f7504d641920abd0532b223dd48328cc9209e09e40a68903208e060482d80af04ee09c482b905105ae0c840fa8a5902ae10ec26d9063297e14b27baccc9209e09e4823818120b6167421e8f7520a6564493482d72262415a7bad05b1992413c2ce8279208e099482895851ee949a682d843d04f2411c0c080731992413c2ce877a99933324ac893ee999349a413c9047030201cc82d827520ca41541078fff0b263322934d05b087a47d613a906494b3416c13c904700e60604057958514b144c6134826f20a64144ac8957ca1971b3c8274f7784f2411c134905704ce0b5c8274b3584da414403a935892df498c8fa48079f2a413a20dca6d267107d63959319035a0b5c0fa427984f2416a1a9cf77086e4a6213cc27920ca09d4827827120a206b4ac1827920ca09d482780590186412413b905704e2414419081ad04d6414cac8896f00e602bc012874126324ad495192f3045a055c21a85c706a509e620d874104f2414c133904f04ca2cd220dc0c3209209e4829826920ae0994828832104ce413c0d6896f015e009495a92a3045a055c2e385c906a7136c20d905c84f3432c82782791ffe0154061904904e6415c13690512b2202bc403895684f3030c82490cb209e09cc82b826d20a20c8482b81f720960d4cac8827904124132865c80700b256444b780c3209201cc3e18765251e432c82b91311ffe07dc825860f24d144c64b780590186412403992f320b64a9caa050cb84de2cd682881ad226125be0619049011605e40c1904b20ae09dc0fb827320ca3ffc827905b0d3f4a9c91f459f8b3e1a7a403c43d20b5115e21992f28337044c0cd905f20c2201c827905b0352432c3a4870103ee412c306957687770284093806080cb1d2495287ad0dd60eec00380648337418482d81f720960f4cac49053014e25bc13b827504e2415c827905102fa0d4c2cb86d30e8a4c6436d876103360a2c297860b08ad25be82d90650b26414c4b7826d04120804828825b209a08e4515496fa0b641942c9843d03ee412c82980a7209e169c40a8b3512de086c0bd8139208d3f167e283b881fb0b5c07e81f8902f4a3c8fa4807814a02a4aa543c5878a205a3cec2d70b2e0f5c249879d0032201aac8c0a70146552e82581f71ffd4fbe8298f95841641523d5c59307ae4fbc1df46efa0b20dfc37741f783ee1b3e107905483ef41847ca81f7049309c482841f7a09e416c2cb8f950492417caa5905907be09dc82b87ab0d9e1b4c82387490f5a47ec242848b021e383c83182d32092228c1a881f68d9f0b5c36787490f5a123c8fd4f959f2a552e3d59061094a417c124c24920b53e56827906520b2552c83083df102a3e52aa5c60f2b153e56826954b195107ee0c3805705ae3e549798a59263200540fd4f95801e00447ca4f7584ce09a48279057035a0b5c0fd92631ee9563e40a904ca1e7005c00c80f924c61ca2433c0f9002a1ca2174c07525e504de174813720a90ba608982d320c243cc7ff814b05d2413c82d808d07aa10f4832827120a206b40fa886726713a763df8e9cab1b00bcac05585891e4182ac0c0a500c51eae09f905484935634009801904921eacac29581085e0efc242848f208e04d4707826b04ee412413a905320ae060c82780ab0f095636ac68249a0ca0924ac5558dab0210bc3d583bb2b0b165c13a904e8f571eac9479584ab17414cac4c21720a9561e055861308955616138827520a2413c0d695838b2e1ca2ac0c3cd20c155fe11c82868ddf164c82c954b07923a5c37785c28eab08ac3aa85feaafb01d47e655418b3a10f49779319077600648654a0584724b7240ac21520a91d762ff872d902a1ca2124c593079e1844055842f0e5a0eec97782488e5b184405583cf085e1cb4124c7bb04911cb600c80070c2202ac39682870b260f3c987931900c61ca47ff904f0412413411c826d20a11cb61e787610eba4bbc3968e97140a0df41c185c7082a4172a73c20720a90926124850508954f967ff92a787aa4182898d0cb20b543ce09c9054878316741bf843d07810a06618937083330a041a9817d033125ae12992f68997132c4b593e5099e13244c750eb898e13346cf50c58bce0a64aa04be1995612fc6434b41a54e32e250ecc87067a3052507cbe118960cec5e24a01977a32ec19d8c4293ff27fc5ad834517bd27fe1a0833d168527be5f08341067a2d124f6c9ed13de28041a28a1c93db27b44ff833b141d25365a0956d127213042638e28927324944a68962924b249449c501da262407408f90eaa0db4ac4a734c69a3c22ef25a0d2b120da0cf45a0834118d141b6a5084bf16b22f761a28bdca0cf047c0928127218929a6534823d047241b2534d067047643ca485c90b14d155ee4bf80d515d155e61bf8e969a4334847175577885e14fc1e6844aaa0b01441d653518cbe54127f2c0a507ce112c9a880609ebf3d7c2ca85971fc93d7e7b785931ebd251e4a38448aaeb3a7c7e28927802e0ee2492c925124d55c635d9571245955ce144835696830cf41a08b40aae31aec3249568aadf11fc1e38966a42b1aec90a54cf8682533aab6cb9b183a0cec648556b984a2e8419d8c9aaad3177ca7a86030c4d) (ReplayFast.packedGroup 6 0x3be2185c10b06160442403c6c506623a0c403510f819a50c287cc303100d43c695487a0a1cb1e8413150cd86361a527ccc65f1f31432e25d9464a14b179c7a15065a55e4b748ee4aff913e538a576caff15d9418e2298548a0c3418472285f91c9541862f885f51c813e567248e4f0bde39323d1c7a30211361606282b299f3179c138932299470cbc13b8b569357364426389aa948b176c13885d4931f1b14651496992d212dc522496992d212ec2638ce492d3259c2568968896312c467c8ce9131e12e46c24a699f2a29a4835505f894602f4a3f505d81e60b8282dc1f1244141665108507143d216e8a18321229506b60d6885aa0af0b243268690a0ab48ec16e4dcf81ca373a0abc5e102ad414e15288128dfb00dc1cf86fd00f941462a986311e1a175a826c33d248e3ad441385352099413e2669246a09b1c74a714f679de220cc41d924f0efe1c740dc94e31ece53f277ecefd248d092612485a4a0970a54361819aa09333ac263896ca08f16f42dd8d2ea05f35ac2838daea03b370c2818e249c4f389c2818dc49fff05ec0cb461d8c3a18643564ffb82461f5224dc12109353e7632b82b1055e3cb47ce4fef8d7655627cbcf17221d3e5603c8a6921e208fc87c4f7795ae3dd6567839b15a13dae2f89424811b134c3e7873d25361cd41dc8095011a065a77bc43b0a72122c1dc953709a53b565f7819317a53b4619d834518d53aee1f0946726220eea754c0b31d4139a621b8ea89ca705cc0238170809b013402481749c5303049724da9860e36a22c5c5cd1dee0c8a0f4cbc903d2162a6e9c6c114d936a633f820324b2041432c84a296ab2cf45aa4d139b9a38a207fc0ff23be344c2df85b91c59344e8ef8e390af2477ca364cc98bce22ba613c313234d2cd65e4858894fb179c0ef92e094db1a5c7344a59a23a4ea45e48f2d27cd26de99f923925b526ce36185e7053618ba4d4d54f24bd267e2b28da885ff0aa417f80e7059925be19b81709163161c35588b092770ccc0ee943a9273141c66a49258a0e339a40ad0e5102a131c2668d84920726cc85248178d461aac1b94815a1ca374c87284c11b1d203640689b7133212a44d4480d933e12fc93e48078d8a0cc461347d380e208ec939477b8bce114a3abcf9720391d4e0a6832109f60fec9ca475186660ab40708e528ddf1984866458b8bd2162a367c0a724e51a7e16f848d248508a6a24932f045608a40a944ef816e1f4a21cc52b09ed106e1a282a501e612ec77643dd844e51221e0d34306a90bee2ab848085af0a841a3881d23c509e600e80e127d9092632b864905e107e62f481e11f7d07de05392f283eb249449c8341068a24ea0cdc33106ed04de19682fa81ff13bc75d8d131a55000e001905a80cb00c41ee9580800703fc0328095000607dc242810b026e0442032c1f5209e165c032819b1ffe5644953875683ef066c7ff92a700ca07d4827819b1ffe564491f906504e2165c82886d30e924a943d686eb077a001c9e9400380ca07d4827819b1ffe411c0fb858f049241941eb9585000609dc82b400385ae07e43a292a5241a1bac7b5800327a509260cd8fff00ca07d482795910d3d07de823806503ea413c0cd8fff2b2201540fb90650b3a10f448188c10f0a1dec39b800501e63fba0fbc06503ea413c0cd8fff2b22165c1eb827120a21b4c95286eb083507d6136905104ea4194032959103363ffc30794e7209a1dacabf85c70b921d8482e930f2786282c82c4065a0a6201c032859720b50196403826b20ca066c7ff806520b610f41eb87568337562c0fb904b20b609240cd906504ea09c413b904f20a2415c36993190ec229f4ac7419ba0b607d482f860f102a413437784a507da1b3c0cd42498b2e164c8fa904e83eb432c0fa905b03f710bc1e785972b0e1eec9779319101907d60fb904b0a7e41820abc5670b1501967ff959120a6023407f826b04ce0994832904f20a2165436987490f5a416c1eb8ed100ca1214089810b14d9053e1eb8e9681ff009482d8157209203fc21d843520c61f8c82e40ff92de053c827905b04f2411c0fa80ff049241942ce81fb20ae09bc82886d30e921eb421c83c120ba47dc82c40ff92de053c827905b04f2411c057808b2b22414c7bb826b04ca03fc83290510e3e167440b424992de053c8278279208e02bc13b827120ae41440c382d723dd07d64b7814f209e09248318157209209e482380af09e2417403b81f50ea2419413b9057030e4df23a8c1f502ae4124124906309e2417426d896f029e413c82d8279208e16740fd8ed520ae1724137905083eb25bc124906304f2411c057808b2b22414c7bb826b04ca03fc83290510e324e643a9414f8492418c136905104ea419403a826720a6564413c904700ae09cc82b818726b6053c3a992f3257a02bc0fa904b25be3a7c3a8902f041e3ffa3a9c1572092416c26d84f10ea641720fac279208e416cac281f71ffe099c829959104f2411c1399057030e09b4828807503e925be82d82792b0a411a3f1c4f108250926124904f04f2411c0c4905b1f2a414c82a9591041e081c3f18fff209a00bc59a47e3841e4f92124c24920a6416c52c90650b3a416c13c9047015e0994134905120ae0b5c4b787e294b309241359052849309e4823818920b6124c1248fff03ee3fec82549038b3a))) (q (ReplayFast.packedGroup 6 0x2db45c78665068a28a4a6a84c701ca0c4c68b834f2ba2091c2dd92c49a2f11f486d4a29a08e2db483880fe848f3c741a283351a2e28a44b6819d01ca309c0bb8171038201e40a6932f0f061c6c1da883b048e183c35952f9868a0a9433291e723c24be440e881b104e3a140bf877f0eea1c7421f944905ba29d4053957caba3201c991830f0a4625a2ae7c8331cd93c76186931d1e3a077414b80e900de088a838c671068a0a942c7868b1dde3a1440e881b0efe1dd4192832305ba02dc3698741254641c2ae6cb69098e24a2403c1a1100d5356a6a8b8eab6317b4aa54b6dab622db2823cd1b208e34b2ae5c19f02e249dc0a255c999ea33c462d8a212b8f09fca2e4ed1a5ce3b445a754cf8c2646fa768d2e71da22f4a9c8d1c52366457489f9391236d4b9e973833b299e2dd20ddc1bb0469571618b8ca2ab87089ca125583905a48e25f7d58317dd4ed633b93b4ab832b542828aceab7f087c022806eab7b09ac561500b9a56338468c900b1a1d24e627f8938a46f48dc9a055bb8a0e3162adcc661066a29b2adbd44f19e156d62838ce0ab6733ac66cc50719b1402e22291ca97ef402c5fb528da51a341aad6c30d065a0a5c0ee95acab632dc42dd8b72ab5f4d2c5b34fef8bce3fbaad6cf1d044604ec1bd4cd597d6141c5f64925924a335427f8cd0924b140449255ab96ea4d3c518544f8a0e337a68cccf3289e3462a63d073298e00a2ad4c1d7288e15ccabb55a7862e0552ad2c5e30d5952ee07494ba8c4b1b0431255a3817a042a834c6c524553a9e7539068a7230dfc9c855a1861e0cb436281a306e9567e36183ae90071b141988802ab3b035492a559b8a164c8aaccc0f103163bbaacbc5e30bad4ed607982a1276956563608f0eab2705348cb53d3a54a1bac9e95591885e0ee2ac7c2a10ce20d0496d8833106a366c927874705120b7a8ddc1e523fd1e7621d879ca2bf457c2cb91ba940f0cec50391dca21746e4885558d8bd24ca2ac5c3370bd24ba29f0c19f029144169f091048ddf1b04377421983ca0862ac4c48f22a91bbe2f386eeab0b46e4884540d809e5032ac1c50517d54fe69fc922d0c921622abac5e50d7639828e8c0251d1a1f5ca1d4d279c22089c6194d159a2a38d46938e4a9eef3ddc57d839515d1420e1e491d09f8b55d40098fc489db01c403b9082871b13b41c64fbb887a0efa328c68309463eec328865913c956062f88d80974319a45d0509b80ea01c403b909aaaff179c9354de7868a2f924f2cde713c9203640a880ca37346e4249848d236d46e68dc848f23854bc602d843d25e10e8e23f803b074555e63518550aaef1a6432d907388e241ca88ac19f12dd41ce23780289f2f2f34665833b18a53c5e78b8f9720e6109c88a55598ace29122bac44d07dd08ce2f185750466175aaa8d55120593c761998f1caa9f09b413782f0a90f12b4a4340cb88e2032aaa5d2092601550e246923eaa83336c69c83991acd479e8f091e725b554de06e816eaa5701141d655278bbe189aa80cb0d095a2c12a73c573081e1772497d4e72a0224dc256892eaa0312bc2638b9ea9cf24b45c584bb1731537e7248e4f0b5e38f29ceca79150616bc5384f95a0c23e5284cc07500e242627cfcf9f273a51a20f5c5e903d6076c7964e8d85fa3a322b5c30d0ad5535e3e0929ca20f122c2469106a713193432b85a4a0ab41541ab477d86761df48cb52e7a99e2fe2864d38906ad3dfe35285490aa2142c8644ee78d4a1e3c419835715723e8a38fc66b06760a9477382bb0ed2493c3ba92c70f1e4f64192835706aa3dfc05b811d014e03e4931871f0b6a4b9a864c18d22c54026804811f2191400e08e900283d707ac2c254bf844a545a784cf090f1d163632b8655020e032a0f5cbc903d61632a05c1db281510de03984eb086e50daa5ec1d503be00a2a51c3c300c52ae60c68b1a95130d0419e8a8895432a8455c482f905e1da2a48cc190b6a305a50bcfa3142e510a97fc4690941465e19d832481fb061c07e4adda5fe2b72308d19722fa18448cd54838cae0ac4a054e259c4a13046e14aff95fe491a7b3c33b054a3d9c933546d8bda519e13d8626a8cb4cbc50b9242a75b4eb47d150638a46418a500c33d1d6927fe4ff8a00a5f753fc29192faa8870cf49b85263864a0c8c91f92630da503160628110a863195c326826d04e216929f7c34524852e86335866517414f9e6e68e0ca49705e4925489f8326227a4d4c1e51351126e0bc849a9d7700c475d53e5815255da142c09d05092e961978ba4a70701d4a6b537d81464ce2838c18520e13e7e21a8f9ea6870fa4ac653238d8a54aa1e2c42f07894c7618995429e731a5c79c5311aa4e4c7283ec09920f90de614d8378a5cb00ac9c152e1826a069296fc67f28854a9e24594908ce71a1c339482b8bc220aa52ec07114b9439e34190e6a5330cd4a5e528fa4ae528a93ec6a52a01008e00e8022a043046481052698cc2537a7a2c6991e8919ce332867292d325a4a4152598bd24c8a7f6cfed29dd492e04d8196a47f0604925436587da4bdc0f083a886bf0d7c1b286ac8fcf04743f34e93813a3a4c03d504f879255e244fd4e3113e413a91cc33b1d0547d63a382dca22f03cc88b4ca39946474a787c65f1e1d47be18d86caa3bf0cdc73251318aca3e0c13a85a2a23b1af43484e83854a) (q (ReplayFast.packedGroup 6 0x3f84413871d1036479440e924f0cd249547118fa314ea11ec06980cf038614640fb84610da125b67f0881d063e493c40d86690b76116c23d851101aa2522288cd170b5512ce1248fa7053e16fc66a447b9c4615ec9644249853e16c42dd82491a9e386a124c29f0b7616fc1248d0d0b7616fc66f4249853e2e3c56b847b0b760c0c3408203288a341433284b304922c646d289b520e230e2259cd8d1612269c8388c2288f72b5c5c78ee504060a7c2dd8caf053e16ec4b6829f0b7612cc923881d063e1a0428885ed0b4a15b45f88dd11b4a26d422d80d508f6345e2be848297e32fc44cb889f1831144625991e90dd20cf461c8511184512ce2598dd1097626d2259c4cd0966269a657d3cd16312fc65f8850316312fc62818dd1187226d4334907088f7140c6e8847b1c412e3e18386811a2e552256bc29f0b76389a4b6cc8d0a0632ba14fc29f1e921a1c5c780ff12da38b471d8f13137a36bc26386670d062b5c58f82a9066a3a3417e80e1287603a4719945e971f25b414f8ee5163e36bc6d489bd1c76199456bd071187d25b67a4904b12da16d47a4829f0d0e4c6c4dd8cb30b6a38c48f992c5098e36aa4b6c6871e920a7c2e0931b264a411c4b686651dca2b5c5c7907117e14c9614f8c0f8d06080ca22932525b24ffc607802900d609ac1fa805104394cae2919356a63704146d480ff060e01b49f048b9869a0a4445c502f897612b44c84e89964636cc4e0907118852c767118e8914e90a7e14f868701fe3d2481785b51bae38c48258b1ca5ff37e427f8daa963b16d46598b1d137612ec96291f2963b16d479e819f060e01b458e814b1b56033425693c523e50a7e14f902e99f7141c4bf429f9e92412c14f8c871e920a7c2e08cfb13224bfc6c38c1509764b1297fc29f1b6533ee7d38cea853f3d2467d904b053e0d0e2838c74853f3b941018681251a131c9629247104e1c74412872510361f1c40e831f0cca170444e8aaf184203541a3845b1a16488c2d58483053e0ce41a1803d05f203b424b812b0a324d62962c33d1a154a362838d6e99f73d2467d904b8606201a67dc5c11e9233ec6318fa712b533ee67d89c1134212b4685833d128933ee2e08f490d0e3e9c8238cfb095a342c19e8bf09f4f0c1c0cf82030d025114036814b01c652c468b8c369e932f2c9d24e3388d6199c330868b09fe206c6fe91e50d3256a47b68e3327d213d2065c15901953b963408f3d066a0aa474691d105fa50ec10187d705ea4b7c0854e858a0a35aa124c681054e33a42f683390491353e34385052431345e03682692abd342e92388270e3a47a4684c60f06a9341e89395769a0b0aa409b8ce5017a0bd217fc1e305fd340e68385c11c2533a628884b30dd13396a2394ac99bf140c6784cd58b76337c2838b8e99a338a49d34cc988d6512a630cd4f1a15317e18b880698bb0c5c2a54c45822a217a59bc1c1136d1e2e156878a9637091c5144acf853a5052513c6011c1526be19695129173068cad3456b8a464bfa25ec6c10a990a560f885ed2601091e65884bd048e22e42b58cd5068a19ac0d086c32646142c35a904b052a20cc13b86270efe4cb466449298a0e2b3a2b5cbf919ea369c4bb8929054a15ac56f82d709fe03546818d05057653fc3b4814d2a8d22e625e824711722cda494c339053a249245ccb751b4e1994494856b15191e2e0cf81771f964a4c4d744bd9e2a19ac768834f048e558c66a88b916361e2c25e8c611d0a1a2c153850b0a1e207462e8c5f0efe3d24738478b944e33a444f82a70f163394622853d22c5311628585390a1e1df498d8ce6944f334425f84cb2502345c56a8a27106631146844a27a49e1dfc9a08e232892289c0e082250bce0cdc9954d1799a2039468b4d09854a19ac3bb8833255e0b7c2d886b303e203b4ad88d089a2f0c4c68b4cd1854a478474291e715fe3bbc3c5881d087e05fc44f841b01de1dfc27f87db29f92c6e6758c631a0e4a3444f878a91733354123834f1da23c54ab195b3117228d6add8c5a9177148c25548b991721b0429782a511762b4451a8113033e15342858ef11f1e458c9d69429014e072442f4a3595a20c744b38fa51f4e3f2c51081c7269e52a408e876c91771b04152866b258a044c0cf878b095a153428586b51de216c441988350efe1d1c93192ae8f170a948f08e8523ce2bfc777881d104e10fc3bf871d29fa1e2c53a48b98d8214bc15295b9163622e44a78c5b098e106c8f08e8523d23bbcacc881d087e03bc27f877f0fb60c9245cc52f054a4b1445d88b919de259c2ab94d5146a3bc408e9162946b106c360852f054a19ac285854d031a3344a288ee50efa140421f875b1469535620d82a50cd6478474291e715fe566440e843f032253b4a1b4b1b866a2c6a962d2c5098e52fe2838964a58b1b047428ab915fd2c6e0cf80e502e20534997871b10762c6c92b51f982fe10fc0c884ff286d41c6263959c92532da4ae6959d12513c56ab28b689ddb089c94f451581e614547784eb9a97e20023c5c0a70f15249636281a10335091e1238a288a971b1478a4247971e3354123956119b255944928add1d7216ec77694d5095a4b1467f852308a6152a776c345054a199434592531dda207440d80d50efe1dd48fc926327b12db62919322848f091c514d5b519e5091e4928cd5208e) (ReplayFast.packedGroup 6 0x37c44e98e47095a116c18385b91a5a01b47f091ad1036164c3e3819f093203b40a44c938b0a324c735c4ad1ea135763558a58992735742c286090a0e26146bc8307192535762c285071ae5162636291ec820b4d54069401f803e034c7728d5d020a16d42c4401f81a6357400f932b15ca35de17e82a92aad15a60f2943a820b034c2c2801f020a3b94341856915bb18245808dc51b7a4adc17e82a91276293caa78c19044e45b22b4c5851aba141c27f932b1aa9137e14b8802803f034c77284df0b6a357400f8569098e16222b4c01f09be16d46ae80d31dca15a42c4d32b271d15a606981051dca141c27f8d7701aa199492393c10b56207431c81c1063e120c1c985890ad22b746a8401f81a63b9426f85b5003e33ac4c9495f8bd23d0a26fcd5d003e161426f902f200d137e2c280d31dca007c6ae8e6b0cce137c0f081c112be1a2c2d5881d01aa493c711949092bf274c4af890f0492252226fcd5d01a6041400f85851dca39ac80384df205f131c69e85012656366226fc6670d16207440d87fb23ca40bc6e28dbd26624dec1fd84df1ac140be345881d063e035428384ff24a618e424183930b1215a4807cadd1aa9401e4cb8f9d8a0e2612735cdb71c8e271406a8665098e49546234d61939e36624afd04b12bd35760698ee5124233662da89b59cd63572490c5850ca326d42818d60899b403c6d284cd132d04162b385e123fe20ac66c93a92956291200fc10501a6197c00f81e703b21942034c5b9164a36dc7238c4709863bf200fc307003e01b47ce401f9242034c2c4801f01a6197c0828651060e01a47cec1ff043d3b9634182031f05395e0f381d90051380e285900695bb10544e740c1818237da2e6c5e928150d8e56e8db686bb0d741b1458581a617942c285cd1acf1134360920a99ab0cd470145858b9a034c2f28a59004a16148d08d66947701b418382228b0b034c2e68a3b0bca296400e8cd51cae161470780bd010a52522c2ce5701a617942e68a591f3a161477294c923ee14aca474ee581a617342f28e5994b200946b34e5781a617342f28a59004a33646b3d4db1a65336632f86970ace529a66ac0d30b9a17944b8ca5900da0c1c08080dd028d16169f883f5042a17942c293f107ea19244b84a3b86060d3472c49a39e5a2f242c248d581ba52ca2e6c0d307f31a1c06c43f385323f2c2f383370d2e1a6420b94848493491c413871d103a1dfc19e8efd22ce29d2069c249231a335466c80d329260fcc339839d187209248c69493181e3b9466a83f91b5617346d685df0c0618922e6c5f9143a47a21fcd18d04921b0466a83f92b72491c40e87fb0a0e359c51d8d690bf215642e6822718050fe667d850715d241c4601439da05e54746c340d38492463466c844d181e1b0466a85b129260fcc1fc80d305fa0aa44a195b903820e7445fcdbb0ef3141c6bb439d919e0e7460b8aff24ca28021ced2470a0e207445f8d45147a35c460287ed0e7e1dfc7558aff1402395c113839d0a321de412240d399aa16c466c8249231a524c1f988cf07f219cc0698dbb1392235459440d38b62233c0698aea919f268c6c484bb1325034e2d888c12182233c6c4899301a6305a860c5b111aa33ae283898087f333542d88ee51912141c63b43f3a926113460786c12a3e1524291920b05261a7435585df03fe18a4860827702b60fcc1fc82fd29c1268e26384ad1345336694b92d90b7233ac2dc8cd8a5b3335494b92d19b564b262838d6698c732cc2dc8c62a52f16fc66a85b1244b33b48f9c50719b546368c693a5231a33542d88d5ca3a316fc94b518d979633542d88e6a95d72bac2838afc9cd7140c73550c1a44a529a7f5c9b1097e26427dcc50318293e9e968857e9abb35742838da09dcb0d3477243f3a7da05d4a07803f07e53b9612483031cb30cc45ab4e33833a0dea713c5b91c61386e72980852319380636188170c4d374617382f487f337dc3b983f89a9f18148e94d178d564302173c2a905ce042c05e82ca9a1b1b04a4483569273130c49c4d059cb20d5a4a7cc5b0b7e321a4a2c95b0b7e253a49ec93d0b7e251266fcaa50b7e2aba66ac2490c0a4b6248cc919122e12ec57a4919895a131c48c4cafa6ce2c121e0c71d078130e69468db2981f0a64abf49ab935612b425d899a97e336442838d4a92ab11344aa4ad595aa16fc58a4ad395a616fc5834b8f95a216fc57d4b1995be16fc5914ad799ea16fc6d94977938216fc4bb429f8ec20a1a124c687053e092456b80ff163216c42dd8db70b7616c478989c51c8e131c33288d528f254f415482fd066a3a344a191d11f721f5c87384ff139e380258cc29f15ae16c42dd8e1b0d0e141490d4add8a06386a56bc68704920a7c2df8da90b76303c823897319e2199434384c711aa3b9456e49b59b4a141469e42498d0e092414f85bb12db16c46db847b8a0e4862124c47b0606201c124447b84920a7c2dd85bf08f633fc7d389a712da131c6c647c18f821aca4b6c5bb134e3b94584947d1b1a235606a84b38d1616ac929881d0afa18e47f5447b896611ec14f8ee50b76234e58086698a0e2bba23dc47b053d034e25d80d315fd11ee2dd94870b7611ec4af8c8d0a23116c06a86691fc2207418f851088f716ec4b6847b18322bfc6e2447b8b7625b446a88d3132e371460c80d3831e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e444e9c01f0b0b141c5bf454b866e007c3438317052e353c2a58b1b1a06170474243a7803e0e9c2c289d315ae25dc26389711a36170471d8a731c6e2ef4621822714760c344d7826f22d5274e2c2891d0b0a0e9c24289710b1e274c443893d861a0a74100946e910f007c4ff8887145a27dc297893d25f20d0a49ecbdf127a227444d91e725ea47e475a488796b624c4444888717222d0c500889f15fe47e48f449d3803e1a1c12385c11a2a2ee45378c3f23c248bc1ee4585874e007c34382470b7e17044e98bbd1c6e36cc5398c431c76130c11389210b0a28eeaad8cba93a7007c34383a7048e17042df831313a60f7c2618b911b5e305449083450752464a4e9c01f0d0e0e9c12385c10b7e0c4c4e9834f124236bc28188071c2524861a7832d1e4e24824e9c01f0d0e091c2df89d313fe0c4c8cc4a2d803e1a1c12385bf182a4be44a749f7a69a4be49cf8c3293a7007c34382470b8216fc4d795a10ad736bc2818e12874f0e9c56b8b190ad61a242618d1b1a524d84518456b96324a3400f85bf2b550e9e1d3856b123b25c44b990488ad70e9c2b58971123a4db45c7491d803e25c4923881b0eea0ce475a850b23d217b433f891d27b20a840f88eef0b4a03b4904498593ce0f7466f43a78ad6007c34383a712e2091c00f85c1098636bc6d3834e874f15ac00f8687130a0e9c58d4985803e0d3a1d3c5c112e20e9c6d38b1e874f17044b8811306721994242801f0d0e369c68a8bb91b5e0a841d34971803e1a1c2df82468ad7007c343856b163522e634382468ad715ac242858f003e16fc4b9924712e2206c8f288b9171e246c54b887710ea2b148f392f524ce4e7c8fc48b9803e121448e86650542494c923881b0eea2074927801f13fe3ad477788b90512035497a894e92e7133c261899092e3007c2df85c10cca25c4212cb1f177236bc21289bc92e30a7449289218c0a2b3a48ed247103a493c46ac9311722173e06a93028ad7007c34385cf163619fc00f85bf0b82130c1ef83eb09922e446d78d9f0b0a253c1d48d370682464c81981390a0215ac6ca45cf803e1a1c58d84850b7e044c2c7801f248e207440d924f0efe1dd4339858513fe3ad445888b90b9e337a45cd30727b20a849818f7b1dde1d140c4920d29dd22c65a18b5b152e1a4e12489f68ce717042df801f0d0e34545dc8a6f07ba30fa2e7d2f915891616349829d0c0a345a212c2a11e090e9e9298eef23d23ad40c4850309fe17ec7f64307988e16e45fa42ff8b7216d451642f3866e3e620cad03d12e50416949817681c728842dc8a4c81a7336432840cb819616d49e540cb95b616e45924069829a546200fc58501a6007c03491ff03ca032c58085b5020a2bf2065c0d300d247fc0f2801f01c616d4082936880d3007c06981950b6a01a46bb80ca80d3034c6bb801f032a16d40828b2900d2131c1798ac7258a2ac2179c1950b6a007c082850320962c5a0cac01f0b0a034c0718b0105fa0aa40f2950d2a162b72071c0d31aee0bfa065d35515f901a600f858501a6041403480e30b6a2bf4065899281c72c04065899680d30414069801f00d216d40718d771239038e06980cb003e041403485b526d101a62c2900701a6161400f810501c616e40ca82f30b0a034c00f83a70cd20c1c0f2806885e7034c17982ff803e161433442f383ca0bfc62880df1669065656d80cb12e5038e59289c501970bf40f282ff00d3314445880df1791007e00f858501a601a42da80cb0226038c8ff81c1020a19cc46784251b763bf4a4840e38196044c03485b5003e16140828673119e1a2c40d91e501c636d46dd8d890be239b467483391b4252442da92c521f23222080c2272a323d342e740e38ce641c42838c048197032c03485c10b6a034c07185e126aa264c4b88cec81c7032c03485c10b6a007c06981050ce636d44c98dbb19da0c1c07185e903b60784a878a59290628ec324810104f60a5c1798c8906723e3473640e3819601a42da810513261704676806d060e36ec6da85f10b0a18240698a4d01c60e9c69c85051b4222e4644827f230606542c18255043e44f4855826d047a45b20cac30714b20404134819481c716d44c985c10e4e33b2065c06911aa041406985e1275216d40718a59290613fc28389810196354246ac0690b6a04143bc80690b6a04142c28609003e23542568507130235c418385f1235923562da85ab8a0e3512071c5b50b8247ca065c10101ba032a034c01f0b0a034ca3e80e323fe070403484251b8a363425d8efd1831109606a84c70b5501a606980e30bc2161408280691b6e265c2dc830719e22964036810127c21942034c0d301c6178400f8585124201a425684c319fe269c46a8a5880d32484071858500d216e421280d30bc216144e98a590a0e261446ac06d033e23524e9c0d323fe07042c28efd17e901a649080e3020a034c8ff81c10bc2007c2c2947d056a271418385ab019a067c034814502022962034c58500d2347a071c9d30b0a0414071801f1b8a36f495b8d8d19d212ec6d291e9067243e4646833d1831274e071801f0b0a51f40a444258a0e35fa0a4d0711ec1038e2c281050c12007c0698921029236dc6e28dbd132e4adc2dc830719e201b469e819f11aa052c52c80e30d4617a42a680850a1642ac212938682931614304947d1926) (ReplayFast.packedGroup 6 0x246c63240e381ce007c2e085b912721a2426184cf15fa038c60b8b931b6e36d44c9853d1b4e322249cc9390b72039c57549398b7217041fc80e7147e19ac49c830714ee38fc48d8cbf03420cc40344939947e1a1c49c80d90b7216fc0738a6b1c5630ec48d8c62947f16e4073801f14032e4c42fc507170114f611382a123ba0cec55987810efe09f491387470f1e06e4a5b82df06ae11f429e885e87f30fe4658498599da16d467843f981ce26142dc85c101ce0fe41b149858b7216fc6d5850323a101a692a868b019a20740b8877f00d125c60f28c26928b0f4c81a493d942a32d41ee8bde913f2d6c5d68bbd1262227c5a14939853a221e335868b10361dd4492833927b207c498393ab0382033410e929306dd19ce7dc8c32854f199435940e781ce07e4153801f0ce6221c5b48cef144233c449c8c5b04fe554c5f64939910e28041538673110e007c5b48ad11272070499f924f0f1e5724443867315a2007c5b4893903824cfc3b492c7260e0cc44b881a1100e0c5c87849398ce6221c00f8b69054e33c43358cef01ce4fdc49c8c5b19ea57241a089849273487c6588807127a0c5c6fb488781ce19cc15385c1110e079400f8b971b7a293c6138997099e251449c8c8c928b0c344038650910f039c15386730b82007c5cb8dbd110e32344a284b71b1a28ee33f9130928b293c49cc91b1831221e15386730b822c0400f8b970cd6039c44381c1267e1c5c413894512724c1a4a2ce511b49221e5808b97054219ac9fb8651110e24e62678807062e265a443d253019a24f2339c0e7128a0794443867301ce007c65889390a0e316450f8cdd16ce246c5f54a01996225961868806928b0a9c00f8673110e2514344896515da276c55d8a8d15b609fc56f89d3868251744c2cf891cd925964a28689054e19cc443801f0a0e11f4a278b6705420aec3b491e518b2337467183411cd924e628384c7095a4fdc7df86a31272334c4b292fb12ef1aac0cf9476928b221c4948673110e141c4a2866b260e1a2c40e88270efe1c7450f8c59140e2faa4a2c01f16cd221e26188868ce7251433949718d0e33f49ef94b907ba2fda4a2c4ad0986141c658893916da334a49ed2f706dd24862838b848ce70a9c443801f0ce6141c66e8ce316ce17c48f4834517d5221e15385c1003e19cea3d868b0a0e20745c28d7f147e35e43bf83dd18110d0e3b4877524410a9e1fc80e781ce007c34382a7163616fc2e083431c76376c6d78bb911e623c43398237110e32dc46ac3410a963ad2443cbb9065e0a5c2818e130d8a56b458f82d718ba26f2339c01f0d0e0a9c58d80e706862e8400f8687163617042df8e3b0d1620743bf8672854f007c07382a7068622e2259c341253d0d0e2df84b70986361a153c9710686179c073801f1a9e12cc5c88ad71b0e253c14c834123ce0a9c2f686cf1b3d12ce4b8928d01ce0d0c4b88d4f13a6179c11b860b003e2e8414c868b10364794281850718ea479c93385ed0c4e1b0447688eb0a950bee22d82fa868725c42c788d50686007c50089ff123a221c25982a71d6a142c97c88d1031a12f461944b3928a106c5ef434392e20d0c46a801f062612ca3c5c3130cc2506c19a80e50ca61e2a46ac343127a0d0c00f8921135d12ce1a789ff23310d0e4b88343003e12cc46a891d997638dc5398c431237089caad48d5803e039c5d083430d16206c3ba881d0efe25c425989ff23d217b446a898515d923569ec88b183e2169a259c8b117790d0e4b880e71b4e0d0a1d3c58517210d0e1d3801f248e207492784b311aa0d0c283957a91ab26446c3841b182912ce46a8a96874f007c6ef8ad7163225dc16b8bbc8687007c5d08e890d162074927930315a62a5c66f841b1235039e1d383370686039c00f868712e22c6c2e08973098612cc6d740e786860e9c19b80e7147607744b88d1b0b8238ec2f3891c9477007c3438b1b12e20d0c1d3801f0b8228ec5dc81dd23c2206c3ba801f177219942c78c3f054a0d148f482dd0bda07c49c4921d25f232da51dc0e706860e9c19b85e703ba247614c90c504c63de4136821c8d9f1b0431340e7874e0cdc1a181dd06260b4416480e7296a080496f454ba3c2209c38e91e7087e4bd4a2e817f0d9d12ce0ee8313218a50c4164434389660d0c56b8b1912ee152c00f84251779152e00f85bf16ea109633582a11e0d0d0e259891d0cca12cc1d3801f0d0e25c41a18b1b0b8210921a1c54b0686491c40e924f10361dd44c88afb1a9e13244a743438a960a642f3860b1a9e0d0c56291e70bda189c360939f15a90d0e92388270e3a206c3ba91e5103a493c11b84850686499ca198ab08a97007c3328a9712622e448388b42899348d4a74811525e912ce1d3868709922b5c58c84b327be130c82385e7053228ea259d28d003e16fc6948b750aae19ac2598479090113261d3801f0d0e152c4b884c9163617042618dae899325c42f382992b66130c2648d9f14771b0430286268a97044c1d38237090a007c34389710a962804923881d1036209c92791e50eea1c7451d8b1b0b822b7465b4a3b92e20e9c5009247104e1c7440d877523ca20749278113046e12143058a3b15bb499c558d1e7087e4bd4a2e817f014e0a1c3b092bd156221dc43a9272956348d4a7794e894770e9c4b8854b145b0d0c6434a01803e)) (q (ReplayFast.packedGroup 6 0x2d9456d8b6f098e36f469e8c8d1b6e37141a093950a020fec6b04b6f86b2401a5b2c359003e51ec345881b23ca2d945cb8dbd191a36dc6e28341256e3b1a5b2c4ff0a0e403a5aec01f06b251ec55a868b103a206c18f877516322e5c4cb8c8d1b1a48e460c4ad38cae0aac1568f2d282d26a6703925f135203a45694b198906141c22d8d46962f32dc2d88cbe95ff376c2d88de295f354fc4de4adb972e131c49a4ad78aca0c4c4cf94172a1a2b4e1d294b495a30d8c648499f83ce267a560c2a10be2274c96d89b704f620d40e0821d0e8e416a418c4690a464b52243c34115821234243883095833b842448ef0956b521c6c684c7134d2ac600f8bb90b622f0253dc6c5141e4b542a1944106ed0cbe197829718b929ae2f88e30941f192c32a93ce93ef0a845a449b3938224c41a0895a8ce72cc448f8b09156a106c54e454fa206047c8164379803e2e5c2dd8b9086b3066c53589b30ce60d6419b85e70196007c14c8c0f03ba283c86286290a9e0de411285ed27aa1a2c40e88270efe1fec38e89f715a629ec2d894251c8529ee6219329197529ae065844d0ce60d640cd85e70532077498e8a0f218a153c13689030436087418683ed003e09b406583c304e20d3c9c889ff127b16c44f7467386b2066c862866784da12fe13885a686b3066c19b80cb003e1a1c1ac82990bce0784948925914f609b44d983ed04390de6919890286b3066c0658c0f003e12fc8e995c50cce240c9ea82710d160de440e81c1249e0d6428194af0ce63bf449c435986b2388c49e4667897e353c0cd44bf8336283c0658c0f05320cdc2f3801f0d0e45c453d81c103aa199c481806d15ce12fc4da8d330a7a4cfc2d890730ed22f845e584f523ca518c70b44bf94d616c458a84bf15f5199e0cd8687003e032c2f38337053245c453d81c1181e24e400f8add14fa1c5c413868b0cd6199c5da4a7d9c464cfc5a14a7baa0609b412e4a3f83ea4662507c337010629f24fbcadb23d127be4f78a0e927b2c542d88b16923b2bb45608aab13c23f9c549491ba70a4e3245dcc150a0e300a1accc330b6230d20cdc19b0bca032c6b383588a9f079494c43598336179472c80ca833745c4065835903362ac4a498ad6833745c41ac80cb15f2066c569801f123a16c453d8e431986246c625419b8d8211340d0829d03360f0613b862886b345c40658aff13ee11343608a3f06b2152465e818d0a16007c3438adb251e20cc41d877f0e3a0f042a785b11e4a24f22a7cf2512b90f06497835711750d664fb80cb089a28fc3609171003e2b6c1e0924723d23ad440e88270bda142c3bf871d0c52153c13d818d06b20d8c49e85b1032b141c0ca43c1a2e2007c92391e9104e17b41e08b5e947f1b0491549f795fe007c8b893d512062b4456d8a3f248e47a440e881b0efe1dd458c893d13ee16542fc92af187927de4fb8daa963345c456ec5b1136928fe00f889f147e16c45ae904d16892b468b88aff1206182c065829d15ba0c344d78a3d04de4a4c13b862907da3bec8549181233a00dc7494a3f803e2b42481c9030b6228fa56ecb1915ba0d143394b19803e14f2339c9b50b6219ca57fc0cb29262be68b889b50b623d22573d3c307e92b7600f93d5248e47a440d853d136a24e43ba932095b7007c4ff85b113dd2b5e4e485b115ab36cc26389c0939336ec26389c892bb3224263895c95a7007c5de85b117892b465d785b117592ac655885b11b6612fc70b4ab19b7612fc70f4a6ba6c62bf248ec91d177928fe8758fea947b0a74110827504e63802515c5e50cbe3f0a49ccaf915cd24a64c28929127228ac2838a531b823f9c60e4a2b9312352c91c8c0c930b2e242838b9a92732d9464d8be91d06258a494d56d0a0e2e2463f833b181914f6a268b7c899f14f40f181d7099d129e234948f094d23e61898dce91ab0cd46138689059e03a4714905e8d131964156947e8a7b0cd44a182d101d252d2267c335297652d4165436386c6284a1fcd0a722d10d8e5eb83dd19150afe5ea83dd18f1091e2268d0c81cf19fc7c140cb81ce032c123898523e616d4a27424781ce032c2e085b91ae6141c6db40cb857e032c00f8687060e091a15fc0cb057e0c1e2f281e52532425c32b81ec857f039c2dc85bf25a106566b88b81147a31dc48d8c048197039c00f868701960c1c1b18b1b1272078415f827b052e06542da8d2518ce34b495c93b8832b039c49c866b1a3e34740ca8c64857f0cdc2f482be86c7133c183c0cb046e039c00f85bf0b8216e446083071c5a2f046db88f90cbe17a4a8784c30c9e0d8c2c48cbf11aa391a183c0cb01ce1a1c18380d90b7216fc07392c8860f0cdc2f385b90b7e36ac14c81e1057f098c04182be832b274c69140e3872a5502065c3f901c6032c0ca82ff92522b420cac68901ce1a1c2678939060e2614263819518be28ac2da82ff1a4a14f46334a2b9a3a28ac29e8c64899f007c3438a3e8197038c00f8687048e039c2678aed01962b644ed8a8d154a089c2ac891b0bca0a9455d8e0b0bda162c1a28ade899f038c1fc80e714d6261407389390cd60c1c55884cf275611e42da84810ab23492558c0e7127219ac0d08331156216d417f80691a492ac668e8069145529ae00f868701c628fe06c8246860f0c1c2da8bf29273007c5b785b516e1133e68e8a2b17e6) (q (ReplayFast.packedGroup 6 0x18c2dd80cf284219ac27f8503162a23ac4768e11260e3f24345803908f2034440e84810efe15842af801b0d920ec439c81cf1866349ca8c88010306054a067c2bf01be19ac03185bb0196033c0368c5f032a2bec6d681a9990e2b046d941958b76141c6b48c5f0b76076a067c2bf01be19ac03185b50b760d64345881b059a106c4668afb1322232c6d682a1260e3f2401c80cf0352361c2e1819483531dd407982e103521ca43a086cd0abe118436a441b80c616ec06f850712fe141c03180df0b76109457442cdaa7636ac21289ba857f0afc06f80630b7650842dd85070a06356a15fc14901960afc16680df0cd6018c2dd8359003e0e7433f84a706c636b46d993ff104a235464381dd13a609fc525436389fe131c4d642bf80c6037c2dd82bf1b5a141c6b442bf8b760d6441282bf032b321c0ca8db2857f16ec1ac882503b7141c63a8d6f032b17c48f3414981be018c2da85bb1b56263c06fc0cb032a0d640a4868701be076c51d880c81bf037c0658195029224e40fc899f0cd61a2c7e49307103a03340e0877f1f7e1aac9f6814d057e140c2838d5f1472546460042bf857e0ca669d8da2857f0afc28281032a322fea15fca492a32304a0edc4552465039e56981e51f7e1aac167869d133e159432f80e703fa33420cac35901a6052606580df032a28ec0fc8063003e076c0cf8c5f0266033406e8a590d46153428588af029a14b426d82bf065205243b491e5258e106c25f926706c512fe6e08c1d19223f9c529441b8a0e12b46a58c6f1ece2ff2194caed2a024efc419877f123a4cbc2568aa8857f19ac7e4868b15da206c8f293bf195d076e06580df032a28ec4cf81f90cbe19ac0318687057e076c48483290a0226744d5841b12c209fc4e98d8a88371a6419881a10b1202141488201115e0dbc3d0821d02b21dca194c979097634c20edc0cb032a28ec15f8329133e07e498381c11f7e106c33580630d16206c3ba881d0efe007c0ed441b9f9203341b78255110d0afe1948195147607e433580630a0e1094081897b130612b44c4868b0be220748f386e90efe566c15f43298196037c0ca8a3b133e07e43358aed12321a2c40e881b0efe1f1c1948af5122e2c1420d8aa88653141c57289dd122a2b8c079845b092e142ca478a5901d61aac9f68aa7029a0a9419441958196037c33580630b6a065462f806d15d612fc0a5938f095636745608d52897f018c2da80df01962bac150801f033e04cc06680dd05763f2452c87690d4647942a6850b097e36d49df8dba897f141c2568d44832b037c03185b5003e2bac0ca8db5271e12fca7f852329e2127a25fc9930542230433588cf260e3f243458039103a206c3ba885d1b12033c07982e103521ca43a086cd0abe118440941958a0e10944c041498542159415d933f019a07049fb8fbf2a0e25da06fc0cb03ca2b4c19a82cf01c207b459a8f2d1792052492f80df032a07f40f4c4bf037d076e56889290682342a0cac66b00c616d40ca895d1392076c6da94551499076e2638cea832b19ac03185b5003e1a2c413871d032a322452695c71b7505260ed87511e5a07a2031c14906b2007c0318b97003e0d6403189208cd324845cb44879e52283c9e78f01224e49dc67b414b95ce273a031c0630296032c1ac806d15ce273c7aa42cd833e23e20a5c01f06b20b340a5891f28f6032c03188d3054219a46de8c8d1b1a36bc2ab8935090e371249ac19f28f64eac9a780cd149e4a1474791148cd30d6400f947b02960b344698e6b05421a2c9d59307103a11e428388130af635aa0a5c0630196007c1ac82cd28f6234c1508133019a3f2415d876923ca1dd47358668826701b40cf928502963a3c09986ab14b20074a03491f98be018a334cd8d1b8a1a7c1a28c18859b032c031801f01ca067c19a81711d1e3caa06fc1e515a60c4c16682c901be357217dce3b0b62391a031c14900c60d6400f82fb1b5e16c46db86690cfe129ca30466986b20bec6c68063132e19a41bc45c38d8a0cc4915829114f50bee17d806306b2007c34384ff0a0e48646aa85118cfe129e29184a685f7018c1ac801f156a26a42888935139626f44d382fb123d14464d4835900c6170c55a801f153a2ee42888b9c8b8726a41ac85c295b710fca1b49a986b2018c55a882515b626a47ce4adb86b2007c49049a986b21a1c8f0881b0eea141c6a38c7b2472485a4c7c3590d0e11ea412c335061a068440184cf052e009401085eb010a263c92e817280c70d64031865082930d64328406380c628ec0a4435d82b253fa031c063003e05241ac860906ba1a1c18e8825172e36f46468dc506824adc1a7919a904b018c00f814906b218241ae8687063a401c1ac8609003e131c8d68825084a2482412d27515d90d7632f86c50662068499188070a460a44492836106ba3e64457870782b6007405f808506dd05261ac8063003e51ec0a48b97132e3634334cdc5083630620a4c3591f3a0d6400f85c302922a722e1c4250cd1018e00f835928f615e406583c3066a079456981ed059e03340708b3517920e4c796950f1352163c0fe85c301ce06fc3838ab5044a1bd4345881d104a1cfc18f872516322e5c4cb8d8d149e03cc095812901424b94031802f048926a60658ad303da079419a82cf01c22cd41d28393019a26a41ac801f16ba) (ReplayFast.packedGroup 6 0x9dc4b24a378c0e28da533c7bf27f9293e10093ea947708648d54a39938e36e42608e1c942f38944e849af9d5e371a4d3c39b1b8514362dd85b525fd11ae9bf8dc284e74f543454105861a041414e89af04e6086a10ccdcd1a264f9c2868df2820b0a44186832d05a23c6432c81050436086413981550a56057427b4219861a0a4410d826d00ce3c643268edb020a08640358ad3055a4c5c139846b04ea205c4d649878a0e36fa235c80d0c12149c235481988aa0fba235c01b1f2a537c6e691da84330c3414882228223261c2838998820b0c34a5686e51e31031675e806f00820b42033c30d00ce0cb4062819d01ca4c7408240c5899e00840378067861a201c0888f3d018a0c1403340c582220c3415480c50d06198410c8137099e46942358f6d02ba13ec69942198222532c08880c5295a041c18280fe82230c3440380c5061a044432994191dbe019a088cf1d0222031410c819d0dca497a10cc30d02220a4410c8154861f02140bb421984e60862088c30d065a206408886c3061d044640c830d065a04440ce80e5234e0dec954913482230c340628edf0996044240cc29d10320cb418682cb01d203840628661099e332476f80fe903320644d34a0faaa2440a4c7cbad186638445338f111c2d206616282ad018a0cb40f1898f033a20640bb49a7861a250c19680c5234e0b44070898f8c9a1964a3f41498cfe0522379c4231f3d0a2e97286f30eca0a2a292c9250a4a09dc98f40678996019a4bacc111fb23f72222c6970ada0dd2088c44f075204421bad165199200a2088c375142d0316222830d018a0cb409b82d10596084c156897506f644d408881451ef125d60ce8ebc888b031407280e900dd03164c780c50752079406283a9243e28ec4b48a0f295a47fc086830d100e269c00d844f0889031619680c50ad203144158a3b12d2283c18688070352113c1ba801b088b25d46808b73088a445a062c0c50d8a4a0451c4a3b81ca404250bc8b9142d25968828b990a062eca062c965018a25a451cca0f089e0dd450b801f1171285e227900a86eb0dd41ed83e3208511166958ce1088a343a507c98f01b20ea418686c3018a263c4b480d91822548458d40c5833a039406241e98ae207a24e1c9c3204505061018140940309bc12d49df8c960e424b3d4bf12cd274e8aa811f21e927264e485950b2e468a4e4d14f0b2645624e1d14f07a2454a4d6c4030bad0c4619683110d7e0dea1bad1cb07d240ea187c37304ee2b3a062c30f065a03141ba49aba266423c11e9142935336fc1ca8d7a934f113c7e34141865a0aa434082f105521a046e840c5859603140a0499f805a00ac001499d8cae0e424cbcd8f01e62e624c7c3110d5d260660a8227149525fe1138a5092ef270c5df80f31bc125766d684a91bb124d649a84a90b5e378249ac5af1b691d467ca8750925338842818dbc923f19e418a8690923b1a647cc49198a0e284a484d3311c064dea47cc1c1048923565bd9392919f113460348cb868a4a72443cdb3095a377a42ac507147120de0528060904b14145fd4823a6da2bea19fc50713bd03d619f80f505bd1f6e278852c8fa753ec642850718e51eae34f892c8ddf1a6437743298652141c2818d5e8f170a24a7447518c1246b2372c64d0d111b26283898283db17a40f685868d3f141c49545c39316141c4bd45ad8a0e24520f6c65703da4a622b0cc8d0a0e31ea2afc66119a91446640850718dd13b63a881ea85eb026417a44bf9e7a1e2a253c6bf1749121e01294da85d701cc27640c585d60312240c5ef106d106e337869e876302e437243a5804a439a1b1c33719f10d6e04e87d286b310f43d5431f8cee473a17ac03710a90b9e0c287da85c30f5c86342cd824a3aa213cc33504f106660538198857f233c9f941db824a3a820d4c35b021a0ab46264195a9ee0e420a5d41f0a0e2dfc6a180f312fd052689385ac820f0aa434082fd04060bd43308107174e511a099c1e3009e0b42080c2a90d020bf410182f105ea0cd417340df84fe29d2067c3451d05032e62385b1187d01a6a4c8e6c80c726c465592391865006e00f80630b6a006c50080cb01be04040678a3b003e2b5c0cf801b03f2317c09980dd14b21a8c355854d0a1622bc0a68ba1130a05242838b7917062a3c4f88b39095a01a20a4ca911676285c5a9410180c616d400d801f1402052c00f80cf0292006c51d81010a0e2a3c4958b7901aa4f1459c410180c6006c067801f0292052c51d81f917162e545488b7713e63f84280881d10362e343bf87fb23ca26142f893bf0a16040459d414b8036033c00f8687147624ba0a4c01f0036018c2da8a01003e032c031801b019e0524a88856503ca2b4c07394171f7e497c1c983a50d560b3c06694bb03fa06fc5d08985044a1a2c40e8823063e1fec371814b0a0e120c22d8b7882972e545bb89f316a617c4617827f29a5052634380e7125d037e00f801b0a79033e00d80630b760d6400f858506f1006e06f80630b763d2415f80df0cd6018c2dd80cb019e2bec6d6801b00da317c0d4401b81be018c2dd80cf0b6a36ac00d801f073a19fc253938c819f006c15f80df0cd6018c2da85bb06b2032c256814b029201b462f80cf1bb22c1c64b8ac11bbd052e00f839d059a14441b140cf80da067c33f83f50296121a00dc2bf01be)))) (q (q (ReplayFast.packedGroup 6 0x74c0a481e5004e08d41a7819b07231944186c5af136908662ca859322b5074e2b789df0b4504b6082834f039a01fc0a4801b018a08641c5830d072204b44b8906d1f2a074a1c8c3a904310c360828661257e5554a8686c71cee507210cc1cd018a04141a6894303ca0c3410c432d8c9619241c84219889e0d3c196821919610cb61968ed0861b15bc95f830c869b19644ce41d3899647120e6c42d069900160e6800503a5066e0cd856a869b0e1c2278b15196105260108025004e0314082857316ca175435185e3010a1574a63852b1dc6008406280250ae62d942ea85e30bde09b40138105010a1574a63852b029211541328c2b069e0c34919834d129a240c3088a168abb056ca5294f902e5086651c91af07b646d2099cac10a0e13fc6388bff067a3562062c219018a04cc347864b0cf634cc29584f489f327fc56089ef167a116c2aa8fa709050bee326942c82670314096821905f604cc1d6838b09f2182490086a3148913e633c855c85f712c44a182cb03c6038427c82fb0c961a4435185d384ea16a4522860889f3449c20186088963196432b82fa818b08640628e7912e2196432b84b100da56f2258c3a905f50c3622783a916f10bee1c884ce818b03140ee826b04ea086a062c10504320c3406284b100d613e42e981e5075a0bec5b84103869e040c8c290af047645ba2e9c4b1020a0c341a7821900fe031427c83ed2526198430e85d289f30414186834f043201fc06286610c2e0fba17dc57305f506562b7819489630414186834f043201fc06286610c2e0fda062c4cb01b213e41d480c512e90c3610c84b12b7a01ac949881907da09ac2e981e504120eb41a6880d25be0c321a6c105069e0d3449e861ba37a46fc54090ae869b04141a792df021e0d322e9c10505a20b2407086590c9a51fc4068103043609b48464103869e27b48de91bf215e108408144b1820a132c22784f9018a3f1a186c90328050866267802500420c3473c931d01ca1934258868f0d96086430444b1861a25c4267838716f21c9c228430d899e0e1c2e98105069e198430d894303ca2b9c344810f16f61ebc135845504ea06941f784b116de0c325bdc68516f22dc43008819089d2dde5608d410a7a140c1a08bdc967b2cf4ab546898cc2174c267861b0d122dda5bcc3ef162a2c6a5bbcb6516e3006ca014ae78042009c316957725991a261c392d715cd186e33086530d122dc422a86178c2e186a5b8c4cf070e0fba344c4cf0c9a1a241c38105096213e45b7c451162913e61a784f896cb103c6994b558ce21acc8fa8834967b2d541a28b3d17b12d766918d2f0b62346a5a7cdc52556370259ac5a704d6088258cc5b90b7e36aa58ad1c72106472c1e791c895cf19eca2d4ae5881e0e42553cdc30be2371a1cacaa7072a36c256bd13f0afa46ca569c6010c492b466208e39197238f464e8e2e959f54946e14ac1aada528419e83411675088e1118267043d26a600d8f951c92330496d8bc2930346cc8b789a9154e26041cac395073235b2553c397073234fa547c9d11a9a271a011c023021907ee8c2915d237e07ec8db469b8c121a6a0a0c14129bd153e2a7919894f727344a589d112223a1c4ea4a6b8b5e274251dd12f023a440a49ec9ff127a41b251cc3cf079246c251bcbcd01e637ba4b2c52d0a9917268de916f0b92471234dcf952335149e35e905689f33b448cc432d93de16cc4ff4311a322180489d430da20a49fc5a742fb8bbe180c2ea419d9c7a17c471a414185f616d42dd8e30826f181c2d34105820a019c186819d1b9d04161868807065a0c3408281dd02820b2c32686571db604dc3619569062104de033830d065a050416582ad020a07740f194b50cb204dc29581a909ea10b61c3881886bf11541fb434da20a14f210cc40f035107fe32b864d279d04de196830d02820b2c09b86e48353056c9f6419b9796263a0a0c32d061a066c0a0834d16ad0506070819b060a04140f181e503ba075c186866103520504406801f19ca07fc1378219273a13e4839842d087218247ca85eb02c645ec1af909c89f320342938a3a83ff0c3407081ff29c110b613b94e68353066c1a681a886f7007ca0142198d2e024e7ca80928353066c34180e1020a0b14196830d05e2081410483730d36075c03386611d3a0fd20cdc105058a07740eb832d061a0d4433081a90d860a745f18b5702ce0deca5d815d04de45c42958a6d04ee4ccc73e880d0d0a18b427c842d033608621bdc32d03521b0c08281dd0cc24d7453683118336500a0d4c37b020a075ca5d81a905220b140f186611a661a64839843902ba0c4429586850c5a13d2216d18f23ae42fc8ed842d22f117be2b985dc86f704140f181dd03ae38a4a5d806701c206a414881e5065a0c3469981090bde39f4a75947f093e198c285837b203a18247ca823512ca28e42d78e15137e13046d8496589b612141e191d522f6530435888330ff625948ec8f9f0a0a358a4b2c3fb1ac61f5c28294711ad91f5e4c38d7a8bdf34cc08281d729760a44196830d29d6006c1bdc40f148a3bac351815d06f5167e2f78a6a835304140f180e10fae293c148830d035211bc21c815d288205520d4c067061a3974330810503c60b1407087d7149e20340d491270522149c51b801b203a08647fb918f14ce183c32591db0b3e) (q (ReplayFast.packedGroup 6 0x36c42838d6c821b04340ee8333059e03a40e6814b075a0e241c3866709f6058c1468f1e829704340ee8333059e055c011831528a604140a581a90626006c836834f07ea083c0f485a7297617b40ca86b307f620cc41a87fb0e8e078c56b9471125e27346f58e83189d078e62089bf17763a0c6ee41cd80460c540d4842c82af043419981dd03fe0734167410d820a06a400d814b00460c54189810d069e41b40f18157020a0c5418983c30b1e0b1c10a8211040e24cc0fd41fd8036331c5b18a1b07ba2f9a0fdc1fd0469078e0828023062a06a400d906d021a08541a784e703360b0410381e303ae07040ce81fb029507f6a408961040209fc16190d883f719849f583750b4e11b42a985ed25aa0fd428583930d6e4bf42bf41cd81d207320cdc01b150e315c7278ccf17a25304aae410d866a041401183150352006c836834f02960c4c0cd81fd0416083c13682ab059e0ab4372810d02ae07eca4089610402402413f82c3824a40a2155c4e7066a198407082c3021a055c0fd83f7101a0aac2f591fc833704140118313062a0cd40d4801b20da0d3c0ce9203059e03a407093eb021a055c2ae821d033652044978961040209fc1aa9139228e43fc38e857b05aa0b644cb84730c75055e0ab856b28a62752161c67f20be0fd40278e2883372b5c8849185094a533c0cd41fba98a27f4884419d803606740fd8e3914e22eec71e8cb9286a4b6a155c2ab024e047480942aba03e047c87641a9804606a4103813683530cd40d482cf0c0e555211ad15d21be461481b916f005a4f4c3694223991e141c63e41bb9a92141c6c741a980460b0c163814b0352083c09b41a981c203a434b866103760fd41d681a90f7d080655a8c988297008c18a80ff00460c4c1008215041e0cd489b814a840b56046bd42018752008c18a8975163507ee65c8bbb068238f20ddc55d043906a62b681fd04da168486885dc833b067471c419b946e27420abc9cd13a217c44ea414ba4060b3a071c395163216e4071410380362a1c00d8e4d18ae333c7f38bd0818b03141a2834117a9031659c833d16a1009e620822714e1008e19a815703ca077401380c5097e06a401186611ba624cc0f18105069e006c360819b0d2a1134836808502960b2c9f682ad02b604445078209042615242788103125e52041fc8f1a829703140cd815703c607740dd80850352009c34a868503ca04143308dd3003641b422684bf0046075c0e0834f058a51ac104821324d618a434e85ed099e1efc4d794531a6a18b4237957709ea154c28586b910661fb43bf81d31e2e052c2bf91951a41074e0e98c0a8377009c06289550337009c33080c51ba6055c0f281dd097e06a449981050f5e0d3c00d906d033506a601380c50352113436085490a4649843308dd3085906a6082802724c2055c0f28b1b0cc203146e9801b20da0d3c1d483952325055e082834f004e19840628dd3003612fc36082d105921964329864d1f963c3c34781bb20da055c0cd84cf085a32f40ae84fb070e15d20cdc3a9163625a44c04157804e0314164864d0d1e19846e9801b0cb2066c69a40e5920a141c48340c5820a039400d80270d2a41b41a780c50d3504ce0bd87de81cb009c34a80e50596031409980e10d0a250c0f281e30cc256a41004133820a039416580e11286078c0f281d71cf20d3c062802702ae04cc8cc8d350a1a2be428684c72a49055e29194c681cb009c267802102ae4c74072819f061d055e0138695018a133c01081570352103c15582ad298e079416281fb021a04141a7893d21b608141af8a8f0232440a102c0c5099e00840ee82c503ca009c04281770a86186a0abc0270a4e195c267820502ae17841c38a44840b0b4432b84cf0cb2009c1118201081e13ec0ae8a450d463fcc25842019a6a0bec48d41fb899e00843268659004e066c0d491a70dc906a616281dd055a06a2062c4cf020a009c11a84f9003641b40ff89431cee24cc2b780c52a1a39e4011834f03f6169c53d82090a9d07ee10285ed040241b41a785a90cc615ac1a681fb12c2520464c827f22f907ee29781fb221244142a191b9173d0d361a78a3b069915ae4e6894b137e27547768910840b08142aec26b0b4d13e60ff894309f2082409b44f983fe250ca868027046a198459a826d09f22c6c1d4897489f31a5c2b78a6707ea16841c385ee885b006c69a435f956a16ec1ce434d869e49fc51f834f233241b44ff8b3d0b76432c5b042fb8b763d5211ac6bd123d031606289430596078c0e6c0e1149d031633f80270cb2066c06286e48337148c24e40c581ca572a013c4cf004e03140cd8105069e073411a868f0cf2466c6a089b50bf20ca211ac0c5004e066c5b841d398fa2e1c5208fe71af507360828b768337008401281050bbe15cc2ea89ad081e08c4042855c829336fc4bf8c1a825b2d3c95b92ba804f05245b8802705f639da013c12d018a05240cd81d316e20c0401280271e5a0e241c981cd020a0d3c11a942d0c9a250c73c82cb03820434066834d085a0d7c1f6821309f215ac4c7895d0b3e4704309918689f313e43f591e50e1635044da8329121234ca27cc57f1d56155449489351c3110b68e291090b9246dc2c98976869b2b0459e81f5095e13e20e9c14903360e2c00d80c5257e500a0cdc1cd069a250c0828e77018a) (ReplayFast.packedGroup 6 0x498a163c33d1dcd0b1600295028587015c1d842c1830a10da156c31700da28f2155c0af0fcd0aa619f89dc852b1dfc40040bb8c0e02ea073c43f01cd09e6521850714a508d638381e484470cc4a454203866e2472029c08300a507ee2b385e123ee176a0f2c1a10662386a0ebc41900fd067614b83608337468400d4195808a0fb41d541078d82522a082c5df15a5040e2268f7e82031794935404d809a4fb2074c15904f1038628288b2804720ac00d4005800a038401182a90cfe0bf410182f12666041c0cd40e1800a3cf401181010009009e3e484988047040c0118f850206008c0ca802728064cac69a4027832a500c3308105032a0384081802312760aa419a85691e7a3a34066943b0382075c499802701d2113465e812f07ee082410983c105dd03a6088822303761d44a408c99057e12bc13f8c1b1a7e36fc6e384811939009e0138d3503ca500a013c3a903fe25a48ba8149004e07ec3f887150906116c0dd40e1866a040c3308697033a008c1548e8d287603a407081d7080627920cec103032a19840ce802305523a3407480e10806133c11a934b280508d634b94030cfa3d0431686a30ba617520cec335020606543308dd3004615a479e8e8d287603a407081d7099e100c1028d3520e6103cad184fb148a0574351819d1fe61d5c54742058cfa44720ffc3951a3107f64d38d7c804f009c71a41fb8afe3aac2aa8e4083db175c2ec8573082506de0db90cf2036045c87441e9a3fe006a0f2cf450aee273a0eec9191421073630185d6833b41cc572419b8552250a0cac01f000904ce5dc85b51769040e17e800481970a9419d8eee80c7141c6094005800a0c1c08280cb000a018c0118315033a41b2065c063020a0d3c00280cb0bce0772065c1cd000a018c360810500460c4c18a80cb18ae275471e8bd1150e56e4a6081031c9a36043c087830e8e1c447418b470ba237cc1fd89cf1c19032e0118315039a04cc5c38315019504ce002802300c60c540e68133033614bc0f282a503d206340ca84bd0a16148c77880f3037507a6152867106ae1df48b194510f22138421f87471d060b7c07782e683cb008c18a81cd1816141c60d41dd8cc20cd46e986c10abe522c0e9c41700fd04ce0cd81cd00c614bc002802306260c54330894b1222214449b884f054a19c419a8dd3139a15ac1ee82270bf61e043bf8ab30e8e1e3c13e82df02660d5a0cdc063000a008c18a8105039a066c3778ca68337018c002819b020a008c18a81cd1972286c5b18be7054a333c3388cc703fa155c11387810b161d1c2f685f905ba22c466041cd80c600140cec01b03371a5c2ef855e80c7008c18a806316e1063e08e8356821b523ca634063820a2ddc01183152806008c18a80050626018c40689030c0202ee2b6931480c7008c082831301762b7403140e7816e0b9a031d3d50d16209c38e881b0eea227ca4d835706aa029c0738063136223ac4768e171ab6063c75a91e90a022b6a073c531285502ee188800580460c4c18a8105000a079405d801b01ce392c4e88ccb179a393c629810d1f2a4b6c419883b0efe1c741ee83352b1a2a0a086cc53179a19c42b281f915060f743c0871b0e8e20ec91c92af293a0a546f740e7820a02ec0028023062a074c07384ed0336006c836819d03ba043413f8f8d2539039e08280bb0036008c18a800503a641b40fc819b033a039c0e6945303ba50d4a4e41d3820a008c18a80bb000a07940e981ed0335074e082800503ca008c18a80bb03a607b400d906d033a043494e883b0e3a0d5413f85b7145d074e002810500460c5405d801b20da07e40cd819d039a1f5c0ee827f06aa1e3c3c9878d0efe1b8c8f281d30c2a50242218b7283bb4dcc52841cd8be2261c102419d8036331c5b181fd0be219c493c410d80362f0c4d48a79068250d2065c507173102ee8dd8005820a008c18a810d0196006c7ca906d000a392c7228e3919962f347278c530ab24e543368ec7253e20cc3bf9053232e116427187531c1100160118315021a050408681050196006c01183151f2a0d3c8368609062606740ee9141046e0ad40e680050b5e006c7ca89c7178631244d4867128a220cc41a81930efe1d1c70e9197247205346f294ff1a69001600d906d1f2a2b4471a8e2f261631044df8bbb000a20cc2ac939528a21ce43bf9053031e0c9404b84e30176054a0e6c315020a07320cec01b20da3e540ce819b039a07a40fd8a791c82089c5e18e410ce212ca0fdc5af189107360ff8cc0819704340828023062a07340ee80cb03c626bc83685e3066611ac94e883310761dfc38e81ff03f64ca45cc8507170d07fe2d78cb883f716bc62040cb80460c5408680cb028106a660e85071819032e08693d5039a008c0d485b5020a008c18a8313021a27bc06541a98bc60ccc0ee8315062604140d485610b622be45678e05104e1c7440e877f187e4ca45dc41a9938a36dc6238bc1035232fa0e6c023062a043408281cd135e41b40f1846b03d34a7441d871d0b5e310453880df1971078e6dc85071ae907360118315021a04141898141039a032c2d885b508f636ba065c1e315f22b3c5588b170352032a0f1c5bb137632cc6d584c71a1507365608507018906a626392f8832b008c18a8d3482af2624283899a821b008c18a81a9003626bc0ff810c8297))) (q (ReplayFast.packedGroup 6 0x34e06990d302464552069c0d32046044c05e80050ee513b600280ea894f04948aa441f80b6453a1d5c0b721e90e460ae912a86bf455408e90f4865310bc8a7432387761bc436d9270861b121424790f50262568a16bc48b22a90ace8a982ab87ca45520cec3eb22a9034e093915480c707048ff4053833a14f4002893900a6034c3e982ab1e924d043b492c7249e1e3c3ba91e5046e0d7c1508d4100c60d049c59243136e4884a719497247a09f40bf843f0b2a3f32155c0051272034c3e9819d0a7a0a8402982d7056609fc13e86510bca4ea41869403003607a441581c11a8203647969307295250a4155876c861b014c06987d3033a14f416b82b304fe1944aba805301a61f4c0ce853d05ae0acc13f86510bca09ec35d86270bda001449c81c1136e350216bc0d30fa60cec03142b3800a24e406987d3033a14f402987f506aa07043c791ff0efe0ca47f3806284b719d41a085f52775067600f83aa81a7067400f825b0ca234cc0298237033a0cc405d8f4903d207640f3801b0b82034c41590730bc204346588a5905ae056429584ed281d096e0ce8d330d3228ac7a48227803e02ea0efc22703a906762a98063033a500c1518d330d3228ac19880530d7e39d42f086511a820ca411381d5068a3d0429e419d833a3d220eac5f10646162c38d8631107639b20cecd330d320cc40ce8e752805067619886a30d4e500c182853d0542077c3288a6d00c606741a28d40833b0ca402981c7044e1ffa070d42f0ad2129c304819c80a7014c0708d330d3207548ef865106621afc7cc8f4903bf50bc18641d5a806007c05d81de80a7014c0ea80e083d7001457d41d5a80607540efc19b1e91075600d85b10b7626d432882312321014e02980e0819320cc0c6829a80a734cc2ec805280c7149c0318c0080a719442ee8053090e032465881eb0721032602985b71369014e33c85dd000a014c13685a90ae215bc14691ef245a0694351843701065422029c5dd1f0a001402980c90cb25514a6c40c99f0a1774029948f0cf2197406481d503be341a0eac0c91f0a177402981f90cf2001434c865d06523d24328853d127235042ab8671054217c40ea865b2aee116404188130e9a096c40588330ffa09ec30a94090d6251c4299841f18e5075632a856f29b1014e1598053019307549d140538cf21974029856f1eb6056401494bd01060a3412d4053866e1a6432d95770192077ca068fd71ca6014c0d242b3800a17ac24382b28bd719e49ff45dd8bc646841c8856d0462181c2eb439187223d222edc557253e18d42c545d981c2477c34c8d328bab09fc9c542f7a9620bda0fdc1fb1055106632f84188ba70c0c73f44b1896256122e8c48b0ba1037602584a507da4bdc06e83a91792543a2e8c3c7254e1ea436e84d68b9300fc12a8ed90a81169e1c084231cd21bdc03e43f987f22c822d0c687003e02ec18e459f8b3e08344e4459f8b2640c22c4c383029d15ee02190968aef4b4c0dc457581e63be477887470a161e4468245738ce20b74a4c92428ad70a841a092408ad30c6465145658c2a107c2e5455d838207a2034c67100d20b721e8c3d1133e01821d7c6c105260eba0dac1b51b0907be8ae9037236e470c9b59184839b17940b98177882a4f0c9db4173a3fe159c2f28603039a3cd402140e980b601dc21a92f2817f05dc0b980bf0ee5010e07481ef0a9e014402183f48aa7001449c45278a062092074c5532552153c0d9893310563cb4028852729921a9436191f7021a03a416b88a30f41154e13282710c51153e2a786c10a4d153e499845111f9149e13289330c06549a0f7c1b3000a07ba183c637060e414203fc34f00fd14360e3882089f3071c15187f289db19fc82f425980923b6495482590a81139e05182e089c700b454d44cf815630b493944bfa5424a6c249843b124e41d2026c257009912ce7da906709664084091900c8967419c80190048963441c8854481a1ae409c08b90fa88f70d3c23d84b9167911ee80481250232404a239c741030202dc99e446d81aa2c2a1bdc303100e0c141bd4443a29e10ec8ab4437866e4392158c6830561106634b85e10b110ac61588b2c88070e6457043f9965e16bc59343dd9462071c56f43c18e2a120a1d8cd810736371a1d5cf8528050d7e49c81c701c10cfe9598aec85cf1a5cad242d7803a056406e93ec8537493c3bf833e8177001400d83b105ce0a6c1d8801b05ce523432181a10b7e0cc42bc88b9065e0a5c4928803066a02ec47a8f0106bd02ee1d882e70b760cbc14b89250672006ca3d833103420eac05d86730d162074927877f067e30644a48b4905ae308a1d5c5bb0d0e15e44b642e785aa15e41d88c5f05ce4c8c11a852306bd0b9e1d881a10d8a006c19882e7017615b42a681e50a5a0eac303826f24210ec600d82d10b761942173c57905cd0eae148837686eb191c9564361817a50421a6c331062e38ca19fc1b9221e4dc2070c0e110aa292219ac68d21fa05c2177c45320d10a6e34b829b124a3f2c32082ee86670a8c4fb43158bbe4d12189d1e50eea106a187c5ed2a2d0c1e1128c9485fb177c78542ef8bbe09bc0e642e78b6216eca9d8ab1269e29da099c01f02650b662ef8a268347068c18b806d10210b5600d82d18bbe180c70542cf8d0e2d742df8e2685971784aac42c9854a) (q (ReplayFast.packedGroup 6 0x454c157912b02ba04ec88d83c3229e10bc02090f5091e06047e242af81a6454c0298037229a056c8aa852f0086453c1e6842f02eb05d402090f482eb05ec7ff848f01f21cc2069d14f006e453406990f50086014c297815b07da04ec8958fff0e6a4af48aa8f59091e48fc88d816507525654229415b813e026c8a9912b033e129201bc07900a614bc0218037013e026404e809b22a6408c8a2912b033e150c8aa821322ae44cc132914f0afa26ac2e8828d03d2243201bd15502ea43d401b82af2236014c297804307c2222c17a907d22a6454437886db249644ac2a18407025e1a0ca72849c806f05d487a80bd02ba44ac8a783c7006e108c8a8804120463aec8ab84f102b500de01b804302620abe020902282eb05d4247914e82eb014c15787a902ea453a158c18109dd0abe029852f0086483436d923f1ffe0e4488d417586fe0f1c01b852f008651cc95383b922a6455c04a843d0a86456489589f904d6451411d8174826341f404c883881f34a6c95083b9002e03e2020c0bd008204c4276428b85420d0c91a42858a7e44aa0c2c18526a626fa0c2c5b114d5049630585c7229e180c8ac89c9087a54ca069c131094901361ea804c80cb0f54247804d882241f2021c11301a644ac032902322aa274c09290d3080e061402181a5060a132a021c00501a644ac021915300ca408c4e99155024a434c0978113017a0574a7f854322ae446c026908f005602649758df7229a169c2099150830b034c89580652046455409290d302ba034c89580652046274c0219153030a150c8ab852f22aa0494869812f090a101c026908f013201540898f571eb2446ca7f82c122a20e9420941858226034c895804322a601348478065204606148a2845507860264305844d034a0d44145418581a644ac021915302263d5c7ac8185089a188431191ed034906160c282690086454c069912b0a86019481189d322aa0494869812f27ba101a0c2c04308aa454a09bc237047608fc8a1854f226503061bd810e80cb010c8a9806522aa044c252914d0182434c08c90f5026e01bc00e810b021249848aa847f229e0f1c00f8cf2826f45540219153022612948a680c121a611fc03280d32256150c8ab852f078611348a7837f09164a9c3d287a90db21b741d184d1003616c42dd81371b6d0306021915301a644ac032854322ae455408984a5229a0574002911b229e061495387a50ee64bac95180af287e104c157815280cb45540219153022612948a6804d211e034c895806521a644dc1e18005229e0dfc0ae911b0ee602bc05e90f50302123c06084db291e054c451872b0e5e0d4414892ef0eca45141de8285139205d61389142818314a48aa80d32256044c24f88150d5e0692032c04322a6044c25280cd01a644ac8aa811921ea3e4c970914d009a423c0ba80c329e2383c1828485294a132c26d846907863ccc8a791110de64542026c0d32256059c86980c1009a034c895815f02ce05ac021915302264a4c9e48ca308a90136069912b02ce434c0b5815f0086454c7ab8f590a8e47f48aa804d024a408c01f82550435010e02180d32256059c86980c10086034c895816721a60ac403290f502324552158c043007e034c075d12b1eae3d64075818784aa0daa075d12b229e10bc02d914502be446c039816b02ce184c07583672296060c26740eb84363d5c7ac804c80cb010c0898f7901a644ac97086950a5e0f0c0af914f085e11048aa8065090a53fc1f781870f524bbc36e87bb2b0e451410980eb098e09ac9d789c903c50abe275915081d714bc07584d0830f453ca348101a3ee4542075c01f03d23ca408440658226034c89592e1021e042c01280430226034c8958f7902ce3d648aa8695000a434c8a7844107de007c027854522ae122c2368d8e809f40e4a954043809e43d4021908f01a644ac8aa89d30232408c869813b07860194134914a80cb453c2478057013e01c40c3826b22b2272422b92ef1f75013e02180d32256013c09790d30182044c069912b021e383c097821322aa3e140ba833704ca26aca40404fa11e013c0218449013e453c02d811329e2446c08480af04d2452c4ab82652285013e0218269211e01948a68043009e434c01982b1090a044c3d182af229e0f3c564915121a2011481182e304d62722060c4a72045013e032914d0562010c0898f59009e0e241c592691bed013e027826905ed010e8a28221043603ac87a80d3225601948a691550232434c8a7842f00b6044c3098005211e3d5c7ac815d223606041ad914325d654ac0b480050182160c2c0950f0d5a010c08086950a8a481c1004101834a13343578a1681d701948a68221022651bc8a7842f228a184c10d80d322564554022835f000a423c22080eb21a600cc21385830b020764a8789a301860e84210915102020694357959f099a285a080c69502024fb4100927d23ed109e0898065229a001411080eb084e3ca40854427a11e01948a6835f229e434c019821b090a2b248a883872a090e8604f894700f903ae02280bd01d50d7e08983c328dd0ca61f3915480cb0f6c8478329204601941af86ec86530ca484782132266109c299879f074214f61bf914e8a671bec3fc4449886609ac8ac4329a11e109c04f91450c260ca422487b906bf4c243fc40d381a60d7a293c4270df9) (ReplayFast.packedGroup 6 0x1f48ab915507f6057ca47912b02fe023420a80992046028402f40998b8e00fc9498029046e08c40d38233228608ac989815c811b14e401590d300860df41c3914d229e11fc1e3848b0119025601b908f00fa455c8aa802b21a6010c8fb841302be45348a7837d225611fc1e38ef680fb13c414787e2806f455401590d3006600dc895809b00fa455c04a911b09e247dc8a6847f013243d4622852f222102662789276812b00dc895800900f21c4c08040798e6a05b201bd1550056434c0218095204602648a783d520fa01e488d82cd006e056c8a64079812a408c0219155229e0f5483e86f10dba1bb436c86eb25360fec03c91570056434c278800923ee09848a6848508fe0dfc06091fa812b02548a6812f001102568a79155013e036c87a83c70129036e8aa802b21a6010c09a806f008a55bc8a6409fa29e455401590d300860f0c004812f229a11fc04a90f5026a027c8ab848b254e1e943d482e50dba3ff426a911b003e53c204fc13511461abc4cc801f003602ec4158990812b453c1bf802b21a611fc021848f013e3df48fd809529de1c6439086d90e0603061d185b109a9027e23f80330f4a1ea436c86dd26c901f61fd807922aa010c04d817f0a7200240cb812f0e6a4534977807a80f3408c04c805fa2aa454401590d3204600b4021805f22a60f9c03086f10dba14dc01590d30086453c2458f5c80bf455401590d3204600b4021805f08a211541e180610dd64a6c03c93c3229e122c092407980fa455202fd1550056434c811802d0086017c375929b0fb201e403ed14d00f74a9c8a740798a5e455481191f709b6142c01590d3005a010c8a7844309160d6428e9159031609dc8a5405da26608fc8a2807904ca26aa00bc0090056434c019801720460fb4109914500ba45643078e93026e56da02ec009002e408c10984a507da11448a2852f04e209dc8a1914b047606640cf912a802f010c02e907d0dd64a6c993914500f609ac8ac8017229e053c1be9504802f456445093c322a216248a7400981820884060902322a60ca4060902302ea005c028802b21a601f4059911b001202bc8a9809f0066010c098907d08424c3c8a8838721a21f8c0d99157228610c4134914b03160ba2060c0170056434c03e80b121ea02cc88d80af0182454c0218213228a184c06d82ab2b6d036e0368e0f02120c0400f89d0802f01e48998017135608fc03dc2652289005e10f91330056434c03e80b3223602c487a8015002e05d40609153013e00cc021807b0df64bbc39d873d0396073c06880db2b7e45541f295b70b7604d414284d881b70f0c036914f1c1e1214ac8407da2a610a48a9914f085e45541f2809f0056434c019804300fa0e8437d86ff25de1c4c38080db088e12a41df861313920656135914482eb454c8a683db22a64534021802b21a645543fc86fb0e26027c23f87d5002e149a060d153013e00ac869803300864554060914d07b211fc3fc85270df6005c75140c1a2aa182c8a9809f0056434c01980790086453c1e6842f074210848a8838702ea44ac0ca80c10fc647dc88d84db039a408c01b83d0839b0e1c0e6952a8183454c8a7842f22aa0f34305804322ae14dc7f2844b20461edc25f90f525c603020cad1530c1645548a7842f0056434c01983cd074210840ca915082eb10bc01590d300660f341d0842122a2027c021853f27ca1ef436d8197249605fc0ba4195a2a645548a783cd090a0e1c092841482f34bdc0258387075a468420a4175a2361f8c8ab40378056434c05986eb0dda025c9848153030600da060c13501824b82080c02b21a602cc021915502021f54811812f229905b601590d30e5610140b6914504ca09a442d416d82f205748ac914f02f201cc02d843d03ed0576021826b04ee451406e914a825f0e1c0ca41018056434c05082cd229a47dc8a784db07aa126a06ec0a70f61034e95394130fa9013688d80b309d6054a023c031077500f61e9915480574554029802b211e010c026914d007a454c0b3912b02c6446c0bc852f0152065c39a930f1f22408c977914f061a0f1201ec04d229a00ac84781672256058c88d817900a614bc021803d204602840cb8735261e4b3a01ed14f009a45341bf915500b600ac84781672256058c88d817900e605b402380531eae3d6404280d304aa094c76685412266450c8ab803d03564a9c3d286cd00820eaa069c2370a5e010c7ab8f59228a029c0cb873525de1cec953915704b215048998251007a450c0d587c4809b00ac84781672256058c88d817900a6013406980dd2045034e8a7852f008602840cb87350db64c3c06991330ec60f548aa40d3a5ee3d5c7ac896b049e09648a2914308864e0a026c02b211e059c8958163223605e4029852f0086454c05481970e6a4c3c026902313864cea026d153229e10bc015908f02ce44ac029852f008602a48aa83cd02e900ae015912b01a6408c0299155013214bc021914f07aa41f437686f126121b6c0cb817d006f452c137826922861e5c8a2402b81a6408c01b914d00a6057488d802b21ea04bc24294ff008647dc8aa9151009a453a015c043030200ac2a1915722aa550c38c92a3233e136c27581008057408c8a981810056010c1f4813120fa10843759151012e467c0adc4db23ed034e01b914d00a6010c8aa815b01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x13a02ac66d2775013e2f28d6701b101361f5894480970bac0f7804d20ee012c85f404d809e0134822404fa02a013c02a843b092643dc80b84e7220101568c59113239a44a404e80b706a5013eab3805523164734027912880ab40641eb90412056013e04e82c0809b288c2e2404ba00242cc3ce90928093001454e4043800a248a01fcf79017d00f632f895e8067355c029402d8b5a245a015d53b07f100963d98e22804348e47798fe6803b0d049dd401784d654e2004c017225600848a8802b21a6010c8a78435006600740048025026a12948a6915508fe3df44c587a506020b944cc87d5003e02bc1b84025a046067401590d3005a00740109151229e010ca964009803a453c01091510056434c0219153056651a43d686f50012408c0168836801300848a8801d229e0acca3492ef0f761ea436e87a50db2005c89580250a5e00ac8698009211e057c0b59153006610d40218fd722aa012426b914d2b0e007c8a28371042607a446e4025802e44ac004908f02be05ac8a980331eae3d6401280a50156408c8a28fd7030e4b82012c02122a200748a794690f5a1bd400b912b0012423c0b5815f22a600cc01590d3008653348118fd701d64b8200ec485002e44ac019914f22aa122c8ab8025003a042c0cf852a804b453c8aa848b22ae121400b912b00660094295819f021e08144b44025890a00f48a791550916455c012914f22aa122c8ab84850a55009600b912b00663d640cf85430a8a042c00483f1004a423c81c83ac807b121400b912b0066453c7ac8135021e042c00e802500de0dec97091550916455c2a288a307de0024027908e8067453c87a9589006643d40109151229e00fc01e9468807f00ac869802122a20e0c21a80430f4a1ea49cc920d08163f048a5827704de3c8a019d0f5004245448a78033229a108c847802b21a602c40109151086a005c895804302be446c8aa8181078e123c3ea80f90e1d00ce87a803322a6453c00b912b007e423c025902307da01548ab8189009901562a18450809b4554247802b21a600848a8804329de1c843d683d328d1012e0109151008601948aa403fa1ea00cc8a9802122a2453c21a8017225600ac86980431eae3d640af911b030200fc8a2804b204600b4051915507aa123c03080f90dd5012e1b2821a807f05ac025825506d620a48fe844f034a0fb40a340338056434c058802122a2453c1c1805b002e44ac03b804308421074847914d25ee057c88d8181006602ac8a2824b04a645548a19133091e483c0d587ee806706048a7802122a200cc95e80e88067060401590d3229e010cac494ee802f00cc00b9153229e00fc1e69154807f00848a8838325de005c8a9804d2b2100ce00b803322a614ec054817f00861cd40cb4017a2aa01543e7802b21a600cc00b914d08fe14e4021803f07be134a02ac017229a00cc94d807a809b0b5c01940478a5e065a00bd14f22aa0f4c00b403f8916453a00bd155006605fc0c6802b21a6010c29c803b204601141f684a5028a005c0cb809b014e423c8a2836525ee0a6401f844f0186445200bc03302fe00848a8802b21a61ccc951804d0e664c2400b802b21a600cc0bf85390076408c1f6804506ca06342528145018600fe010821b04d6095476689ad1e464ebc4e48d1c802f423c00b802b21a6017412f403b805a0c8a019c02122a200cc21a914e8067455401f805f229605f48aa802122a201dc01590d300fa00cc8ac8047083e00ea023d1571eae3d64054809b014e454c84791450c3e172422a403b8066456402f914b02fa00848a880770e6e1cc40be804301ba0652019c05f229605f48aa802122a201dc01590d3008617b401d908f0066026c0238055229e016c1c192f1101e167c39880dd2289015602a8078808f455401fc3d3229d00ee01d914d22ae3d5c7ac803f07860aac8a9804725ed00fe02f914b02fa4554010915100ee00ac869803f00fb408c02a802d014201e693683ba807f00ec8a6805f229645548ab8f571eb2453c02d803f22a64bdc1f68047866e1dec2a08450807f05f4010915100ee010c05487e08077107c8aa83df22aa017c8a5803b0136029c8479145007e1e6c94d904f229d00fe0109151070200ac86983a30afa207c899403b8042454403b817d008e408c1c0802b21a611fc01d804325e63ac440787130f3e4ad4398839f0846423c01f9293046e03743ea9145002a3b349eb9142808f01541f080a124da011a02fc26f22aa00848a8914f07060f4c13b826922b23c8c4e491451d2e183c5194049883a508a01bcfcb25250086010915722aa453c01590d300be446c0598037211e010c06981792299008601590d300be446c0598037211e4554021807d229a012404292930042408c3ea82cd08261c3c04584db1009012601590d300fa453401d805f223602cc0398037211e08dc03c8021007e012420a90232266171c02a8231228606ac115874f0a7a1b4203cc07d229a0e3401590d300be446c059915500863d5c7ac87d50e1e025c03c912b011a105c2438f5b09b6054c04581810306076c87a914b20460bb41b840798056434c8aa805f223602cc02187d50e2601e2046c5e30b8e0cdc1c6911b00563d5c4b782e70a8a08c48a18151229609dc1b385d7135a07b421c858d069d01f601b8179211d017e04a8037211e) (q (ReplayFast.packedGroup 6 0x224202dc071001e159c61588a10046016c0de8071021a47da038c01b001d004e038800f02ba059405d88f702ba004c0388151000a05844198165001e02ec473801b0bbe0b6446085b92b66382c18a85ed1f6223b2009c013001e0574038822711e501c6009814f000a21e4007801f03d222340e081e100e221920a7c15102ba003c501819b0036008c16c91f725ee230413a814e8027003c0ae801f017605440af801280e301c403a815482bf003c2e085b511820014902801b00e201d48ff81c103f2057c04f817510b1057e00785b51182057c00d865f0ada1a5c52c81630cfe32b20b1c15102c6236428088bc82c7058c0b5800f0d16007c0ae91e3095a211c0d1805282c7058c0b2c01f001d058e007866b02a2220c280887e82bf003c2f0801a82a3003c0ae815f017605b4002815110ee21a4435887b001e234c038807502c61e0c38d83b51076232c46081f903d223e44294151801e05740af80bb02da00140b5800f00e601d40b288c10b6a23cc0a888a482cb003c0b98665248e006c2b6817702ca227444487810e360a941a2874710761acc20d85ed262a236a0bbc00f00e601c403a81f903d207045d5887d10ae05d607e8759048905ce007807300ea23dc0a888a682db003c00f815d02da003c0ae80bb02e656cc00d85b90bbe289c460417382ba0dec0b5815d001e02ec0b6888900360c5447682ad23e2212a0b6c6c30cbe1794111416b903a05a6002877f02d2225491e887082d31dfc283886f247a224a0b2d25b10ed05863bf816102d248f40b241698efe225491e816082cb13fc44c416380e601d4195416190e213fc439415f86f605720a8c15103d1057645485071155056e53f8a7482ab0ff499f4153800a21ea0a8c1c11755003e0a9800f00a5023e13f825a80ef03542b5403b90121654396401391ce13fc466400f82aa021c007808f00e601dc03a852f0d7a054479c833702ba477c974801304a20584890816302be4354896815b22ee15441e181230076065c812873507da1c4c7fd917282c33ce420b8f3902ba0cdc974825123be01cc03a848702c213c4291830b21c6447c03a80731aae18248919125091e04b428388bc82c33ce40b0815f02c9058635e854c80273ce40ae91df2b1601c403a801314ba426c84c816109e613c49609189213e383c8358493115a236c44b88e311c2237c19e85f10bb5058620b909a8027058403b80712172004c85d82712162122c0b4807700e242c40438091011e28247fa401380e201dc0b083371e720574974824d214608dc13790ad216201c403b90b9002605a61369090802714bc03b80710026066484440138026004403b80710a8609c485b90bd079a4e020b0cf39002201cc0388161210209b483d827127864214843879920fd059620b841508de13da0b0cf39251613cc27892c12312383c79c92c104e209b40388415071e4c14460816102ca05a4753907882d301c424684932165059645e85071191058684a90c30b3a42d20aec699266a09bc0e9415182aa00140a8415b82be114c7604151a40a43340a88e9b0d7a056a0a8d21302ba03540a88507112505760388075108220f441f923d0f060ed491482431096012c426415b9156211c4648895247a1e043a392391e8222020aace7d02a7235c28388c482a330c491e414f80ee01c43fb9090819712ec07980ca828f16ec09a414385a2050c14e86c3028e189ca208816828f18140a1ca3d053a050c357814f028e044c104829d0d860544317862904ee205a0a8c151089a272413b8f9316ad054614e8be302aa09dc68b414f82263af414e81438286086a0a3c01b03c505167618ec50d59050e107880700a504de2d785b32b6d04d600288d2826704cc2dd8135156104ce09b813301e6375a09bc5b10b6a04cc09ac0f315fd04c609780050056035456795291d0104be0c289c5137604962dd81e282170a843da923482130cdc1734107981e014a080c005063903ee07d893e81fb489c2ae933e81f7141c4a040f98a5e014a07ac5f128120a843388833249e1fec40992350b960e1405a847901f503ae1a293e281d33c0c28640e38cd64fd2070c5c70035037634b80e081b706048cf40d381fa0b22061c3c301c5030633b80f4817f538c91d9238816f1af483140af8e7e2284112824081570cf418340a98aba4e2a04fc09b1e2902762838c5a81373e1404cc01f1451025e2838b68812b3a0cab3408d8efe3ae2045c36323a501f633c8f8280f70d140ef40799cae07a2032c91113d2035452840618b6a16e4adb405f9d36014a027ce9900a50136029804b8096013ca3a80d88097012c36085510cbe1794026810706621a642af8173090e1b04025844d01b24e5c74d8ca509f60c2c0b28e610d2a070410a81430966084431385ed00c2141c02f4061922e254c4cd89b71259017e4a88989122a26dc495405d8a0e263202dd4f30b0d0136026804b09790136026804f809632f2026c52d1d360362025c5e50d82012c2a1920a80971b042a4844d01b217941d7817302ee013c360922d06ea05ac31f805b0d2a3a6c22685430cbe191c1b4906f0c4e09c484d867d04ea09dc10a86870af2182c2979215021e05a40b08b2b009612c40f7804d2acd012e59589ef03ea2cf4768847b09020ecc02583212251016e36086492459013e2f286c11cc2) (ReplayFast.packedGroup 6 0x814059804d0d7656cc90a896701ba0d2cab340dd8aaa0d14150866d1d06145407987770dce3bc4927877f20a620ec28d933f08c63b1c0e185f9045102ce04f8205068a0a8416981430cda163cadb85f5119600ec4198835249e1dfc3fd8747267e06e4400885d05be00e405981ab0302014c06e84db01b608a439585591e5e05941c2905281bb037451242058286416404f82052b6e17d4169858f17de037619b800f0132197435e810925d2182406e8ed11fa1081604c865d242a15a47f7896717a617b46cd83f31da900462fa866d0021050e0a1809e837b09fc66b402180422a320a1c213040a56cc0a185af2b6d050e2aa800505a608dc3368099242a259c0a18abb26820a843b787690daa1c3428684770379084e10295b3000a02641a085af2b6e48544b3821325b620cc41a924f0e8e4d040298e9b012a2a92109c00501320814ad985af2b6e1aec1a0866d001e17b42ca862704f60d543c78791249e1d1c9a092af15490816336804d2b6e17d4102827f0039081602695b7040a1b9c41d88cb04122f4a102c099013a082410289670426017cab3421385420b4c7688ef8840b024404c409d8132001473e8aba8043026418482052b81003e01085e9001e001435580990d3a3994ad995b70b5e2b646ab95c080430274104800f0132001455d8aa513b62b7c10985df26962bb45468e9b219a559c010896684270824007800515760cf404c95b704fe0d543c691e5193a355c56c409d800a5704007c209146a1aac34e800f2b661a8c7cc809d0a0e2884ab186ab0d3a003cad98099277a56dc2f0827f013e096c9af8c611aae347204ed5630d561a8c34e800f2b663e6404c93bd2b6e178466e8a1f04fe4d7c04f400f801e0274518820918d6084c5ba821b2b6e3b449d9421b801e0274518821316ea4d043b7870d056a0f742ef8ce31a5247ac67a42138d46084a04ec209013a316404e8099043656dc2ef8cdd044617e431f8cda8447027404c821b2b6e003c50f81c7136e56ba10dc09d001e086c50f4011867a004464e421b838e175404e86a301323d045b342139e82026204ec00f0412026404e95b72696141c90a8967037b02645108053037a2da40e38e9b295203ccab3409d813a1a8c04c85071e82003c510827f038e4e2c5b4409d84120272007c00f00a5025e07980b6801f003ca3a8098801f1aac04c869d1cca56dc2f18209012e2d9c6718cdd116e316415085f10aae50241a089b7016e20cc41d81c90386493c38e9573001d02dea04949929d1025e10d809704261aac04c869d1cca56dc2838b69033e07ec5f640978426259c35580990d3a399404b8209013202dc28381bc816f0a8404c82230a0e1404ab380b719cd088e351821f868215d210dc5e30a0e33ba104ce7d013328a400d820901322c6a109c50719e9082604d80d9041256dc109827f1452001478a81e903824b9c3fa82fe82fb3f8c0be4213945200141048f152b6e07a40e081e113b628c44db860f27150826029841918b2141c02741fb8ce20d1414d95ce83ef079c0f441f5aab6281c3d341ef85220d320f6d33f1c462ce20edc57b03f5075e10c915e83a706240b9417da5b6499c21f834105421c7438b86e706aa0d5c99f9221014e05fc0be41438632050a0e6c5ab1b1106f67c2804e8367013c0de81b28397089498641bd803e013a0d9cf85191d013e64881bd0396323c0d9950f0c92013a0d9c0051426073464581b3191a2d4c55f82a117ae2b040ef41cd836632340028abf037a072c6478b5323fe070499f876900a647946ab8c8915824a720e5c1bd16a606cc64681e90382001455f82a118da4c1c07e8501267e16d441a8c830ed232243ba8c9100a620c46408ac1083506f664381bd191e06cc2dd8c8c837b06f40198c88837b06cc64685af190d06ce02981b3191e012c0de41b38cba0fcc0258c871426001455f81bd191e06cc644934b16a63a6c86682a1268219d464089530ed203cc3ba8ac105bd06f664381b30b6232220d9c63f191e014c0d98105003506ce31f8c8f00a6012c4a741a7841e01f20d1ca07267d03d600289ea801f003c07a419d801e152a0ccc00f0fbd065600793a08317003ca1b4187801e0b0a0c2c00f2489060e007940482fb003c7d64179801e422a0bbc00f1ee105d60078ece82e7003c74f416d801e4d6a0b5c00f0a4105a600787c282cb003c3684163801e1e120b0c00f24e501d603a8fb682bf332c667906d17ce286c7438cc682bb54540f141559bce33320a9c5e90d2e075a0a8cf75072e100a0a7c82d27b103260f48d34812343340294087810e08f411f8f72810f3cec11d8f3e80eb11d476140738d421aa41bb87d080e318e436f405b80b6460c30991a880b71834307917e808f011c029403b8ce249ea009ce6d00230324a28400f801e007c01d88a702a601d4009888f23ba1e04913800f156605a43358777255e021c008805b0b6216ec9a087e480b701d40078013111e47743c080fd11ed00ee02d803b00e601d4009800f0cca3bfc2f6816910663e8c40e878f00e2491c53a94e304f6183c29c888d110a177c367403b80e601d4009800f0cca3bfc0b4877700e2171c0088091255e00ec559405b80e2003c02d85e10bbe22742dd88a480b7014c0b48833002621f4933850b25b617b4007805b113a16ec2df88a50c4a))) (q (ReplayFast.packedGroup 6 0x194037800300a21aa43308009041e1dcc05e86a7002e098c31e86450cba09dc13882f9010e1f44492890a80071a9c00b86a900de098c0328045006a0024028865f0c821974001890b2902083c9358ff1273901be02880170d521a9c138825d2525019605980458012019435380170d520114138825c80cb0854028404580a24a4c028800900ca04f402295228007005c75b8ebf047e000a032c0c3008b00d40048051002e1aa432e86a70cc204fc10a813b00de3de4022826300e60194138808680e71a9c00b86a904c6197c32e8eb71d7e3b24001857d047e29c201ac009014a0144039813f0cbe197400d801f0fa203e401a81671da6180c3038130806b0d4400b8f9b006a3a9207cc051042a3d2a052c0a500120144039813f0cbe18f433086430b4212741ce40a580120144039813f0bda005c32f86a10cba1a9c28580a50dd2014c00d85430c5e181c47a80fe814b00240288073027e197c33080a50b422b52052c0170d521a9c004805100e60854138825d027e197c3308f9b1e963e0411c85a114e501ce03980f9014a142c2f6865f001e045c37485c1003616fc16786011c75045e25b847481f300240288073001e030c09e8ed30986197c2e0801b0b7e16e46d786011b55030e02886a90cc200fa039c00900a201cc09c813d250901ce13b8009002e007c03940098012014a059c06d00a100260048fb30166003c1e78faa8167005c7c580091f66184c05980510c7a191435486a10cba3edc13b83731f4a09d41788f97003601b430388f4801302cc02886410c7a19740618fb71f5609d400485a90b2e078c87788f48187114c059c65f0cba54d4226800f07523ea406183950c02006a028c051016603e4a9a805081f31134029409f8cba2034226896880eb16bc092405180a201d4320863d04ea168c04f40dd94e616ec5424087802e021c74a8e8b04723a4204fc65d0cbe005c32086a90d4e09b412e85d700364e7404f8fa11e9e08e47c3407580a201d2059c65f001e02cc73d8fdf07960ea47ea40b3801e197c0598e73078e54ba059c00f0cbe0f84a1c4099954e36fa03ac0170439014632086a7013201449a88a4500ea081c32e863d0c8216a405981e30c123d7a059c09900a24d4400d86410d4e2912052c6a10a9a014a051c59703c502661fa8099001e0f8c1ef8e7a80eb01d473380a51f56028c2c982751f79028e7d48fab07ae005c7c580a30cbe1aa435086a70cc254141c38faf09c642840a287ad25d61bd4089937c814b005c110409f8c821974353826d0bae3e5203ac075002e3e2c7338fbd14161bac94d904f1f5501d65618017813e005c007865f0c8218f432e80751fa60f8c739820d0b52030a04fc017001e0f4c1e48fd500eb1fa400bc181002e027c10b80a500ea037472d80b31c1e03e2059c09f042e037400b8e5b0302029403a93fb016603e672a811d1cf503760c08017013e029403a80dd01f202cc76e811f1e6103e63548eb302e2045c7078edc81bb060400b809f014a01d4354811b024203740b88e0f1d5903760c08017013e0294093811b00ea3bd4059c6a90cc2383c1b040a58cba0444105865f0c8218f400f801b0fa20a7409786070b49027e32e8181002e01d405980f9013e083400480dd014a078a07cc1810cbe1974149812e8167005c32e81811e420f0c03a81651cce027c05081112672007c378810f0db63ba407c8ffe813f3c8435486a10d4e399c09b81212b46051200bc09f0166006c00b40a58b2e3eaa00bc6410c7a0a441498267002e057a04fc18106da069410586410c7a16a432e820503c60604105852f06da0404169821704220f0c0a18213013e029472f85971ce5029605293430dd61bd495287010411084e7b285971fb5050e32f865d089a09ac146814302810826104843304d63fa47b742098896111c3058507262108160c0865d06da007c08041818c821a9c0c094f500350606029951f0522190431e86450cba1a9c134826b29ea099c00b8f95186e41b47e74137826e3ba20b2c6410c7a08342d4407580ea190431e801682bf190431e86450cba1a9c13494f504d60bc48368f951f9d01d61488074826f399c08d8f2080eb014c06e82930cbe19740a0813700ea0a3413581438cc2197c32e802b0c8218f432286a7273a09a4a7a826705e241841088f4f1f9e071c5a04075890a18f432e86430202417c03a41378cba03740f182930cbe050433680ff04f619043538f1304d20994135828d0bae418495893bb02bd037600d80b38c821a9ca7a409f9e6e165c7a34099801e39bc1eb8fd2806719bc1a29230801f003c0198098801f003c912409d86820a8415d924f00bf1e3c02f835681372ae41ab4095963a51b4961405f86821ddc3c788331df203041aa9267014e14640cc4021892205e2007c2090042017c5b5800f01321a64688833725d1017e04d802116ea28c46888021000a2b7c635809900be56cc02690cd2b6e3a6c4b3827f2ace3b44ac18bf880bf02642d793412b6e1da490a87751d36259c768809517f1008602f809f000a008202fc09f00be0014552405f813e050c007805f009a56dc4658833107600143bf871d13b602740f083372651017e1a282a5013e050c33680992b6604dc02f9567000a48544ed89671fde03cc2f682df29323b1a02fc05f0131027e0a18099013e) (q (ReplayFast.packedGroup 6 0x25e01186bd1b3a01745d480971b95025601186bd012a06344b240958006008c35e8109066e03e46ce8011012a514207cc0230d7a367402e8b3f183e025e150821e80ff000c04b80230d7a042419b835101f201fc73240f9801e367407c8341024103e600780f9022e04862de8ba8822f008c35e8d9d00ba0a842de85751b9504166ab81cc81f33a6c01140978006008c35e81091b3a01746fd8ba301f2179c6fe80971d36372207cc00300461af4084833706a24ba403fc41700fd03ae01180530d7a03ac179864f2a1d03ae01180530d7a017402a8d9d13ea291c054c09b2865017602e897c8147029c0c540958be237fa02acf8500450116a3a80239b3a02a40518d35022e006c04a8045046e03e464f8ba3068203ac6fc85b9001e00145878055004637d407fc27b00e503ae69a801b062202a202ac0a91a6a028c08b801b008a08dc07c8095193e14c45d14045812a011461480ff00a9011602a8095020a011407f80ea820b025469a80a30336327a02ac0951a6a006c05480f914c1011608b80951a6a01140cd8ba2808b028c08b8045020a34d42dc800f067a0a8c04a801b0152182c8d088e500a9041604a8d3514c6066c6fc4045867a0a8c04a8d35022e006c054858f2322089464a94970e361dfc0e0883b0f1e07a47d182a714ea538c5308ba3087e05fc0ca8044812b000c0548d3500361a5c0298fcb012a16c41888a62812b02a469a801b0d2e177c029855f012a0c442d88b10812b048469a80a3003602a402986c10bbe19940e385b10b7e025400781051941048669a80a3022e006c05480530d2e177c2af86c1167e2f6c556811b81364d0208bc01f1a6903fe0cd8d3481d7001458740c9881a10aa057c0e115d902a669a801b1eaa34d405480050146007c2dd85b5193e2e8c5878d9d1bf219ac15083410ada02bc530827f278e053c00e87910f1a07c42f687cd0e8e4794980868b08363722057cd35003e02a42dd8ba3000a2c3c0518c9f1b3a0d04150823700b630a2054c0a309563d4c06481c11a6a02a40578d9d01d609fc00f8b1d167d03ae69a819b003e27d2057c005003e2a52054cd9d1a6a066c0028341015e23a45898a6501fa02a43c8883504fa0d5c96d926702fe10fc0c186db0aba52a4983811d0a723ffa057c3411a6a19ac0cd800501d602a44f193c7003a07a43c785ed038202ba075cd350336001413f89e301fa20d430792da814703fc08b8d35023637d400d8003022e03fc1988dd31bfa028c8258ba28147068407f8117185200145878d351b3a1994198834505361ddc40e88330b6a4f64071868b27de03ac6fc81f101da028c28585ed2a96372208dc0ff09fa045e69a80bb0606014c26f823481ff10b420c805281cf0b2c8fb882a806719c41a293ef00664cbc35980e705bd03e62b381da818717b42fa815c81370d043b4924f23ca1e3c04d9266817b0e6400740b3974601345d440a5814e0582051c66f091a1ad2046c0a70119027e3608052811b17fc043c7090df205b40bb805905b501ce2ef926a80db199419e82a300da0aec037c769249e47943c78d090d6501b6962847d1721018658e860f2585016e2da86650b8e0094659856d008a07c496e8ff11002325c3c0871b0f9a1d1c41d841b0d1501169ec8b550eee17b404640258b6a009496e93d916aa1d1c307924c804b2004559871b0c1e20ec153401793fe006c4698c3f0666005c53785e30089005e5dc88d3196e27fc33280252776005c0a7402593fe32dc4698c3f17720ccc01288f10cca006c2e3827d00b6005c15392c3106608e414a401783e2006c4ff8cb711a630fc5dc80251c5a15b412485ed2602005c6ed8769096e32a453e405b96aa41542b9843f0bfe05fc37c8168804b199400d85c70d0e0184011827b04fa014402d876b004a4f62022cbb911e232dc00d804500c20156036802380aa0d542ca802280db1994343827b00b62d5482a8573087e0196053817f02c1016e0f88595058a070496140518d0e2004a4b878103821d1c9ed82c4808b19942e38e2d0ada00d402088010aee556c3c0871b0efe1d1c41d878f01c61acc92b841b06ae0464058843f02f101062e382250bae17b49618a0516a900d633293bb163a2acc7c7843f03561d52011c7910e8e4f6200bc8d31bb62ee41998312801307a4011821507da016a001c6430cba18f40288003006a0114036937700120114028800326ee005c35386a10c4e01b401a865d04020afc7af820f1f7a183c7c54009890a128c23a80411dae3b2c47a8008808b0114032800300a2197c320863d0cba03fc10785a480cb003c01a865f1f560f1ca0040358006005c35386a10c4e00d400180510cbe190431e865d00ca01b40208fb71da6083c2d2813080cb000c028865f0c8218f432e8064806b000c028865f0c8218f432e8035008a019607f85a5041e3eda022c003002e364a01ac003002e1a8435386271dea005c7cd80031ff2014432f863d0cba190c3078fdf09464ddc2c981e300da04cc57c40098b26078a001c0510012085401a800900a2019400480510c8218f4aa6806f00060114028806d08ea121432f865d013e04c2037c003008a002402880170cbe190431e86a10cba1a9c317806f0b5201b4098406f841e0142001c035001201440018065841e3da4320863d0cba3f7c2d480a28007) (ReplayFast.packedGroup 6 0xae0ee801f003215e42dd80dd141a010c4fd4019803e15e407c80190035007600f8272802b07c400d80150033177c6b38052802b008c33587cd0d16006c34382fb002a007400c856d1fe207ac2568005160d00763a39227246a0334a7480ed09fe014c4c8819f250900563438887002a050200cc005005500562b68ff0800f19ac3e692470e8e489c02183410a62006c2e3922105be0624246801506ae1e3c3c687950e7e4794153843f003a131c08c811f01de48d40038019035e137423387dd0a39001e21f81630e521d043a28749256a4c2436b86e10e1208b428e85ff1012140426e85bb0c1a1d340568563000e02040e88240803b10fc246818900f100563e692470cd60d043a382df0312488408e8045003a029c00a87290e8a1b6c0234015802a1f9a022c7cd248e19ac1a0874705be04742468189244214c400d85c7087e0114a2e878d00f301e428e87dd257a4c644334079887e12340c484dd0e9a06bc3ae85bb21e61ca42b18748808b10fc05380871011010e1a0801b0b8e19ac1528079008a1d1c16f875b0116010c01d932f0efa1c6c3bf883b0f1e495c53a843f0119022e33580450e8e4abc3e682a5248e01e4298803306821d1c16f84e109ca3e3c8b1874d014e04740d88fff25061ca2022c3410f0220d4022832524ae13840114079868201e4011808b0f0220d44d28324811701e401182a50cd61d1c95785910b2a1d34272803a80f30a941a0866b09b601143e68747248e4abc16f85910b2a1d34a28803b09120474158404580360d043c08791106a0c94a24835724ae0a9c0a68225031a142c2f684f70caa565c45785d680670a941a092af05be00cc53a8357014e04747ff87350e664c6495187290da6036c00a87e7064d00ce152878f0f1a1dfc8f283130066034a01fc0530036171c01f83410b6a0114021814d29fe022c92b850b09ee19542e380790bda023c11285d70d4622841a085b50116495c285805325f216ec937839c811f183c559408b8cd620cc41a883b0efe1d1c38e93c720c901e615283410b6a19ac35981bd16aa20cc96e9294808b006c01f83410cd60114359801d0b7620d413f88bb000a066c07e89d8808b17b43078f8f0a16523c2dd88bb29ba01e2021c03b265e1dfc3c7860f14e900fe2dd8c3903520cec029866b03d2066c0e0803f232e0534a7f8bf1019609e49e3827f0f221fd43e680430d1625c4a80403f8f021dfc07e878f278e03d201ec6c5007e080c01e808b0bd2023c73e80451f7e07a40498152808b078401fc4df06620cbc0d083190d8a174c0028351021201141d4803f03fe18ac09c82ee8213023c00d81a10d8a0cc41978005052e04c42928109124a280404784df066a0c640888143090e12d4259414389be0c6469a413189be083c607832f052e249418c808f04ee1b140d08ff3000a510409892eb0ee6105424380230036052c0f1916100ea486c2008e4a8263006c0a58f9500ea04c40fe90e0827f20b477c413d8be20d549dd878f0f2618c43fd86e30ac904ee0ad9442824b0f043b84109866e04943d040e9838e03a2001c003021100de00180368273000c852413780061112099c0031f9504be0018dd2824f000ca4f41258006095a090c0030cb5046e33b905c81f3003c2df80ea808b003c075804503660e6426183a90a0e31fc1a780c5236503ae022800f01d60014516811301f221d454b8b2315f60d04261934911a23ad48f4881d1036209c285817f087e1dfc8f2871d28ba029c0cc93b10a1e2c1c0118e712b262aba07cc00301f2044c00d89ff0236130c0298b911b66292c60a819f02421e3c16393c71ba636ba090d24f0efe0a6c53e91dd0d4a08e45d8854c823727fc00d85c70122207440d8827249e1dfc3ba871d14fa4c0c01c82b701c62ef43498b4281c70d5c1aa80a70cd6038c42e817b03ea310c29891e71d6a045e21f819881f3006c34b82370bc60cdc4ff80f90122207440d8827249e1dfc8f2871d14fa0d540e0827b04ba08944008b431136310c0be819d1d6903e600184c300a63f2ca8d40eb808a003c4b98067012f001441140678122206c3ba881d249e02cc0338237012e02545c884c90365025e048882710364794498884912b6499c0be819c80cf02cc04888270e3a206c8f28067126221244d98991121a256c933835523d223440bf827d087e140c0cc40678122209c38e881b0eea2074927809503662e44a748f25022a48d2022c00f00ce011405d809701672ef44e084251b65025e05d8097015333ec4c84097817625cc04b80bb1235025e05d8091103a206c3ba91e50efe136c029852f012e2e4415080331829025e05d80958122207492785ce8123491c634408f8006523203dc4ff0045019e03382d50176003c2e08b1e808b317c0294023804639f402284aa80bb0a9403d4045800a2bdc0228091004501562db800e808b025402a8053008a182c02680b300ba3652022c04501d6014a022c05300aa01146ce80971b32365c0478b8c812f015446a805d80461af402e80a91b3902560228d9d0046014c35e809701d6046c7c2809481d7355c01140979b3a011401186bd02364d2c46a40958af217ca03fc2a106821db2022c0531b3a01fc02289f506820a8401186bd00ba0d2c2ba8a5480ff03ac022807f0046303c35e834b012e3a643318d570129)))) (q (q (ReplayFast.packedGroup 6 0x11c2ef80aa812304c402580b31c46071c27f80e3026604ba039c087000a01cc02780950086024406c8092812b0214029850101c604ca048c035003608dc02680b3038e525c58e805301fe0242039c11700e6014c09984ff01c501ce061812f009a02cc04a8053073602f405d80ad01aa4cdc3b7871100e609ec58e802480e701cc9ba80470bda570c01240c3872607049f880b30736030a05dc3930096233c09c406d80da1c6c41d80ba81d717a432a80eb0b9a3292074c4150045038600280dc818b141c02040818a0e01b2033c2a10ce2415202dcfbf012d014606a80e8807f019c036807b018a1754040403d8a0e010a00fc5f11cda4a1ca384019a64639f400282910a16201c181803d124a0ce4070814d003e0064028946500b5007e0a182810ed200fc9cd801e8287032c15d41418082141c01a4139817a02ca09bc01b0263141c012412f8a0e031a08fc507010104762838066822f001406d407180e23bc201ec37b0d8a07bc06681a1066205c401e836f29e239f405692930965044618f8834821b00145634109812e0054059400f898a003a081c4b9001d04061d9800e81fb16f400740f989b614b2011c4fb004503d6207802281df148c01140eb88e2008a073c4690045038e34c802281c300f40f240bb993a02ea06ec04f01b7141c03d405f8682017a043c06d0a0e021a069d2371fcd032e15182a1003d031603d80c3838e031a037c1590045011e023850700dd02ee0fc8096800f001c2354099800e0262059c007029502be00380c2815b001c0884097800e078a04ac0070761024e00381fe8123001c0a4408f800e06ea046c00720d9022e00394c2810f001c6474085800e34fa040c007170d01ee0038af080f3001c6a4406f800e35ea036c00718f9019e0038d7c80c3001c461405b800e2ada028c007153d013e0038b02808f001c6df4045800e2e62021c00714a101060038d80807f001c62b4035800e371a012c0071815007e0038b4a8037001c60d4019800e2cca00bc0071b8500562d9800e801313dc01140078012066c0034009802a0064054801918720024332801720e2006445d401780a6005c00382370012006460a8a1d0546007c07c801b1722303c02d8dae802f014c01e8006802b001c0cd801f002a002400b8035004a00649838584806b001c19b8053033e005c00d85c7002a044c0048019006a024440e881b104e493c3bf87750e3a27fc981829b01ae0adc5a180e317bd00d600b8015004b12b4283847d000e08dc004801911762dfc38f8c74803b029c08b4015800e066c00a8019003e03aa00bc017000d00560038015002f0cbc02940158032001c0cd8db3046e00246438053181e36bc00f8b9100360a841a085c7004a3052003c053000e006c20c8007003607a40e0801f002e005400480e7008e142c28381ed018a20ba00bc015000e002400f81e90382005c00e8b4d260e12b400d85b5184a312c41880e6803b001c00f81e903ce07640e08009000a388c38b8827003600d4345801d174204dc32c81b51e0100d6003801b0bc2005426184ad001e2964073835d17e1005e00d80070832001c00f81e9038200240258bcf267e1da49638c55002a33349839197095a05346f894ff01cd005600f8015000e012c6e28b9b0036039c20c803f0365005600380150366106400d40158036001c332804b001200540f481c1003e2e5c0308b3a802b002402580fd06821e0441a92db0bda228411291dd03d2070401a8c18800f002400c8015149636cc00b8c87003e03e45c8801b05420d0402980411b5e09fc9e385b51f1e001c3c84041820604ba00bc0532096014c00c8015182a36cc0048b91068a005c923881d0662068414d40178032014c62f839d16da08d200ac01f001200640208015002e019c26380fb1262010c4ad4017802a007c02080f900a6002400c9493002e2d0c5dc806d16b5005e029801f01f2524c00a801f00320104002801709fe008c283803f18e9005600f8019008227fc07c8053001229cc0598bbd1976044ca498e3b04fe4f1c0a78791007e0052020c01f00a6201c18b8019001208d45b6839d012a33ea004c005195e014c00280af000a01044698045001210640d9801f152200fc57b400980f6014c02280050082234c02785b501c22bb402885ed29ba30ac3f1800926aa2baa004c005008201142b38c2b0bc2234c73194dd03d2395c45081f70832066c343826d04ca0214037810100120882037c19f2a6d01460228053000a013c28580e115da106429186e9003e12b4549851100862aaa027c005015e011e0fb810d03b207a2022c0050032208a020c01900a6012c04b40358cca01bc99f4019803208dc2bc8687003e03e405d801b00a61a5c2f18133008a16ec2d88147243251ec5c28d7f18f615b490b83410542171c01a804104f60142022c507008a007c00c801b00a61a5c09980bb0af2013c2dd837900863712022c0190036014c34b81330a0e16ec60c40339062008a015c4f500450066113801f008a00ac00c8047038e16ec2d8833328f60ae43b48775258e00cc5e78d7f18aa0cec8ee92af05be465c28084730da500ce022802b00a6006402385bb28f6071c19982b90e2e209c34587690eea16c42bc852f00660de40218f628067141c27f8f6300662e12023c019028d011600c85bb0ac1) (q (ReplayFast.packedGroup 6 0x7140bf827d03060614370846108ca14d428e40098682000415085f90bea17b400492210e8e002c3c88c3f187a0d5404f85df28cd00261a082a10bfa19b42cc80090f021dfc91387470f1e53a41ab82890041002633685fd000201642cc8047006a013c07d9449001208e47c7404f8cda17f400080590b32011c1a082a10bf217d42f6807324ce002461f8c3d009e027c2ef9467027d0026285834105424cbc503814d0f1e204ca7684590011013e61f80c31841011e15082b900fe52a4a14938b0ed205fc13e92c70daa02e424881730326062c274845d265e3052010c34105421e0438d877f244e1d3441d878f246a02d4933835700420d52005c7770e8e493c3bf8791034500062fc85f50bda0004005808701c2013a005c04d00da46840234001854217d4336834100ca015c000800b01122174a548747039e1e4439d829f06a901962f685f50bf204c4097809906820a842fe866d00ca4884a74859901da04dc28580a50f1e204c22c84a0814b0d5c052835482630a842fc85fd0bea19b42f68131026504de8b180a51f1d04c60268341006a03844868861026104ce1a08035026604dc8d0890f10c604c209bc035068223c409889bc826700d41a089cb11f604c60328ef8825f04bc6f48a5b2342376a097c04d01c2295a052c17b01490196373874710761e4435a835700ca0d52039c2a1106620d441d924f0e8e1c7415d92ed29d100f601e8072807300e40394127a4a201ca085c20f00e503de1058072819308540394035806a01ca006c55501ee070c0e480a7024e071c1a082a10ce204bc02c800d10ba042c5aa87770bea17e43a18813050e3a4c3af87670eca15f400a93990e0214d423c84dd0a121e1c064412f814e03dc0bf82a102c205ac7f186db0a6a20cc41a8197249e1d1c3c5412782fe0a84338843f0a264b6c4198835249e204c3a3923529d204540c387351ffd03de2aa8341054219c4a1492671de23b848b181c3038e0724419817b014e493c91a8289030e1d8407b401d80fe50a4a5489b7271605fc02b801c82432e4c06a8a98823f02b46c1411d9b8a16bc6d940b3815a1532039c0b300a500ce0198aa100e5045e04b80af021b02b4029401380260432084c01302a9001e7308006820b004c4d940ff80262cf207ad1df000d03beac5800681d74d2c00340e9a7f2001a073c34b000d03867f7800681bb55c400340db80262b0206ccf39000d032e74c8006818f004c5af40c59aae001a061d35d000d02ee924800681671a5400340afa45a001a056c6bd000d02ae33e8006813319ec00340978cf2001a04ac0131969024e0098b508123004c288408f802606ca046c0131579022e0098c76810f004c65b408580262542041c01312b50206009895880fb004c4b1407b80262b1a03cc013159501d60098ac480e7004c566406d80263312030c013151501760098b5a80b7004c5b0404f80262852025c0131201011e0098a18808b004c5ac4043802622d2020c01317c900fe0038e9b020900f60d380068073001c105807c806b0c6c003403380262a24551402b9d36001a012c013069d008e7c28006803707ac026800516010066336866f0399005e0a88f76800f001c009c01900a5004622d866f0da9001e0a08005006a006c01e81370096004c02380030d8e037419b801b010e001c00b833d0a02004404b802b004a20cc6d48022804b0cf406e802b0f1e20cc012402b8efe200411286072a2d00962b6833d0bc61a5c53a94e304f60634011843701de039c041802b01ea049a00dc013008e1a5c04380350096001c00b808500f60094063833d066e178c00186c709fe006c0c6829b0f1e20cc53a8c9d04f6025c340856d004636a407780e7086e00ac090808301ea52c2011c08f29a219bc786401b867a00ca009c087006a001c009801b00f6009406384ff067a0cdc02980230067432481f814d019a035488a80ac80470cf40c6829b1066327473680970cde00cc03c401b8a0e004e01180b3000e17c40438035009e006c042804301160cdc280805300ea00cc047866f0025008e0438035000e008c027801b010a010c04582a3066e17a409e827b03960752011c0070b8e021c01a850700f60094063806d09fe510c0a685e901d603a49658022806b021c003827f01c204dc19e82a3163a077c0e081c7008e47fc05940078096001a00bc0e10096032c09b808d007e005c01a81b3008a19c4029852f00820cdc039805b04f60a0c01c822500ba011c04c81fb031a514201ccc95292e1e043bf80390e8e1e3ca748c4529c501762f18789015e2cda02dd35f1566096c9dc8047044a0c3c04b40418086175402e827f2766016a01fc04b023a012c07081370082047c04082b5018a19c428380c7007e0174aae81bd0166011c11285e1015d0106040808d009604dc07080cb023a047c19b80530a06141c020806100e6033406a80d1015a067c88a829b029a1ddc419805f027600eca749267050617dc0e940738ce20cdc11b81b9207e1da40c691e50eea4b1c0fd8c9d20c9016e05981c104b6011c2f0805a8097014c048804b012a010a025c091006a0014027804b01661b040438073038e006c27c8b1d008e09ec2ef82fd24d60422048c00501b6021c03980910ede1da438691e5258e04c402580b30a0e13fc07181330082031c0e384f90afe) (ReplayFast.packedGroup 6 0x7c7b583ff016206b2006c08f0a0e0212004d007000f001401180090026002c0148053015a0114056800d01aa2e6c1508777249e0ae40e087fb1b2203cc6e281131b7604748ff800701d2043c6e08609025a17a497b93d120f208f45294029801a002406a80131736002c6c8805b011d004e004800d01aa004c0148b97001a002406a808f00e64b6c00081171b6d00a602980130012003406a808f015a00ac0628029054201cc7f1821f039900a6047811302420004a6b810f022a048c88482772231004e004800d01aa036a004c0090026008c03080651521004e00482d30065002600680430012063400580530196198c0098029007200f42f687c0807b00a408c811305a6043c23e811715fa0004012910c8073023c257809080532c142578b0c8027010c169802500a6044c004804305a6002c087818d221203cc02c8b0d1612535c01f40098016014c02182d3001a03340898009021e12ca004c11300860b4c004806b0216032406586490c9a0314056800d019a1534a038ff30fb603e4196802500de00a40df822f04e2075c02e8b248013004c029802b0226010c169810f01e6006c16980088027014c015801b0026044c02182d3001a03345848055021e073404880fd160e00f40fc8039036e09fc4f0401b801e040c57a40138226014c015804305a6043c08b80131652006c58640138086014c01581170092018c000833f0026036402b4063822e06340318d9b0025018e08982d3021e063400d94d70121006e079801a80932cc45928b090002040407981111d8d010e02180231521010e011936e801b010c01180050092014c01580050046010c0318aed006632bca13800d16022bd473688350e8e033c554400d80a600ac0028023008600340318aed006632bc0028023284e141c57184ff01c6141c257845b01e61b7c28c851b15de023443680ef1cda4d7c57488350506007c204831e80cb141c9448af280c7014c06c800d808604d4002800d0086018c03a89e7164609fc02980cb00ba02ac12d8a9680c716bc029805d819603140558b2900f6015c54c4059800a008c03080f3012100360028043008e010c011800d00934dbc548400d8092010c0068053018a015e02b827f0551015e12d8aea8093010c6574047811e141c046401b8202444a006c0530046010c2bc802b0226001400d80491662003403c40438046011c021808f0a0e024a023c0530046018c02e8057008e010c03280590a0e27c2032c5071671018e02e80570086141c27f80e301de008c5bf80c50b5e2e0202ec0570086008c49040578016011c021802300ad016678480de80af2e5c5c5866f01b62cec2bb81b9044a1da492791e50f1e1acc736929d01be17b45ca8b932a2e27ca023c04300462612021c2a1008e023c02b804300160244079867708b612bc1a387230f9204a40958497093205fc050843b02da1c1427f85030a3d015e023808f00ae1da4a1940578ce2011c04782a10eea1f1c02b80530056024400880f31df2046c22d8347092e0d240d784990e4614642cd8129025602840b14057808e023c2578020808f48d43b4924f0eea1e3c0238059008e015c25780530a0e00ac6a5405ba472307202cd4e90682063a023c04700af48d43b4877500a600ac02b80f3247253a460e405780a614bc91a924f0f1e1da43ba91e51b22363446394e9051619c4933834124464a7402780f10a2e13740d78162808f48d43b887150ed21dd415084ff00a6140c0158047090618cc22d885d17e2013e91a924f0f1e1da43ba91e529d2499c96d834101e210fc1aa80a306ad011e23b8053015a48d43b887250ed21f1c3ba82a1013602bc331804701e64ed408d8499025204ac21d819105c1011e029802b17e1011604b80ae8083113409383f6800300042fc802321ba17b40208047004600042fa86688083008c00085f5008a010400a8bb88083010400080230bea011402485f9178e17b445091ff044a0704a4b8b48808b013401180010bf2013c00a8bb6808300042fa80230082016c026801500b9010600085f50b1e17b401180c700b6177c31280930a0a0112000c005008200042fa80790bf22bb4027c5df013e17b4a984041801600040028035005a01041a085f5009e2c2402980f302060404038831f0a161e441ab818d0165013e00080050bf22bb41a085ed013e177c31380f704d20862020c0010bf2001457685f50bda00d40058041008f177c312805280832c04006c2d3005a2c240798341095e043c004c025221100062ca8001054200241a0922100ce1ddc3a3924f0f224cfc0068354801300042aa82a10cda002416e87771026023c22d8020801300040048555054217d433685ed0212023c061809108b6204c3bb811b01c200d4025400980020a849a0876f0ed21c343ba91490a1a16549108477011d000600480010bea021c2fc80dd01290086048800b8056014a004c0010bea17e4026806d0bda228411280090ed24b1ca2480408013018c99f40018bf217d42c78009006a002c1508769244e1dd400092208017013499f81c123fe272ca19812c800319b42fe800100b216640f9800b29d20d043c8883506ae0d54933827d02fe0a8429a8021246a1da436a849109ba062a010c1150331002e1a082a10eee1b9c3a3924f102620ec3c8933f246a02d4933835706aa))) (q (ReplayFast.packedGroup 5 0x303c3e589128003001c05d8647013e039c005801b004600d400980011336014c079844d181e01046b38a530c32043c1fb8271019200dc5344001811e155400080170011007600585550036001c01a8013003a007c013808f13360004004c9b70042071c22f8009120d009e003801f0aaa0a8401a802700fa014c0088c0f0ed24d040254027803e116c2aa802108b600d43e5810712250086000943d28b1007e04f80e7006a170a00ec007013e039c005801b0cea008c009801d01aa009c048801728661da43ba80ff013e039c04882a1004600d416f92411baa303c6b393790bbe30940698dec803b001c04f80e70016004c00d82a10046023c00b8d9101b63be43bb924f2682041c529400b8036001c04f800d004600d4009800b01ce007c0108029004e0072014cddf002e0242013c0d50cea0a8422d80f3068e1c8c3bb87c9025604a477c811b092e126405083b702ea4c3ca51802f0062049415e40218cea0a844c889c10106212408289a100024ee496d8b5508b620cc41a883b03e650f492787470e961c742ad859b246a03041ab849501ae034405385190309007e1508007003e26444e08083020a2684254831313621e34123401f8072005c6d984af1bbd002e006801f0016003c02981030056361a00fc01300360a840068023006a27040418105000226dc9dc92db16aa070413d8833107607c4927871d043a48d41ab8f79019a06340b7814d007603ea005c01b001a004c005801d811e005c6d9400b8026006c006801d003e002c6ef401f8026006c00e80170041007633a82a108b603cc0808347004d006e011800d074e001c011801b173619b4000801500462e6c0478053197a0634a288b3a8037008c01a8013003a071c00d839b1712024c336800125862ce200ec007003a008c0298507181e27c200ec007004600d400980bd0036141c27f800913e1006e028869e802f0004ac7401380a6001c0268013002e0ea401a802d0056006c0118033004a46ca009c053000e030c01a802d0046011c2268c0f0082359c13b86192af20fdc138818d01924a4c0198d6513ae27ac4ec80bf13c1003602680068013038c07a4007806a001c0ab800900a614bc0068007000a00b400f80230026070400e88ff04fe2c7407d40138046001c009800d0012007c8ff802901ca515c3d540298d92265200fc01300a6543c32780ee801b001c00640138012001c002802d00460034029802b02ae02a4297801312f224ac4bd884305420d04338845b00be4ecc40989050aae03644c140138a5e141c496884513160a841a08671003a017c9d981c9249e1fec483923501b2265405b85af00d2) (q (ReplayFast.packedGroup 3 0x264a001c00b000236ec6d580090026008c5c9958f0bda000c0708a4d038e52a402980f300560732001c009000236ec5c983411b56004c6db812d2766000c526400b804600d400980090002004400788ef1376002c5da400f8002217c1d4800900220d0405e8035000200948d9800f19d5002e06a807709fe002a008c0010ef1000e086800280170274027400980a6023c00080c50a0e022a000c00b002a002c00d8007013e004c073801d0002024400f80171b2213046ea8c0f14be4d1c6a54001803a002c2aa801300360a840038035000212bc22d84a900120044010876901024d04607804a8013001c01a80131372) (ReplayFast.packedGroup 1 0x1400481170002000c45f8053000e030c22680eb0032047c6b380412af217b40c6945122c62d12000c0050001000e002800d022e00040058003006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39662 : (runProg 6 (evenMask 217) (s39662,get4 s39662 0) p39662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h79 h84 h87 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R Z6727 u108 108),(R u1 Z3 1)⟩,⟨(R u87 (R u84 Z950 84) 87),(R Z5222 u93 93),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z1879,(R (R Z5535 u93 93) u102 102),Z1879,Z1879⟩,⟨Z2852,Z5829,Z2852,Z2852⟩⟩,⟨⟨(R Z272 u14 14),(R Z4331 u106 106),(R Z6925 u99 99),(R Z272 u14 14)⟩,⟨Z1198,(R Z5309 u127 127),Z1198,Z1198⟩,⟨(R u46 Z2154 46),(R Z5608 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3059 121),Z6026,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,Z4771,(R Z7244 u108 108),Z522⟩,⟨Z1424,(R Z5379 u106 106),Z1424,Z1424⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5678,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3382,Z6244,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4854 u102 102),(R (R Z7693 u28 28) u108 108),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5459 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,(R (R Z5752 u102 102) u127 127),Z2596,Z2596⟩,⟨Z3593,(R Z6478 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R Z6789 u108 108),(R u65 Z23 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5248 u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1928,(R Z5553 u93 93),Z1928,Z1928⟩,⟨Z2920,Z5847,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z339 7),(R Z4407 u93 93),Z6983,(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5326 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),Z5627,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3200 126),Z6080,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,Z4797,Z7337,Z557⟩,⟨Z1461,Z5406,Z1461,Z1461⟩,⟨Z2427,Z5700,Z2427,Z2427⟩,⟨Z3430,(R Z6310 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z800 78),Z4870,(R (R Z7751 u28 28) u99 99),(R u78 Z800 78)⟩,⟨Z1735,(R Z5480 u127 127),Z1735,Z1735⟩,⟨Z2657,(R Z5769 u106 106),Z2657,Z2657⟩,⟨Z3641,Z6530,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3999,(R Z6870 u108 108),(R u65 Z63 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5266 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R Z5575 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2951 121),Z5864,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4535 u102 102),(R Z7033 u108 108),(R u65 Z422 65)⟩,⟨Z1316,Z5343,Z1316,Z1316⟩,⟨Z2255,Z5645,Z2255,Z2255⟩,⟨(R u126 Z3304 126),Z6128,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z593,(R (R Z4816 u93 93) u106 106),Z7538,Z593⟩,⟨Z1560,(R Z5424 u93 93),Z1560,Z1560⟩,⟨Z2488,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2488,Z2488⟩,⟨Z3500,Z6360,Z3500,Z3500⟩⟩,⟨⟨Z864,(R Z4893 u127 127),Z7790,Z864⟩,⟨Z1791,Z5500,Z1791,Z1791⟩,⟨(R u52 Z2683 52),(R (R Z5785 u106 106) u127 127),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3701,Z6570,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z163,Z4229,(R Z6897 u108 108),Z163⟩,⟨Z1126,Z5286,Z1126,Z1126⟩,⟨(R u57 Z2097 57),Z5591,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5980,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4611,Z7151,(R u78 Z472 78)⟩,⟨(R Z1365 u28 28),(R (R Z5363 u102 102) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2299 46),(R Z5661 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3333,Z6180,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z681 78),Z4836,(R Z7612 u99 99),(R u78 Z681 78)⟩,⟨Z1638,Z5440,Z1638,Z1638⟩,⟨(R u57 Z2525 57),(R Z5735 u102 102),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3547,(R Z6424 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z903 84),Z5199,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,(R Z5516 u93 93),Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z5807,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3755,(R (R Z6640 u99 99) u108 108),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3825,Z6739,(R u1 Z9 1)⟩,⟨(R u84 Z999 84),(R Z5229 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R (R Z5539 u93 93) u102 102),Z1893,Z1893⟩,⟨(R (R Z2872 u103 103) u127 127),Z5835,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),Z4347,Z6940,(R u7 Z303 7)⟩,⟨(R Z1206 u23 23),(R Z5313 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2193,(R Z5612 u106 106),Z2193,Z2193⟩,⟨(R u52 Z3079 52),Z6044,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4775,(R Z7261 u108 108),(R (R Z540 u67 67) u79 79)⟩,⟨(R u84 Z1429 84),Z5387,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z5688,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3388,Z6260,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4858 u102 102) u127 127),(R Z7708 u108 108),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R Z5463 u102 102) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),(R Z5756 u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3609,Z6492,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3866,Z6830,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1044 u23 23),Z5252,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u46 Z1939 46),(R Z5560 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2927 u116 116),(R Z5852 u127 127),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4427 u102 102),(R (R Z6997 u28 28) u108 108),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R (R Z5330 u93 93) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R Z5631 u127 127),Z2243,Z2243⟩,⟨(R u126 Z3206 126),Z6092,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4801,(R (R Z7379 u99 99) u108 108),(R Z569 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5411 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z5704 u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3443,Z6320,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4874,(R Z7762 u28 28),(R u1 Z814 1)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5485,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z5773 u106 106) u127 127),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3647,(R Z6538 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,Z6885,(R u65 Z67 65)⟩,⟨Z1103,(R Z5270 u106 106),Z1103,Z1103⟩,⟨Z2053,(R Z5579 u93 93),Z2053,Z2053⟩,⟨(R u121 Z2955 121),(R Z5868 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4555 u106 106),Z7044,(R u65 Z431 65)⟩,⟨Z1336,Z5348,Z1336,Z1336⟩,⟨Z2259,(R Z5649 u127 127),Z2259,Z2259⟩,⟨Z3317,Z6138,Z3317,Z3317⟩⟩,⟨⟨(R Z597 u108 108),(R Z4823 u93 93),(R Z7584 u108 108),(R Z597 u108 108)⟩,⟨Z1572,(R Z5428 u93 93),Z1572,Z1572⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5723 u102 102),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3506,Z6380,Z3506,Z3506⟩⟩,⟨⟨Z884,(R Z4897 u127 127),(R (R Z7799 u99 99) u108 108),Z884⟩,⟨(R u52 Z1821 52),Z5504,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2735,Z5790,Z2735,Z2735⟩,⟨Z3718,Z6584,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4255,Z6904,(R u84 Z181 84)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5296,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u121 Z2121 121),Z5596,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R Z5992 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4637,Z7191,(R u78 Z483 78)⟩,⟨Z1375,(R Z5367 u102 102),Z1375,Z1375⟩,⟨Z2308,(R Z5665 u106 106),Z2308,Z2308⟩,⟨Z3341,(R Z6194 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z690 78),Z4840,(R Z7643 u28 28),(R u78 Z690 78)⟩,⟨Z1644,(R Z5444 u106 106),Z1644,Z1644⟩,⟨(R u121 Z2541 121),(R Z5739 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z6434 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z908,Z5206,Z908,Z908⟩,⟨(R u52 Z1837 52),(R (R Z5520 u93 93) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2816 126),Z5811,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3774,Z6656,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z6754 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z1007 84),(R Z5236 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z5543 u93 93) u106 106),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2888,Z5839,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z310 7),(R Z4375 u93 93),Z6965,(R u7 Z310 7)⟩,⟨(R u87 (R u84 Z1213 84) 87),(R Z5317 u106 106),(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,⟨Z2202,(R (R Z5616 u106 106) u127 127),Z2202,Z2202⟩,⟨(R Z3120 u108 108),Z6054,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4782,Z7267,(R (R Z545 u67 67) u79 79)⟩,⟨Z1433,Z5392,Z1433,Z1433⟩,⟨Z2407,(R Z5692 u127 127),Z2407,Z2407⟩,⟨Z3413,Z6276,Z3413,Z3413⟩⟩,⟨⟨Z775,(R Z4862 u106 106),(R Z7729 u108 108),Z775⟩,⟨(R Z1706 u99 99),(R Z5467 u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2617 52),(R (R Z5760 u106 106) u127 127),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3616,Z6502,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z6847 u28 28),(R u1 Z39 1)⟩,⟨(R u87 Z1053 87),(R Z5257 u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u7 Z1986 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z5856 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4455,(R Z7016 u99 99),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5335 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z5636,Z2247,Z2247⟩,⟨(R (R Z3232 u61 61) u64 64),Z6108,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z574,Z4807,(R (R Z7449 u28 28) u108 108),Z574⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5416 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u46 Z2455 46),(R (R Z5708 u102 102) u106 106),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3469,(R Z6334 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z827 1),Z4883,Z7771,(R u1 Z827 1)⟩,⟨Z1771,Z5490,Z1771,Z1771⟩,⟨(R u52 Z2668 52),(R Z5777 u106 106),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3663,(R Z6548 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,Z6889,(R u65 Z71 65)⟩,⟨Z1112,(R Z5275 u106 106),Z1112,Z1112⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5583 u93 93) u127 127),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2959 121),Z5956,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z450,(R Z4571 u106 106),(R Z7078 u108 108),Z450⟩,⟨Z1340,(R Z5353 u106 106),Z1340,Z1340⟩,⟨Z2263,(R (R Z5653 u102 102) u106 106),Z2263,Z2263⟩,⟨Z3321,Z6152,Z3321,Z3321⟩⟩,⟨⟨(R Z620 u14 14),(R Z4827 u102 102),(R Z7591 u28 28),(R Z620 u14 14)⟩,⟨Z1606,(R Z5432 u102 102),Z1606,Z1606⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5727 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3522,Z6400,Z3522,Z3522⟩⟩,⟨⟨(R Z888 u20 20),Z4901,(R (R Z7823 u99 99) u108 108),(R Z888 u20 20)⟩,⟨Z1825,(R Z5508 u127 127),Z1825,Z1825⟩,⟨(R (R Z2744 u54 54) u61 61),Z5799,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3727,Z6600,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4275 u106 106),(R Z6910 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5301,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2128 121),(R Z5600 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6000,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z499,Z4681,Z7203,Z499⟩,⟨Z1389,(R Z5371 u102 102),Z1389,Z1389⟩,⟨Z2336,(R Z5669 u106 106),Z2336,Z2336⟩,⟨Z3355,Z6212,Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4845,Z7659,(R (R u78 Z701 78) u110 110)⟩,⟨Z1653,Z5451,Z1653,Z1653⟩,⟨(R u121 Z2548 121),(R Z5743 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z6448,Z3569,Z3569⟩⟩,⟨⟨Z917,(R Z5211 u102 102),Z917,Z917⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5526 u93 93),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2827,(R Z5815 u127 127),Z2827,Z2827⟩,⟨Z3782,(R Z6676 u108 108),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R Z6775 u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),Z5244,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1922 u69 69) u102 102),(R (R Z5548 u93 93) u106 106),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨Z2908,Z5843,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z335 7),(R Z4391 u93 93),(R Z6975 u99 99),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),Z5322,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2213,Z5623,Z2213,Z2213⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6064 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z550,Z4790,(R Z7289 u108 108),Z550⟩,⟨(R u84 Z1438 84),Z5400,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2418,Z5696,Z2418,Z2418⟩,⟨Z3424,Z6296,Z3424,Z3424⟩⟩,⟨⟨(R Z782 u14 14),(R Z4866 u106 106),(R (R Z7737 u28 28) u108 108),(R Z782 u14 14)⟩,⟨Z1726,(R Z5471 u106 106),Z1726,Z1726⟩,⟨Z2626,(R Z5765 u106 106),Z2626,Z2626⟩,⟨Z3620,Z6516,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z6856 u99 99),(R u1 Z43 1)⟩,⟨Z1077,(R Z5261 u102 102),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5569 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z5860,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4473 u106 106),(R Z7023 u108 108),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5339 u93 93) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2251,Z5641,Z2251,Z2251⟩,⟨(R Z3237 u61 61),Z6116,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z580,(R Z4812 u127 127),Z7513,Z580⟩,⟨Z1553,(R (R Z5420 u93 93) u102 102),Z1553,Z1553⟩,⟨Z2461,(R (R Z5712 u102 102) u106 106),Z2461,Z2461⟩,⟨Z3488,Z6352,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z849 65),(R Z4888 u127 127),(R Z7779 u99 99),(R u65 Z849 65)⟩,⟨Z1787,Z5496,Z1787,Z1787⟩,⟨(R u52 Z2674 52),(R Z5781 u106 106),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3690,(R (R Z6556 u28 28) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4207,Z6893,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z5280,Z1121,Z1121⟩,⟨Z2083,(R Z5587 u102 102),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z5968,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4591,Z7119,(R Z461 u14 14)⟩,⟨Z1361,Z5358,Z1361,Z1361⟩,⟨Z2268,(R Z5657 u102 102),Z2268,Z2268⟩,⟨Z3325,Z6168,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z632 78),Z4831,(R Z7596 u28 28),(R u78 Z632 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5436,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R (R Z5731 u102 102) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,(R Z6412 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u84 Z894 84),(R Z5194 u93 93),(R Z7839 u108 108),(R u84 Z894 84)⟩,⟨Z1829,(R Z5512 u93 93),Z1829,Z1829⟩,⟨Z2769,Z5803,Z2769,Z2769⟩,⟨Z3750,(R Z6632 u99 99),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z247,Z4303,Z6916,Z247⟩,⟨(R u87 Z1177 87),Z5305,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u46 Z2143 46),(R Z5604 u102 102),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3046 121),Z6012,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,Z4697,Z7227,Z515⟩,⟨Z1393,(R Z5375 u106 106),Z1393,Z1393⟩,⟨(R Z2345 u110 110),Z5673,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,Z6224,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4849 u102 102) u106 106),(R Z7682 u108 108),(R u7 Z707 7)⟩,⟨Z1657,(R Z5455 u102 102),Z1657,Z1657⟩,⟨Z2560,(R Z5747 u102 102),Z2560,Z2560⟩,⟨Z3575,Z6460,Z3575,Z3575⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z5218,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5531 u93 93) u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2836,Z5823,Z2836,Z2836⟩,⟨Z3801,(R Z6698 u108 108),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,Z6731,(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R (R Z5224 u93 93) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1883,(R (R Z5536 u93 93) u102 102),Z1883,Z1883⟩,⟨(R u87 Z2855 87),(R Z5831 u127 127),(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u78 Z290 78),Z4339,Z6926,(R u78 Z290 78)⟩,⟨Z1202,Z5310,Z1202,Z1202⟩,⟨(R Z2160 u58 58),(R Z5609 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3060 121),Z6028,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z523,Z4772,(R Z7248 u28 28),Z523⟩,⟨(R u84 Z1425 84),(R Z5380 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5679 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3384,Z6248,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4855 u102 102),(R Z7696 u28 28),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5460 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,(R Z5753 u106 106),Z2605,Z2605⟩,⟨Z3594,(R Z6480 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R Z6808 u28 28),(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5249,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1931,(R Z5556 u93 93),Z1931,Z1931⟩,⟨Z2924,(R Z5849 u127 127),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z340 7),(R Z4409 u93 93),Z6986,(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5327 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5628,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 Z3201 126),Z6084,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z559,(R Z4798 u127 127),(R Z7339 u108 108),Z559⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5407 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,(R Z5701 u127 127),Z2428,Z2428⟩,⟨Z3433,(R Z6312 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z803,Z4871,(R (R Z7753 u28 28) u99 99),Z803⟩,⟨Z1736,Z5482,Z1736,Z1736⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5770 u106 106),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3642,Z6532,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4005 u102 102),(R Z6874 u108 108),(R u65 Z64 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5267 u102 102) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2042,(R (R Z5576 u93 93) u127 127),Z2042,Z2042⟩,⟨(R u121 Z2952 121),(R Z5865 u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4545 u102 102),Z7035,(R u65 Z424 65)⟩,⟨Z1317,Z5344,Z1317,Z1317⟩,⟨Z2256,(R Z5646 u127 127),Z2256,Z2256⟩,⟨(R u126 Z3305 126),(R Z6130 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4818 u93 93),(R Z7568 u28 28),(R Z594 u108 108)⟩,⟨Z1563,(R Z5425 u93 93),Z1563,Z1563⟩,⟨Z2489,(R Z5719 u102 102),Z2489,Z2489⟩,⟨Z3501,(R Z6364 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z873,Z4894,(R Z7791 u108 108),Z873⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z5786 u106 106),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3708,Z6572,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4241,Z6898,(R Z164 u20 20)⟩,⟨Z1128,Z5287,Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z5592,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,Z5984,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z477 78),(R Z4619 u127 127),Z7176,(R u78 Z477 78)⟩,⟨(R Z1366 u28 28),(R Z5364 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2300 46),(R (R Z5662 u102 102) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3335,Z6184,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z683 78),(R Z4837 u127 127),Z7622,(R u78 Z683 78)⟩,⟨Z1639,Z5441,Z1639,Z1639⟩,⟨Z2530,(R Z5736 u102 102),Z2530,Z2530⟩,⟨Z3548,Z6428,Z3548,Z3548⟩⟩,⟨⟨(R u84 Z904 84),Z5200,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1834 52),(R Z5517 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2807 126),Z5808,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3756,(R Z6644 u99 99),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3827,(R Z6744 u108 108),(R u1 Z10 1)⟩,⟨(R u84 Z1001 84),(R Z5231 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1894,(R (R Z5540 u93 93) u102 102),Z1894,Z1894⟩,⟨Z2878,(R Z5836 u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z304 7),Z4355,Z6950,(R u7 Z304 7)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5314,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2194,(R Z5613 u106 106),Z2194,Z2194⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6046,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4777,Z7262,(R (R Z541 u67 67) u79 79)⟩,⟨Z1430,Z5388,Z1430,Z1430⟩,⟨Z2401,Z5689,Z2401,Z2401⟩,⟨Z3390,Z6264,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z4859 u106 106),(R (R Z7714 u99 99) u108 108),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5464 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R Z5757 u106 106),Z2611,Z2611⟩,⟨Z3613,(R Z6494 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z6835 u108 108),(R u1 Z36 1)⟩,⟨(R Z1046 u23 23),Z5253,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1947 u54 54),(R Z5561 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2928,Z5853,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z344 7),(R Z4431 u106 106),(R Z7000 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R Z5331 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,Z5632,Z2244,Z2244⟩,⟨(R u126 Z3208 126),Z6100,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4802 u102 102),(R Z7413 u28 28),(R Z570 u28 28)⟩,⟨(R Z1473 u61 61),Z5412,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5705,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3445,(R Z6324 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R Z4875 u127 127),(R (R Z7763 u28 28) u108 108),(R u1 Z817 1)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5487 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5774 u106 106),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3649,(R (R Z6542 u28 28) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,Z6886,(R u65 Z68 65)⟩,⟨Z1105,(R Z5271 u106 106),Z1105,Z1105⟩,⟨Z2055,(R (R Z5580 u93 93) u127 127),Z2055,Z2055⟩,⟨(R u121 Z2956 121),Z5869,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4565 u106 106),(R Z7049 u108 108),Z436⟩,⟨Z1337,Z5349,Z1337,Z1337⟩,⟨Z2260,Z5650,Z2260,Z2260⟩,⟨Z3318,(R Z6142 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z598 u108 108),(R Z4824 u93 93),(R Z7588 u28 28),(R Z598 u108 108)⟩,⟨(R Z1574 u23 23),(R Z5429 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z5724 u102 102) u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3517,(R Z6386 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z885 u20 20),Z4898,(R Z7808 u108 108),(R Z885 u20 20)⟩,⟨Z1822,(R Z5505 u127 127),Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),Z5793,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3719,(R Z6588 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4259 u93 93),Z6905,(R u84 Z183 84)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5298,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 Z2123 121),(R Z5597 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z5994,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4649,(R Z7192 u28 28),(R Z490 u106 106)⟩,⟨Z1379,(R Z5368 u102 102),Z1379,Z1379⟩,⟨Z2310,(R Z5666 u106 106),Z2310,Z2310⟩,⟨Z3351,(R Z6196 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z692 78),Z4842,(R (R Z7648 u28 28) u108 108),(R u78 Z692 78)⟩,⟨Z1646,Z5447,Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R Z5740 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z6436 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z909,(R Z5207 u127 127),Z909,Z909⟩,⟨(R u52 Z1838 52),(R (R Z5521 u93 93) u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2821 u102 102),Z5812,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3775,(R Z6660 u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,Z6755,(R u1 Z14 1)⟩,⟨(R u84 Z1008 84),(R Z5237 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z5544 u93 93) u106 106),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u52 Z2897 52),Z5840,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4379 u93 93) u102 102),(R Z6967 u108 108),(R u7 Z311 7)⟩,⟨(R u87 (R u84 Z1215 84) 87),Z5318,(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨Z2207,Z5617,Z2207,Z2207⟩,⟨(R (R Z3121 u108 108) u116 116),Z6056,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z546,(R Z4783 u127 127),(R (R Z7274 u99 99) u108 108),Z546⟩,⟨(R u84 Z1434 84),Z5394,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2409,Z5693,Z2409,Z2409⟩,⟨Z3415,(R Z6280 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z777,(R Z4863 u106 106),(R Z7733 u28 28),Z777⟩,⟨Z1712,(R Z5468 u106 106),Z1712,Z1712⟩,⟨(R u52 Z2619 52),(R Z5761 u106 106),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3617,Z6504,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z6848,(R u1 Z40 1)⟩,⟨Z1056,(R (R Z5258 u102 102) u106 106),Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R Z5566 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z5857,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4457,(R (R Z7018 u99 99) u108 108),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R Z5336 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2248,Z5638,Z2248,Z2248⟩,⟨(R (R Z3233 u61 61) u64 64),Z6110,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z575,Z4809,(R Z7491 u28 28),Z575⟩,⟨(R u126 Z1544 126),(R Z5417 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2456 46),(R (R Z5709 u102 102) u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3470,Z6340,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z843 65),Z4884,(R Z7772 u108 108),(R u65 Z843 65)⟩,⟨Z1773,Z5492,Z1773,Z1773⟩,⟨(R u52 Z2669 52),(R (R Z5778 u106 106) u127 127),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3670,(R Z6550 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z87,Z4191,Z6890,Z87⟩,⟨Z1114,(R (R Z5276 u106 106) u127 127),Z1114,Z1114⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5584 u93 93),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2960 121),Z5960,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z454,(R Z4577 u106 106),(R Z7097 u28 28),Z454⟩,⟨Z1341,Z5354,Z1341,Z1341⟩,⟨Z2264,(R Z5654 u102 102),Z2264,Z2264⟩,⟨Z3322,(R Z6154 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z621 u14 14),(R Z4828 u106 106),(R Z7592 u28 28),(R Z621 u14 14)⟩,⟨Z1614,(R Z5433 u106 106),Z1614,Z1614⟩,⟨Z2507,(R Z5728 u102 102),Z2507,Z2507⟩,⟨Z3524,Z6404,Z3524,Z3524⟩⟩,⟨⟨(R Z890 u20 20),(R Z4902 u127 127),(R (R Z7827 u99 99) u108 108),(R Z890 u20 20)⟩,⟨(R u52 Z1826 52),(R Z5509 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2757,Z5800,Z2757,Z2757⟩,⟨Z3729,(R Z6602 u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4283,Z6911,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5302 u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u46 Z2137 46),(R Z5601 u102 102),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3032 57),(R Z6002 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,Z4683,Z7204,Z503⟩,⟨Z1390,(R (R Z5372 u102 102) u127 127),Z1390,Z1390⟩,⟨Z2339,(R Z5670 u106 106),Z2339,Z2339⟩,⟨Z3357,Z6216,Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4846,Z7661,(R (R u78 Z702 78) u110 110)⟩,⟨Z1654,Z5452,Z1654,Z1654⟩,⟨(R u121 Z2550 121),(R Z5744 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z6450,Z3570,Z3570⟩⟩,⟨⟨Z932,(R Z5212 u106 106),Z932,Z932⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5527 u93 93),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2828,(R Z5816 u127 127),Z2828,Z2828⟩,⟨Z3783,Z6680,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z6782,(R u1 Z18 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5245,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5549 u93 93) u106 106),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2912,Z5844,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z336 7),(R Z4397 u93 93),Z6976,(R u7 Z336 7)⟩,⟨Z1223,Z5323,Z1223,Z1223⟩,⟨Z2234,(R Z5624 u127 127),Z2234,Z2234⟩,⟨(R u126 Z3195 126),Z6068,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z551,Z4793,(R Z7322 u28 28),Z551⟩,⟨(R u84 Z1440 84),Z5401,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2420,(R Z5697 u127 127),Z2420,Z2420⟩,⟨Z3425,Z6300,Z3425,Z3425⟩⟩,⟨⟨Z783,(R (R Z4867 u106 106) u127 127),(R Z7740 u28 28),Z783⟩,⟨Z1729,(R (R Z5472 u106 106) u127 127),Z1729,Z1729⟩,⟨Z2629,(R Z5766 u106 106),Z2629,Z2629⟩,⟨Z3632,(R Z6518 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R Z6859 u108 108),(R u1 Z44 1)⟩,⟨Z1079,(R Z5262 u102 102),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5572 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5861 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4475 u106 106),Z7024,(R u1 Z405 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5340,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2252,(R Z5642 u127 127),Z2252,Z2252⟩,⟨(R u126 Z3301 126),Z6120,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z583,(R Z4813 u93 93),(R Z7518 u108 108),Z583⟩,⟨Z1554,(R (R Z5421 u93 93) u106 106),Z1554,Z1554⟩,⟨Z2463,(R (R Z5713 u102 102) u106 106),Z2463,Z2463⟩,⟨Z3489,Z6354,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z854 65),Z4889,(R Z7781 u99 99),(R u65 Z854 65)⟩,⟨Z1788,Z5497,Z1788,Z1788⟩,⟨(R u52 Z2677 52),(R (R Z5782 u106 106) u127 127),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3691,(R Z6560 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4209 u102 102),(R Z6894 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z5282,Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z5588 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),Z5970,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4599,(R Z7128 u28 28),(R Z462 u14 14)⟩,⟨(R Z1362 u28 28),Z5360,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,(R Z5658 u102 102),Z2295,Z2295⟩,⟨Z3326,Z6172,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z4832,(R Z7598 u99 99),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R Z5732 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3531,Z6416,Z3531,Z3531⟩⟩,⟨⟨Z897,Z5196,(R Z7850 u108 108),Z897⟩,⟨(R u52 Z1830 52),(R Z5513 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2770,Z5804,Z2770,Z2770⟩,⟨Z3752,(R Z6634 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4311 u127 127),Z6919,(R Z268 u14 14)⟩,⟨Z1182,(R Z5306 u127 127),Z1182,Z1182⟩,⟨(R u46 Z2147 46),(R Z5605 u102 102),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3047 121),(R Z6014 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z517,Z4709,(R Z7234 u108 108),Z517⟩,⟨Z1421,(R Z5376 u106 106),Z1421,Z1421⟩,⟨(R Z2346 u110 110),Z5674,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3375,Z6232,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R Z4850 u102 102),(R Z7684 u108 108),(R u7 Z710 7)⟩,⟨Z1658,(R Z5456 u102 102),Z1658,Z1658⟩,⟨(R u52 Z2564 52),(R Z5748 u102 102),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3579,(R Z6468 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R Z943 u23 23),Z5219,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1871,(R (R (R Z5532 u93 93) u102 102) u106 106),Z1871,Z1871⟩,⟨Z2839,Z5824,Z2839,Z2839⟩,⟨Z3803,(R Z6700 u108 108),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z6733,(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R Z5227 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,(R (R Z5537 u93 93) u102 102),Z1885,Z1885⟩,⟨(R u87 Z2858 87),Z5832,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4343,(R Z6928 u108 108),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5311 u127 127),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2189,(R Z5610 u106 106),Z2189,Z2189⟩,⟨(R Z3069 u127 127),Z6036,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z529,(R Z4773 u102 102),(R (R Z7253 u28 28) u108 108),Z529⟩,⟨Z1427,(R (R Z5381 u106 106) u127 127),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5686 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3385,Z6252,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4856 u102 102),(R Z7701 u108 108),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),(R Z5461 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2607 u116 116),(R Z5754 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3596,Z6484,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z6823,(R u65 Z32 65)⟩,⟨Z1023,Z5250,Z1023,Z1023⟩,⟨(R u46 Z1933 46),(R (R Z5558 u93 93) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2925 u116 116),Z5850,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4411 u93 93),(R Z6988 u108 108),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z5328 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5629,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 Z3203 126),(R Z6086 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z561,(R Z4799 u93 93),Z7342,Z561⟩,⟨(R (R Z1470 u30 30) u61 61),Z5409,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5702,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3437,Z6316,Z3437,Z3437⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z4872,(R (R Z7755 u28 28) u108 108),(R (R Z809 u72 72) u79 79)⟩,⟨Z1741,Z5483,Z1741,Z1741⟩,⟨(R Z2661 u116 116),(R Z5771 u106 106),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3644,(R Z6534 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4009 u106 106),(R Z6878 u108 108),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5268 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2044,(R Z5577 u93 93),Z2044,Z2044⟩,⟨(R u121 Z2953 121),Z5866,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4547 u102 102),Z7038,(R u65 Z427 65)⟩,⟨Z1322,Z5346,Z1322,Z1322⟩,⟨Z2257,Z5647,Z2257,Z2257⟩,⟨(R u126 Z3306 126),(R Z6132 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4820 u93 93),(R Z7578 u28 28),(R Z595 u108 108)⟩,⟨Z1566,(R Z5426 u93 93),Z1566,Z1566⟩,⟨Z2490,(R Z5720 u102 102),Z2490,Z2490⟩,⟨Z3503,Z6368,Z3503,Z3503⟩⟩,⟨⟨Z881,Z4895,(R Z7793 u108 108),Z881⟩,⟨Z1819,(R Z5502 u127 127),Z1819,Z1819⟩,⟨(R u52 (R Z2692 u20 20) 52),(R (R Z5787 u106 106) u127 127),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3713,(R Z6576 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4243,Z6900,(R Z165 u20 20)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5289,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u57 Z2100 57),Z5593,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z5988,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4625,Z7179,(R u78 Z478 78)⟩,⟨Z1372,(R Z5365 u102 102),Z1372,Z1372⟩,⟨(R u46 Z2302 46),(R Z5663 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3337,Z6188,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z684 78),(R Z4838 u102 102),Z7634,(R u78 Z684 78)⟩,⟨Z1641,(R Z5442 u127 127),Z1641,Z1641⟩,⟨(R u121 Z2535 121),(R (R Z5737 u102 102) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z6430,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z905 84),Z5201,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u52 Z1835 52),(R Z5518 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2809 126),Z5809,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3757,(R Z6650 u99 99),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,Z6749,(R u1 Z11 1)⟩,⟨(R u84 Z1002 84),(R Z5232 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1897,Z1897⟩,⟨(R u52 Z2884 52),(R Z5837 u127 127),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4359,(R Z6955 u108 108),(R u7 Z306 7)⟩,⟨(R u87 (R u84 Z1209 84) 87),Z5315,(R u87 (R u84 Z1209 84) 87),(R u87 (R u84 Z1209 84) 87)⟩,⟨Z2196,(R Z5614 u106 106),Z2196,Z2196⟩,⟨(R (R Z3118 u108 108) u116 116),Z6048,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z543 u67 67),Z4778,Z7264,(R Z543 u67 67)⟩,⟨(R u84 Z1431 84),(R Z5389 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,Z5690,Z2402,Z2402⟩,⟨Z3397,(R Z6268 u99 99),Z3397,Z3397⟩⟩,⟨⟨Z758,(R Z4860 u106 106),(R Z7719 u108 108),Z758⟩,⟨(R u65 Z1703 65),(R Z5465 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z5758 u106 106),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3614,(R Z6496 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z6839 u28 28),(R u1 Z37 1)⟩,⟨(R Z1049 u23 23),Z5255,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1981 7),(R Z5562 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2929 u116 116),Z5854,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z360,Z4435,Z7003,Z360⟩,⟨(R u121 Z1271 121),(R Z5332 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,Z5633,Z2245,Z2245⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6102,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4803 u106 106),Z7428,(R Z571 u28 28)⟩,⟨(R u126 Z1539 126),(R Z5414 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z5706 u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3446,Z6328,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),Z4877,(R (R Z7765 u28 28) u108 108),(R u1 Z823 1)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5488,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2665 u99 99),(R Z5775 u106 106),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3651,(R (R Z6544 u28 28) u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,Z6887,(R u65 Z69 65)⟩,⟨Z1106,(R Z5272 u106 106),Z1106,Z1106⟩,⟨Z2073,(R Z5581 u93 93),Z2073,Z2073⟩,⟨(R u121 Z2957 121),(R Z5871 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4567 u106 106),(R Z7064 u108 108),Z440⟩,⟨Z1338,(R Z5351 u127 127),Z1338,Z1338⟩,⟨Z2261,(R Z5651 u127 127),Z2261,Z2261⟩,⟨Z3319,(R Z6144 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4825 u93 93) u127 127),(R Z7589 u28 28),Z599⟩,⟨(R u87 Z1584 87),(R (R Z5430 u93 93) u127 127),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5725 u102 102),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3519,Z6392,Z3519,Z3519⟩⟩,⟨⟨(R Z886 u20 20),Z4899,(R (R Z7819 u99 99) u108 108),(R Z886 u20 20)⟩,⟨Z1823,Z5506,Z1823,Z1823⟩,⟨(R (R Z2741 u54 54) u61 61),Z5794,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3722,Z6592,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4269 u102 102),Z6906,(R u84 Z187 84)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5299,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2125 121),(R (R Z5598 u102 102) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z5996,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,Z4651,Z7193,Z493⟩,⟨Z1386,(R Z5369 u102 102),Z1386,Z1386⟩,⟨Z2332,(R Z5667 u106 106),Z2332,Z2332⟩,⟨Z3352,Z6200,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z695 78),Z4843,(R Z7651 u28 28),(R u78 Z695 78)⟩,⟨Z1649,Z5448,Z1649,Z1649⟩,⟨(R u121 Z2544 121),(R Z5741 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,Z6440,Z3566,Z3566⟩⟩,⟨⟨Z910,(R Z5208 u93 93),Z910,Z910⟩,⟨Z1857,(R (R Z5522 u93 93) u106 106),Z1857,Z1857⟩,⟨Z2825,(R Z5813 u127 127),Z2825,Z2825⟩,⟨Z3776,Z6664,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R Z6757 u99 99),(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),Z5241,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R Z5545 u93 93) u106 106),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5841,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4383 u93 93) u106 106),Z6968,(R u7 Z315 7)⟩,⟨(R u87 Z1217 87),Z5319,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2210,Z5618,Z2210,Z2210⟩,⟨(R (R Z3123 u108 108) u116 116),Z6058,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z547,(R Z4788 u102 102),Z7278,Z547⟩,⟨(R u84 Z1435 84),Z5397,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2413,Z5694,Z2413,Z2413⟩,⟨Z3417,Z6284,Z3417,Z3417⟩⟩,⟨⟨(R Z779 u14 14),(R Z4864 u106 106),(R (R Z7734 u28 28) u99 99),(R Z779 u14 14)⟩,⟨Z1723,(R Z5469 u106 106),Z1723,Z1723⟩,⟨(R u52 Z2620 52),(R Z5762 u106 106),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3618,(R Z6508 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R Z6849 u99 99),(R u1 Z41 1)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5259 u102 102),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u7 Z1990 7),(R Z5567 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z5858,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4465 u127 127),(R Z7019 u99 99),(R u1 Z396 1)⟩,⟨Z1288,(R Z5337 u93 93),Z1288,Z1288⟩,⟨Z2249,Z5639,Z2249,Z2249⟩,⟨(R (R Z3234 u61 61) u64 64),Z6112,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z577,Z4810,Z7503,Z577⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5418 u93 93),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u46 Z2458 46),(R (R Z5710 u102 102) u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3471,Z6348,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),Z4886,(R Z7777 u99 99),(R u65 Z845 65)⟩,⟨Z1779,Z5494,Z1779,Z1779⟩,⟨(R u52 Z2671 52),(R Z5779 u106 106),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3672,(R Z6552 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4197 u93 93),(R Z6891 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,Z5277,Z1118,Z1118⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z5585 u93 93) u127 127),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2961 121),Z5962,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,(R Z4579 u106 106),Z7112,Z456⟩,⟨Z1355,Z5356,Z1355,Z1355⟩,⟨Z2266,(R Z5655 u102 102),Z2266,Z2266⟩,⟨Z3323,Z6160,Z3323,Z3323⟩⟩,⟨⟨(R Z623 u14 14),Z4829,(R (R Z7593 u28 28) u108 108),(R Z623 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5434,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5729 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,Z6408,Z3525,Z3525⟩⟩,⟨⟨(R u84 Z891 84),(R Z4903 u127 127),(R (R Z7829 u99 99) u108 108),(R u84 Z891 84)⟩,⟨Z1827,(R (R Z5510 u93 93) u102 102),Z1827,Z1827⟩,⟨Z2766,(R Z5801 u127 127),Z2766,Z2766⟩,⟨Z3732,(R Z6614 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4289,Z6912,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5303,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2140,(R Z5602 u102 102),Z2140,Z2140⟩,⟨(R u57 Z3033 57),(R Z6004 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,Z4687,(R Z7217 u28 28),Z512⟩,⟨Z1391,(R Z5373 u106 106),Z1391,Z1391⟩,⟨(R Z2342 u110 110),(R (R Z5671 u106 106) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,(R Z6218 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4847,(R Z7663 u108 108),(R (R u78 Z703 78) u110 110)⟩,⟨Z1655,(R Z5453 u127 127),Z1655,Z1655⟩,⟨(R u121 Z2551 121),(R Z5745 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z6452,Z3572,Z3572⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5214,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5529 u93 93),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2830,Z5817,Z2830,Z2830⟩,⟨Z3799,Z6688,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z6783 u28 28),(R u65 Z21 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5246 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1925,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1925,Z1925⟩,⟨Z2913,Z5845,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z337 7),(R Z4399 u93 93),(R Z6978 u108 108),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),Z5324,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5625,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3197 126),Z6072,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z553,Z4794,(R Z7328 u108 108),Z553⟩,⟨Z1443,Z5403,Z1443,Z1443⟩,⟨Z2423,Z5698,Z2423,Z2423⟩,⟨Z3427,Z6304,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z796 78),Z4868,(R (R Z7744 u28 28) u108 108),(R u78 Z796 78)⟩,⟨Z1732,Z5478,Z1732,Z1732⟩,⟨Z2632,(R (R Z5767 u106 106) u127 127),Z2632,Z2632⟩,⟨Z3633,(R Z6520 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R Z6864 u99 99),(R u1 Z45 1)⟩,⟨Z1082,(R Z5263 u102 102),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5573 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R Z5862 u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4519 u102 102),Z7026,(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5341 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2253,Z5643,Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z6124,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z586,(R Z4814 u93 93),(R Z7530 u28 28),Z586⟩,⟨Z1557,(R Z5422 u93 93),Z1557,Z1557⟩,⟨(R u46 Z2467 46),(R (R Z5714 u102 102) u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3491,Z6356,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z856 65),Z4891,(R Z7783 u108 108),(R u65 Z856 65)⟩,⟨Z1789,(R Z5498 u127 127),Z1789,Z1789⟩,⟨(R u52 Z2678 52),(R Z5783 u106 106),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3692,(R Z6566 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z141,(R Z4211 u102 102),Z6895,Z141⟩,⟨Z1124,Z5283,Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z5589,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5972,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4603,(R (R Z7133 u28 28) u108 108),(R u78 Z467 78)⟩,⟨(R Z1363 u28 28),Z5361,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2296 46),(R Z5659 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3328,Z6174,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z679 78),Z4833,(R Z7601 u108 108),(R u78 Z679 78)⟩,⟨Z1633,Z5438,Z1633,Z1633⟩,⟨(R u57 Z2522 57),(R Z5733 u102 102),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3545,Z6418,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z901 84),(R Z5197 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R Z5514 u93 93),Z1831,Z1831⟩,⟨Z2771,Z5805,Z2771,Z2771⟩,⟨Z3753,(R Z6636 u99 99),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4315 u93 93),Z6920,(R Z269 u14 14)⟩,⟨Z1196,Z5307,Z1196,Z1196⟩,⟨(R u46 Z2149 46),(R Z5606 u102 102),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3048 121),(R Z6016 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z518,(R Z4725 u127 127),(R Z7238 u28 28),Z518⟩,⟨(R u84 Z1422 84),(R Z5377 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5676,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3378,Z6236,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),(R Z4851 u102 102),(R Z7688 u28 28),(R u7 Z713 7)⟩,⟨Z1659,(R Z5457 u102 102),Z1659,Z1659⟩,⟨(R u52 Z2576 52),(R Z5750 u102 102),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3589,Z6472,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z947 84),Z5220,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1873,(R (R Z5533 u93 93) u102 102),Z1873,Z1873⟩,⟨Z2842,Z5825,Z2842,Z2842⟩,⟨Z3805,Z6708,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,Z6737,(R u1 Z7 1)⟩,⟨(R u84 Z998 84),(R Z5228 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,(R (R Z5538 u93 93) u102 102),Z1888,Z1888⟩,⟨(R u87 Z2864 87),(R Z5834 u127 127),(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R u7 Z302 7),Z4345,Z6931,(R u7 Z302 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5312 u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2190,(R Z5611 u106 106),Z2190,Z2190⟩,⟨Z3071,Z6040,Z3071,Z3071⟩⟩,⟨⟨Z535,(R Z4774 u106 106),(R Z7258 u99 99),Z535⟩,⟨(R u84 Z1428 84),Z5384,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5687,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3386,(R Z6256 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4857 u102 102),Z7704,(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5462 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),(R Z5755 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3608,Z6490,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z6825 u108 108),(R u65 Z33 65)⟩,⟨Z1032,Z5251,Z1032,Z1032⟩,⟨Z1937,(R Z5559 u93 93),Z1937,Z1937⟩,⟨(R Z2926 u116 116),(R Z5851 u127 127),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4419 u93 93) u127 127),(R Z6992 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1254 57),(R (R Z5329 u93 93) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2241 u99 99),Z5630,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3204 126),(R Z6088 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z564,Z4800,Z7367,Z564⟩,⟨(R (R Z1471 u30 30) u61 61),Z5410,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5703,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3441,Z6318,Z3441,Z3441⟩⟩,⟨⟨Z811,Z4873,(R (R Z7759 u28 28) u108 108),Z811⟩,⟨Z1754,Z5484,Z1754,Z1754⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5772 u106 106),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3645,(R Z6536 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4011 u106 106),Z6884,(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5269 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2052,(R Z5578 u93 93),Z2052,Z2052⟩,⟨(R u121 Z2954 121),(R Z5867 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4553 u106 106),Z7042,(R u65 Z428 65)⟩,⟨Z1328,Z5347,Z1328,Z1328⟩,⟨Z2258,Z5648,Z2258,Z2258⟩,⟨(R Z3315 u127 127),Z6136,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4822 u93 93),Z7579,(R Z596 u108 108)⟩,⟨Z1569,(R Z5427 u93 93),Z1569,Z1569⟩,⟨Z2500,(R Z5722 u102 102),Z2500,Z2500⟩,⟨Z3505,(R Z6374 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z882,Z4896,(R Z7798 u99 99),Z882⟩,⟨Z1820,Z5503,Z1820,Z1820⟩,⟨Z2719,(R (R Z5788 u106 106) u127 127),Z2719,Z2719⟩,⟨Z3716,Z6580,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4249 u127 127),Z6903,(R Z166 u20 20)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5292,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2105,Z5595,Z2105,Z2105⟩,⟨(R u57 Z3020 57),(R Z5990 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z480,Z4627,Z7185,Z480⟩,⟨Z1373,(R Z5366 u102 102),Z1373,Z1373⟩,⟨(R u46 Z2304 46),(R Z5664 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3339,Z6192,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z689 78),(R Z4839 u106 106),(R Z7639 u108 108),(R u78 Z689 78)⟩,⟨Z1642,(R Z5443 u102 102),Z1642,Z1642⟩,⟨(R u121 Z2538 121),(R Z5738 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3551,Z6432,Z3551,Z3551⟩⟩,⟨⟨(R u84 Z906 84),Z5202,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,(R Z5519 u93 93),Z1836,Z1836⟩,⟨(R u126 Z2813 126),(R Z5810 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3763,(R Z6652 u99 99),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z6753,(R u1 Z12 1)⟩,⟨(R u84 Z1004 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,(R (R Z5542 u93 93) u106 106),Z1914,Z1914⟩,⟨(R u52 Z2885 52),Z5838,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4367 u127 127),(R Z6961 u28 28),(R u7 Z308 7)⟩,⟨(R u87 Z1212 87),(R Z5316 u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2198,(R Z5615 u106 106),Z2198,Z2198⟩,⟨(R Z3119 u116 116),Z6052,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4781,Z7266,(R (R Z544 u67 67) u79 79)⟩,⟨Z1432,Z5391,Z1432,Z1432⟩,⟨Z2404,Z5691,Z2404,Z2404⟩,⟨Z3412,Z6272,Z3412,Z3412⟩⟩,⟨⟨Z764,(R Z4861 u106 106),(R Z7727 u108 108),Z764⟩,⟨(R u65 Z1704 65),(R Z5466 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z5759 u106 106),Z2613,Z2613⟩,⟨Z3615,Z6500,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R (R Z6844 u28 28) u108 108),(R u1 Z38 1)⟩,⟨(R u87 Z1050 87),Z5256,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u7 Z1984 7),(R Z5563 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2930 u116 116),Z5855,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z387,Z4437,(R Z7005 u108 108),Z387⟩,⟨(R u121 Z1276 121),(R Z5334 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,Z5635,Z2246,Z2246⟩,⟨Z3231,Z6104,Z3231,Z3231⟩⟩,⟨⟨Z573,Z4804,(R Z7444 u28 28),Z573⟩,⟨(R u126 Z1541 126),Z5415,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z5707 u127 127),Z2454,Z2454⟩,⟨Z3447,Z6332,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z825 1),(R Z4882 u127 127),(R Z7769 u99 99),(R u1 Z825 1)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5489,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u52 Z2667 52),(R Z5776 u106 106),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3661,(R Z6546 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,Z6888,(R u65 Z70 65)⟩,⟨Z1108,(R Z5274 u106 106),Z1108,Z1108⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5582 u93 93),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u121 Z2958 121),(R Z5872 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z443,(R Z4569 u106 106),Z7071,Z443⟩,⟨Z1339,(R Z5352 u102 102),Z1339,Z1339⟩,⟨Z2262,(R Z5652 u127 127),Z2262,Z2262⟩,⟨Z3320,Z6148,Z3320,Z3320⟩⟩,⟨⟨Z615,Z4826,(R (R Z7590 u28 28) u99 99),Z615⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5431,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2504 u110 110),(R Z5726 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3521,Z6398,Z3521,Z3521⟩⟩,⟨⟨(R Z887 u20 20),(R Z4900 u127 127),(R Z7822 u99 99),(R Z887 u20 20)⟩,⟨(R u52 Z1824 52),(R Z5507 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5795 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3725,Z6598,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4271 u102 102),Z6909,(R (R Z189 u67 67) u72 72)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5300,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2126 121),(R Z5599 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z5998,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z496,Z4673,(R Z7198 u108 108),Z496⟩,⟨Z1388,(R Z5370 u102 102),Z1388,Z1388⟩,⟨Z2334,(R Z5668 u106 106),Z2334,Z2334⟩,⟨Z3353,(R Z6208 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4844,(R Z7656 u108 108),(R (R u78 Z700 78) u110 110)⟩,⟨Z1652,Z5449,Z1652,Z1652⟩,⟨(R u121 Z2547 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6446,Z3568,Z3568⟩⟩,⟨⟨Z915,Z5209,Z915,Z915⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R Z5525 u93 93),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨Z2826,Z5814,Z2826,Z2826⟩,⟨Z3780,Z6672,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R Z6760 u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z1013 84),Z5243,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R Z5546 u93 93) u106 106),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨Z2907,(R Z5842 u127 127),Z2907,Z2907⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4387 u93 93),Z6973,(R (R u7 Z317 7) u23 23)⟩,⟨(R u84 Z1219 84),Z5321,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2212,Z5619,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6060,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z548,(R Z4789 u106 106),(R Z7283 u108 108),Z548⟩,⟨(R u84 Z1437 84),Z5398,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2415,Z5695,Z2415,Z2415⟩,⟨Z3422,Z6292,Z3422,Z3422⟩⟩,⟨⟨(R Z780 u14 14),(R Z4865 u106 106),(R Z7736 u28 28),(R Z780 u14 14)⟩,⟨Z1724,(R Z5470 u106 106),Z1724,Z1724⟩,⟨(R u52 Z2623 52),(R Z5763 u106 106),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3619,Z6512,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R Z6852 u108 108),(R u1 Z42 1)⟩,⟨Z1076,(R Z5260 u102 102),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5568 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z5859 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4469 u102 102),Z7022,(R u1 Z398 1)⟩,⟨Z1296,(R Z5338 u93 93),Z1296,Z1296⟩,⟨Z2250,Z5640,Z2250,Z2250⟩,⟨(R (R Z3235 u61 61) u64 64),Z6114,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4811,(R Z7508 u108 108),Z578⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5419 u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2459,(R (R Z5711 u102 102) u106 106),Z2459,Z2459⟩,⟨Z3472,Z6350,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),Z4887,(R (R Z7778 u99 99) u108 108),(R u65 Z847 65)⟩,⟨Z1782,Z5495,Z1782,Z1782⟩,⟨(R u52 Z2672 52),(R Z5780 u106 106),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3689,(R (R Z6554 u28 28) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4199 u93 93),Z6892,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,Z5279,Z1119,Z1119⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5586 u93 93) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 Z2962 121),Z5964,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,(R Z4583 u106 106),(R Z7114 u108 108),Z460⟩,⟨Z1358,Z5357,Z1358,Z1358⟩,⟨Z2267,(R Z5656 u102 102),Z2267,Z2267⟩,⟨Z3324,Z6166,Z3324,Z3324⟩⟩,⟨⟨Z625,Z4830,(R Z7594 u28 28),Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z5730 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z6410 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z892 84),Z5193,(R Z7837 u108 108),(R u84 Z892 84)⟩,⟨(R u52 Z1828 52),(R (R Z5511 u93 93) u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2767,Z5802,Z2767,Z2767⟩,⟨Z3747,(R Z6616 u108 108),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4291,(R Z6913 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5304,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u46 Z2141 46),(R Z5603 u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3034 57),Z6008,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,(R Z4691 u127 127),(R Z7223 u108 108),Z514⟩,⟨Z1392,(R Z5374 u106 106),Z1392,Z1392⟩,⟨(R Z2344 u110 110),Z5672,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,(R Z6220 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4848 u127 127),(R Z7674 u108 108),(R (R u78 Z704 78) u110 110)⟩,⟨Z1656,(R (R Z5454 u102 102) u106 106),Z1656,Z1656⟩,⟨Z2556,(R (R Z5746 u102 102) u127 127),Z2556,Z2556⟩,⟨Z3574,(R Z6456 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5216,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z5530 u93 93),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2833,Z5821,Z2833,Z2833⟩,⟨Z3800,(R Z6692 u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z6784,(R u65 Z22 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5247 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u46 Z1926 46),(R Z5551 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2914,(R Z5846 u127 127),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z338 7),(R Z4405 u93 93),Z6979,(R u7 Z338 7)⟩,⟨Z1235,Z5325,Z1235,Z1235⟩,⟨(R (R Z2237 u99 99) u108 108),Z5626,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3199 126),(R Z6076 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z555,Z4796,(R Z7336 u99 99),Z555⟩,⟨Z1458,Z5405,Z1458,Z1458⟩,⟨Z2425,Z5699,Z2425,Z2425⟩,⟨Z3428,Z6308,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z797 78),Z4869,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u78 Z797 78)⟩,⟨Z1734,Z5479,Z1734,Z1734⟩,⟨Z2652,(R Z5768 u106 106),Z2652,Z2652⟩,⟨Z3635,Z6524,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3995 u93 93),(R (R Z6865 u99 99) u108 108),(R u65 Z62 65)⟩,⟨Z1088,(R Z5265 u102 102),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z5574 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z5863,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4533 u102 102),(R Z7031 u108 108),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5342 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2254,Z5644,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z6126,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z589,(R (R Z4815 u93 93) u102 102),(R Z7535 u108 108),Z589⟩,⟨Z1559,(R Z5423 u93 93),Z1559,Z1559⟩,⟨Z2472,(R (R Z5715 u102 102) u106 106),Z2472,Z2472⟩,⟨Z3498,Z6358,Z3498,Z3498⟩⟩,⟨⟨Z859,Z4892,(R Z7787 u108 108),Z859⟩,⟨Z1790,Z5499,Z1790,Z1790⟩,⟨(R u52 Z2680 52),(R Z5784 u106 106),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3696,(R Z6568 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4221,Z6896,(R Z162 u20 20)⟩,⟨Z1125,(R Z5284 u127 127),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z5590,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5978,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z469,Z4607,(R Z7141 u108 108),Z469⟩,⟨(R Z1364 u28 28),(R Z5362 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2297 46),(R Z5660 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3331,Z6176,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z680 78),Z4835,Z7604,(R u78 Z680 78)⟩,⟨Z1634,Z5439,Z1634,Z1634⟩,⟨(R u57 Z2524 57),(R Z5734 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3546,(R Z6422 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z902 84),(R Z5198 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1832 52),(R Z5515 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 Z2800 126),(R Z5806 u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3754,(R (R Z6638 u99 99) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z270,(R Z4327 u102 102),Z6924,Z270⟩,⟨Z1197,Z5308,Z1197,Z1197⟩,⟨Z2151,(R (R Z5607 u102 102) u127 127),Z2151,Z2151⟩,⟨(R u121 Z3058 121),Z6020,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,Z4769,Z7239,Z519⟩,⟨Z1423,(R Z5378 u106 106),Z1423,Z1423⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5677,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3380,Z6240,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R Z4853 u102 102),(R Z7692 u28 28),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5458 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5751 u102 102) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3591,Z6476,Z3591,Z3591⟩⟩,⟨⟨(R u87 (R u84 Z948 84) 87),(R Z5221 u127 127),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z1877,(R (R Z5534 u93 93) u102 102),Z1877,Z1877⟩,⟨(R Z2848 u23 23),Z5828,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3806,Z6713,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39662 ok39662)
