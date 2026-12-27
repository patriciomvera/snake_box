import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s17766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130512371275055172) (lf 155653) (lf 155653)) (lf 16174686383) (lf 61029942616135) (lf 136350985551916)) (node (lf 3288604689) (lf 4094074925) (lf 1085497268139327664) (lf 8043699252721969889338)) (node (lf 50029725442067) (lf 12249124497688531386436) (lf 3227927) (lf 136355548954736)) (node (lf 11879637129) (lf 66526426882073) (lf 3506557) (lf 1130496975293464602))) (node (node (node (lf 1409359877) (lf 1130534363252768862) (lf 1409359877) (lf 1409359877)) (lf 12550856883) (lf 16175145191) (lf 116560312827956)) (node (lf 12013723795) (lf 4362592289) (lf 991349) (lf 116561118134336)) (node (lf 18143888236565) (lf 6375989323) (lf 3260721) (lf 1130500272620437512)) (node (lf 95669055742114) (lf 50033349713947) (lf 9150449835259330035736) (lf 138001997414432))) (node (node (node (lf 1122313) (lf 8191291199919214952470) (lf 1122313) (lf 1122313)) (lf 34638307581975) (lf 893005) (lf 131953475846196)) (node (lf 10256777044239291965458) (lf 13624729795) (lf 16712122584) (lf 1835104)) (node (lf 4228112407) (lf 131956429430928) (lf 3490133) (lf 1130512367516958732)) (node (lf 1062946280693858444) (lf 14832738461) (lf 8043618171436002656284) (lf 1130512369261789222))) (node (node (lf 918828891648401540) (lf 8120606745) (lf 16040902830) (lf 112162400469046)) (node (lf 48929945346057) (lf 15436669122) (lf 3350935) (lf 136353669906516)) (node (lf 12013838499) (lf 990909030104334484) (lf 3457393) (lf 1130534358286712852)) (node (lf 11745452199) (lf 123709958095056) (lf 7084387488397454164012) (lf 1130534359763107882)))) (node (node (node (node (lf 548883) (lf 1130514570432561222) (lf 548883) (lf 548883)) (lf 16174686381) (lf 61029808365607) (lf 7896026217641687826484)) (node (lf 11879456909) (lf 96111964126363120197550110) (lf 13651122103079349665842) (lf 119859250413626)) (node (lf 10404224882845128286226) (lf 112713566560397) (lf 3244315) (lf 138000118751274)) (node (lf 15637717129) (lf 119311441764505) (lf 7084360455804573614104) (lf 1130512368456482842))) (node (node (node (lf 4630618117) (lf 6125012663782550487052) (lf 4630618117) (lf 4630618117)) (lf 6863008549520194945170) (lf 16712081641) (lf 136351522422836)) (node (lf 99516071190675) (lf 1581246) (lf 8121147479) (lf 9150566950839874437184)) (node (lf 86322065875085) (lf 7449862223) (lf 3350935) (lf 1130517864806744072)) (node (lf 1417261) (lf 9224371956933029675210) (lf 117657945423896) (lf 138004682096672))) (node (node (node (lf 145137145610249) (lf 7969930299621600002122) (lf 145137145610249) (lf 145137145610249)) (lf 1107989974220161190) (lf 1974509) (lf 8043618185729653817398)) (node (lf 117657945956498) (lf 13758931139) (lf 208914994790460) (lf 2031736)) (node (lf 53330676293657) (lf 6107619411) (lf 3473755) (lf 1130534357749841932)) (node (lf 4228259887) (lf 15034212570) (lf 105563585773596) (lf 1130525563401519142))) (node (node (lf 647199) (lf 33539064422427) (lf 62129856913457) (lf 9150566945342316298294)) (node (lf 48930482233353) (lf 6107553867) (lf 3227913) (lf 131955757547606)) (node (lf 1417381) (lf 52232641372183) (lf 3473779) (lf 1130494776001740822)) (node (lf 16040452263) (lf 1892579) (lf 9150449846254446313516) (lf 1130517867491098672)))) (node (node (node (node (lf 1335429) (lf 1130517869235929162) (lf 1335429) (lf 1335429)) (lf 16174817457) (lf 131407277777095) (lf 102266661453876)) (node (lf 14027202705) (lf 106115691405487) (lf 2023603) (lf 131953878499386)) (node (lf 102814874558611) (lf 8707854109071898132620) (lf 3162407) (lf 1130480481410842632)) (node (lf 127554490237064) (lf 136904298930329) (lf 9150395792063801491480) (lf 1130525562596212762))) (node (node (node (lf 11074084997) (lf 855760899175350284) (lf 11074084997) (lf 11074084997)) (lf 12148162724) (lf 7315480619) (lf 112162266251316)) (node (lf 117108525670533) (lf 4765294659) (lf 16712130775) (lf 136352327729216)) (node (lf 120956816359564) (lf 12396716465226540220432) (lf 3227975) (lf 1130485979237498892)) (node (lf 26941055082509) (lf 14832853205) (lf 136349643374616) (lf 1130512369127571492))) (node (node (lf 42334217805837) (lf 4362526773) (lf 1957999) (lf 7896071254737473241142)) (node (lf 1253401) (lf 14295801989) (lf 3187075) (lf 123158993305676)) (node (lf 87046201075363972919787536) (lf 14295916691) (lf 3490145) (lf 1130493676355878932)) (node (lf 7449468971) (lf 53332689952801) (lf 8855473069064303984668) (lf 1130507971483648042))) (node (node (lf 1187857) (lf 1126004372998078634) (lf 13577312604388730732592) (lf 131953610063926)) (node (lf 119307280507017) (lf 119860459299010) (lf 3244301) (lf 126458467762266)) (node (lf 1324114368627269666) (lf 122610110881943) (lf 3449251) (lf 1130512368188047382)) (node (lf 62126769446957) (lf 15906660549) (lf 9150503889449974857772) (lf 1130534360165761072)))) (node (node (node (node (lf 1597603) (lf 1130534361910591562) (lf 1597603) (lf 1597603)) (lf 12282405043) (lf 9076843046387410583718) (lf 7896071253637961613364)) (node (lf 10134659219) (lf 105015844192430) (lf 1859795) (lf 1572928)) (node (lf 119859250954395) (lf 5436465223) (lf 3195179) (lf 137997836353544)) (node (lf 3959791659) (lf 1117015867454554264) (lf 9150404799263056248856) (lf 137999849668640))) (node (node (node (lf 13221601413) (lf 792714901499150356) (lf 13221601413) (lf 13221601413)) (lf 4228309031) (lf 6644391979) (lf 9150566944242804670516)) (node (lf 10256632915856673923090) (lf 13356277955) (lf 16577650871) (lf 1736788)) (node (lf 6375612447) (lf 132505178579089) (lf 3457357) (lf 1130494775330652172)) (node (lf 95119232770189) (lf 15101305037) (lf 9150404801462079504412) (lf 1130496976098770982))) (node (node (lf 9887797121271134814221) (lf 8120705079) (lf 13503521126143398363182) (lf 1490998)) (node (lf 18143619768329) (lf 1468229558850871362) (lf 3252619) (lf 9150566961834990714964)) (node (lf 3422871587) (lf 119311307530437) (lf 3457387) (lf 1130507970007253012)) (node (lf 11879702699) (lf 123710025212113) (lf 8043591158634331406380) (lf 1130517867088445482))) (node (node (lf 5435957261) (lf 4362575931) (lf 132507057856721) (lf 105565599039546)) (node (lf 118757524684936) (lf 119860459299010) (lf 3260687) (lf 131956428636256)) (node (lf 1035927981531652258) (lf 9076798001593970114710) (lf 3391869) (lf 1130534358420930582)) (node (lf 11216124835161333678096) (lf 129757943185572) (lf 119858310889516) (lf 1130522266477199422))))) (node (node (node (node (node (lf 286725) (lf 1130514570298343492) (lf 286725) (lf 286725)) (lf 132504104607919) (lf 61029942616103) (lf 7084369478396991160372)) (node (lf 5436088337) (lf 4094009373) (lf 958563) (lf 112162668904506)) (node (lf 50031738724379) (lf 12249124497688531386380) (lf 3277079) (lf 137998105485324)) (node (lf 15637815463) (lf 66526963769429) (lf 3383707) (lf 1130500273828397082))) (node (node (node (lf 2483101701) (lf 1130534363923857512) (lf 2483101701) (lf 2483101701)) (lf 12282388627) (lf 1908967) (lf 117659824472116)) (node (lf 12013756563) (lf 35738356162593) (lf 958549) (lf 9150548936441364922432)) (node (lf 18143888236557) (lf 7449731147) (lf 3326257) (lf 1130507969201946632)) (node (lf 102266259734699) (lf 1558297154224275530) (lf 105563317338136) (lf 138002265882656))) (node (node (node (lf 1188963496839159812) (lf 747682203089240090) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 65425170161703) (lf 892973) (lf 136351522422836)) (node (lf 100615582834835) (lf 15235375299) (lf 16712007896) (lf 131956831289446)) (node (lf 6375596055) (lf 1728595) (lf 3424599) (lf 1130514566540247052)) (node (lf 1433647) (lf 1826911) (lf 102265050841116) (lf 1130514568285077542))) (node (node (lf 918828892453732493) (lf 8120705049) (lf 1974385) (lf 116560447045686)) (node (lf 18143619751945) (lf 1663051) (lf 3482023) (lf 9150566962934502342742)) (node (lf 11476983971) (lf 990910679573102740) (lf 3482023) (lf 1130488178931875862)) (node (lf 12819226795) (lf 123709823844560) (lf 102266124582956) (lf 1130507971886301232)))) (node (node (node (node (lf 548899) (lf 1130517868967493702) (lf 548899) (lf 548899)) (lf 106114751766673) (lf 65428391780423) (lf 8043600170231632674868)) (node (lf 14026940557) (lf 11732417495893935505438) (lf 2056439) (lf 123157785346106)) (node (lf 10404368998033204142098) (lf 121510062301381) (lf 3178785) (lf 138001460928574)) (node (lf 15637815433) (lf 123709622509721) (lf 98966247473176) (lf 1130514567479771162))) (node (node (node (lf 2483200005) (lf 7010456379322219577356) (lf 2483200005) (lf 2483200005)) (lf 1482805) (lf 1974505) (lf 1474612)) (node (lf 117108525670547) (lf 12953567408) (lf 7986798647) (lf 119859653066816)) (node (lf 120956816408724) (lf 1712209) (lf 3178821) (lf 1130525561388253192)) (node (lf 26941055131685) (lf 9224371956933029675162) (lf 119856968712216) (lf 1130496975964553252))) (node (node (node (lf 83572548509828) (lf 8191327260602071187536) (lf 83572548509828) (lf 83572548509828)) (lf 1107989974220161174) (lf 16175177933) (lf 102266795671606)) (node (lf 963870386017198226) (lf 14295802051) (lf 2056429) (lf 116561923440716)) (node (lf 87045020344130017658339344) (lf 14430150867) (lf 3490139) (lf 1130485979774369812)) (node (lf 7449485359) (lf 15034212566) (lf 9150503880653881835548) (lf 1130531060959739942))) (node (node (lf 1216014783430770704) (lf 34638576115739) (lf 62129856716849) (lf 119858981978166)) (node (lf 5972959257) (lf 6107521091) (lf 3293449) (lf 136353804124246)) (node (lf 1482917) (lf 103367511432038939215151126) (lf 3252619) (lf 1130496975025029142)) (node (lf 16040583343) (lf 1859779) (lf 105564659515436) (lf 1130522265537675312)))) (node (node (node (node (lf 1597573) (lf 1130522267282505802) (lf 1597573) (lf 1597573)) (lf 16174686353) (lf 131407277777063) (lf 9150422829054728552500)) (node (lf 1204243) (lf 105565935583414) (lf 2056419) (lf 116561118134336)) (node (lf 120407060603027) (lf 8707854107422429315212) (lf 3227943) (lf 1130484879457419272)) (node (lf 127555161342088) (lf 1117015867454570708) (lf 98966247473176) (lf 1130531060154433562))) (node (node (node (lf 13221568645) (lf 6125012668180596998164) (lf 13221568645) (lf 13221568645)) (lf 12148162708) (lf 7449894987) (lf 8265105214304626065460)) (node (lf 117110136348821) (lf 5033746499) (lf 16712130743) (lf 136353133035596)) (node (lf 2214846491) (lf 101553901350691461298487312) (lf 3293511) (lf 1130488178260787212)) (node (lf 59926672416805) (lf 14832853197) (lf 94568469331996) (lf 1130514568150859812))) (node (node (lf 9887652997286160605188) (lf 3691421721) (lf 7584211047) (lf 8043645207327418089526)) (node (lf 18143619768341) (lf 954875284410613892) (lf 3195139) (lf 126457528238156)) (node (lf 1335331) (lf 14430134419) (lf 3514795) (lf 1130494775867523092)) (node (lf 4228243495) (lf 1585320401457315920) (lf 126454307012636) (lf 1130511270018580522))) (node (node (lf 1140957193) (lf 1126004372998078618) (lf 132507192074449) (lf 136351656640566)) (node (lf 84122707067016) (lf 119860459299010) (lf 3162383) (lf 131956025983066)) (node (lf 1324114369164197927) (lf 122609976533143) (lf 3187075) (lf 1130514567211335702)) (node (lf 62125695672337) (lf 15235326117) (lf 112161729380396) (lf 1130512370872401982)))) (node (node (node (node (lf 106663500726404) (lf 1130525566220091472) (lf 106663500726404) (lf 106663500726404)) (lf 12550840499) (lf 9076870067985174806694) (lf 8043645206227906461748)) (node (lf 10403094675) (lf 1581121) (lf 1859763) (lf 8265060184905422045248)) (node (lf 981886983818403986) (lf 6376005711) (lf 3260715) (lf 1130493675550572552)) (node (lf 32438747488291) (lf 52232909905995) (lf 100065759117336) (lf 138000118136864))) (node (node (node (lf 11074183301) (lf 855765297221861396) (lf 11074183301) (lf 11074183301)) (lf 4228309015) (lf 1630363545496207434) (lf 119858847760436)) (node (lf 10256777031044749778962) (lf 13624713411) (lf 2039929) (lf 1753174)) (node (lf 2080595991) (lf 132506252353681) (lf 3490125) (lf 1130496974353940492)) (node (lf 97318390243469) (lf 15101304989) (lf 100066027552796) (lf 1130500274633703462))) (node (node (lf 112710479093893) (lf 8120623129) (lf 16108085478) (lf 8043699250522946633782)) (node (lf 2214797335) (lf 1468229559387742274) (lf 3260675) (lf 119860995244116)) (node (lf 6644097059) (lf 119311307415701) (lf 3285391) (lf 1130512368053829652)) (node (lf 11879702695) (lf 123710025179345) (lf 9150395803058917769260) (lf 1130522265135022122))) (node (node (lf 2214731785) (lf 4094124085) (lf 1085498367919587536) (lf 126456320278586)) (node (lf 118757524668552) (lf 14631395522) (lf 3293455) (lf 136354475212896)) (node (lf 11879637157) (lf 1777753) (lf 3416479) (lf 137999044313114)) (node (lf 11879702701) (lf 127558517031076) (lf 123156845821996) (lf 1130525565012131902))))) (node (node (node (node (node (lf 548869) (lf 1130517868833275972) (lf 548869) (lf 548869)) (lf 12953460909) (lf 57731273252903) (lf 100067638165556)) (node (lf 5436219409) (lf 1564735) (lf 958547) (lf 117660227125306)) (node (lf 50031738740763) (lf 114912724082885) (lf 3293463) (lf 137998776573974)) (node (lf 15637733513) (lf 66526963769369) (lf 94568200896536) (lf 1130507970409906202))) (node (node (node (lf 4630585349) (lf 6124985642184786214924) (lf 4630585349) (lf 4630585349)) (lf 12550824099) (lf 16175145191) (lf 119858847760436)) (node (lf 7748434236364146507923) (lf 4362477601) (lf 958517) (lf 117660629778496)) (node (lf 15944730714125) (lf 6375989319) (lf 3178809) (lf 1130512367248523272)) (node (lf 102266125508770) (lf 1558297154224275482) (lf 1245208) (lf 138002668584992))) (node (node (node (lf 1188963496839159812) (lf 792718200034033690) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 105015642841239) (lf 7584194637) (lf 7084387493895012302902)) (node (lf 118207768879251) (lf 1613893) (lf 2056411) (lf 1884262)) (node (lf 6375858207) (lf 5839167571) (lf 3359067) (lf 1130517865075179532)) (node (lf 3288719403) (lf 53332690034775) (lf 8043645193033766928412) (lf 1130517866820010022))) (node (node (lf 253969) (lf 1405158271735988248) (lf 62129856946225) (lf 9150548930943806783542)) (node (lf 2214797333) (lf 50032947060803) (lf 3178761) (lf 119861129461846)) (node (lf 11611185315) (lf 1761367) (lf 3359091) (lf 137998775877654)) (node (lf 16040452267) (lf 1859683) (lf 8043618180232095678508) (lf 1130512369932877872)))) (node (node (node (node (lf 1161964990027153412) (lf 1130525565549002822) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 132503030833297) (lf 65428391780391) (lf 9150404814656219037748)) (node (lf 11879456905) (lf 11732412989545260630046) (lf 2023651) (lf 8855473085556978401338)) (node (lf 10404369013426501156891) (lf 114912724033677) (lf 3244321) (lf 138002266234954)) (node (lf 96768164659336) (lf 123709622493337) (lf 7896017195049270280216) (lf 1130517866014703642))) (node (node (node (lf 9463472261) (lf 747674506507845644) (lf 9463472261) (lf 9463472261)) (lf 4094074901) (lf 2040041) (lf 7896125296833490157620)) (node (lf 99516339658901) (lf 1581232) (lf 7986667575) (lf 123158187999296)) (node (lf 120956816408716) (lf 62128917192781) (lf 3195205) (lf 1130534357481406472)) (node (lf 33538393350187) (lf 9224362949183415074970) (lf 123155503644696) (lf 1130500274499485732))) (node (node (lf 1155085) (lf 1107986125593821334) (lf 1941709) (lf 105565330604086)) (node (lf 117659959230615) (lf 14295867589) (lf 2056413) (lf 117661435084876)) (node (lf 87046200935750735069642768) (lf 14698586323) (lf 3318163) (lf 1130488178797658132)) (node (lf 3154468903) (lf 14967062742) (lf 9150548916650155622428) (lf 1130534359494672422))) (node (node (lf 1433745) (lf 34638576050203) (lf 62129454063665) (lf 123157516910646)) (node (lf 84122774184073) (lf 12175256455500821782594) (lf 3178765) (lf 123159932829786)) (node (lf 1351813) (lf 122610110881991) (lf 3408249) (lf 1130500273559961622)) (node (lf 8781505959783715651750) (lf 1859747) (lf 1409068) (lf 1130525564072607792)))) (node (node (node (node (lf 1335443) (lf 1130525565817438282) (lf 1335443) (lf 1335443)) (lf 132504104607889) (lf 131407143297191) (lf 105565196386356)) (node (lf 1543675923) (lf 105565935583406) (lf 2056403) (lf 123158187999296)) (node (lf 120409073885339) (lf 8707854109071898083468) (lf 3260711) (lf 1130485978969063432)) (node (lf 127555161325704) (lf 1008925627905638552) (lf 7084369463003828371480) (lf 1130534358689366042))) (node (node (node (lf 10000375941) (lf 7010456383720266088468) (lf 10000375941) (lf 10000375941)) (lf 99517749035156) (lf 7449894955) (lf 9150548929844295155764)) (node (lf 7822230220957683957892) (lf 5570617411) (lf 16577781975) (lf 1671244)) (node (lf 2214846487) (lf 12396716473473078771728) (lf 3342663) (lf 137998104789004)) (node (lf 97318390292645) (lf 14832853149) (lf 9150395794262824747036) (lf 1130525563267301412))) (node (node (lf 9887797112474236461060) (lf 8120623157) (lf 7584211023) (lf 9150449851752004452406)) (node (lf 13745439023113) (lf 1630279) (lf 3219847) (lf 136353133035596)) (node (lf 2617548835) (lf 14698569875) (lf 3359083) (lf 1130496974890811412)) (node (lf 7449468967) (lf 1585320401457315872) (lf 131951865233436) (lf 1130512369530224682))) (node (node (lf 2214731789) (lf 1126004372998013082) (lf 132507192074417) (lf 105565599039546)) (node (lf 972861642219094152) (lf 13691871426) (lf 3211535) (lf 136354072559706)) (node (lf 10847144912193109418018) (lf 9076798002144061571270) (lf 3219847) (lf 1130517865746268182)) (node (lf 11215908654132681342992) (lf 15906709669) (lf 117659287601196) (lf 1130514569895690302)))) (node (node (node (node (lf 1089541) (lf 1130534362313244752) (lf 1089541) (lf 1089541)) (lf 12148170915) (lf 1908841) (lf 9150449850652492824628)) (node (lf 12013707411) (lf 35738356260913) (lf 1728691) (lf 9150503900445091135552)) (node (lf 119859250946194) (lf 7449747535) (lf 3178801) (lf 1130494775062216712)) (node (lf 3959808043) (lf 52232909905947) (lf 105563317338136) (lf 138000520839200))) (node (node (node (lf 13221666949) (lf 7674755343157132083220) (lf 13221666949) (lf 13221666949)) (lf 3691307031) (lf 1630362445313294378) (lf 123157382692916)) (node (lf 10256777044238889312274) (lf 14161584323) (lf 13872496543863466164312) (lf 136354072559706)) (node (lf 4228112411) (lf 131956429430988) (lf 3178833) (lf 1130500272888872972)) (node (lf 1062946280693907620) (lf 14832804045) (lf 102265050841116) (lf 1130507971215212582))) (node (node (lf 112711552966797) (lf 4362510361) (lf 131957436235950) (lf 8486421108292781178934)) (node (lf 48930482233367) (lf 1468229559387799623) (lf 3293443) (lf 126458065109076)) (node (lf 11208532131) (lf 990910679573217476) (lf 3309935) (lf 1130514567077117972)) (node (lf 12819243183) (lf 123709890961617) (lf 7084369473998944649260) (lf 1130525563669954602))) (node (node (lf 3288473609) (lf 4362575925) (lf 1085498367919587504) (lf 131953878499386)) (node (lf 1269787) (lf 1679437) (lf 3326223) (lf 131956831289446)) (node (lf 11208532105) (lf 66526963769431) (lf 3441021) (lf 1130493676758532122)) (node (lf 132503030849709) (lf 129757942939812) (lf 126455380754476) (lf 1130531062570352702))))) (node (node (node (node (node (lf 286739) (lf 1130534361507938372) (lf 286739) (lf 286739)) (lf 11879686289) (lf 61029808365639) (lf 7527091336166825705524)) (node (lf 9731940489) (lf 35738356244535) (lf 811091) (lf 8265123232001670463546)) (node (lf 50031738707987) (lf 114912724082829) (lf 3195163) (lf 137999045009434)) (node (lf 11879620745) (lf 136903762043093) (lf 6715425574329711493144) (lf 1130511268944838682))) (node (node (node (lf 2483134469) (lf 7010429357724455305228) (lf 2483134469) (lf 2483134469)) (lf 12550824083) (lf 16712016103) (lf 123157382692916)) (node (lf 86321931657363) (lf 12953567408) (lf 8121147495) (lf 8265123235300205346880)) (node (lf 18143888187405) (lf 7449731143) (lf 3277119) (lf 1130514566271811592)) (node (lf 102266259726498) (lf 1558295504352788506) (lf 112160387203096) (lf 138003608223776))) (node (node (node (lf 145136608681988) (lf 855768595756744730) (lf 145136608681988) (lf 145136608681988)) (lf 105015642742935) (lf 7584194605) (lf 7527109351664846848054)) (node (lf 100065759912082) (lf 1459208065340948484) (lf 2056379) (lf 1966192)) (node (lf 53330676293661) (lf 6107603027) (lf 3391835) (lf 1130525561656688652)) (node (lf 3288719399) (lf 123160269373654) (lf 9150449837458353291292) (lf 1130522264866586662))) (node (node (lf 385055) (lf 34638710399003) (lf 62129856913489) (lf 8486484158687564480566)) (node (lf 2214797321) (lf 6107537483) (lf 3211529) (lf 126458199326806)) (node (lf 1351843) (lf 65427317907527) (lf 3424627) (lf 1130493676490096662)) (node (lf 12819226791) (lf 843875) (lf 102266124582956) (lf 1130514568956166192)))) (node (node (node (node (lf 1204357) (lf 1130534361642156102) (lf 1204357) (lf 1204357)) (lf 12953460881) (lf 61029808136231) (lf 100067638165556)) (node (lf 14026940553) (lf 106115691405495) (lf 2023635) (lf 126456320278586)) (node (lf 10404369013426501148690) (lf 8707854109071898132676) (lf 3277089) (lf 138003608412254)) (node (lf 127555161342116) (lf 136903762026649) (lf 8264952076524132401176) (lf 1130522264061280282))) (node (node (node (lf 10000343173) (lf 792710503452639244) (lf 10000343173) (lf 10000343173)) (lf 3557072917) (lf 7449976875) (lf 9150503893848021368884)) (node (lf 117108525703317) (lf 1597507) (lf 16712130791) (lf 126456722931776)) (node (lf 990878240020267148) (lf 12396644407632502292496) (lf 3162439) (lf 1130484879725854732)) (node (lf 26941055131661) (lf 15101305051) (lf 131951596797976) (lf 1130507971080994852))) (node (node (lf 24740152582149) (lf 9076653868811560468630) (lf 1941677) (lf 7527136373262611120182)) (node (lf 117659959222418) (lf 13758931077) (lf 16779149532) (lf 119860458373196)) (node (lf 87046201075363972919820304) (lf 14295916739) (lf 3408225) (lf 137998641659924)) (node (lf 4228243499) (lf 1843297) (lf 9150566931048665137180) (lf 1130500274902138922))) (node (node (lf 1425552) (lf 32439015923739) (lf 13577312605488510795824) (lf 126456051843126)) (node (lf 119307280507029) (lf 120410282221763) (lf 3195149) (lf 8855473103149164445786)) (node (lf 1324087980348203042) (lf 135804653084887) (lf 3424633) (lf 1130507970141470742)) (node (lf 1450033) (lf 15504007331) (lf 8855355984270085161004) (lf 1130531061630828592)))) (node (node (node (node (lf 1597587) (lf 1130531063375659082) (lf 1597587) (lf 1597587)) (lf 3691421747) (lf 9076870068535266394278) (lf 7527136372163099492404)) (node (lf 1812127763) (lf 105565935550638) (lf 2056371) (lf 136352327729216)) (node (lf 119857237680274) (lf 5436465227) (lf 3309863) (lf 1130488177992351752)) (node (lf 1400875) (lf 1117015867454570648) (lf 100065759117336) (lf 137999715434528))) (node (node (node (lf 11074117765) (lf 747678904554356756) (lf 11074117765) (lf 11074117765)) (lf 1499191) (lf 7449698347) (lf 117659824472116)) (node (lf 47832447000599) (lf 6644359235) (lf 16577781943) (lf 136353669906516)) (node (lf 4228128799) (lf 132506252353741) (lf 3195211) (lf 1130493675819008012)) (node (lf 97318390292621) (lf 15101305045) (lf 7527091322972686172188) (lf 1130534359360454692))) (node (node (lf 9887797121270329483268) (lf 4362526745) (lf 7449927759) (lf 105565330604086)) (node (lf 1677910037) (lf 1468220762757849154) (lf 3227907) (lf 9150548947436481200212)) (node (lf 2886000675) (lf 12544308436063486623812) (lf 3441003) (lf 1130500273425743892)) (node (lf 7449600047) (lf 1585320401054597152) (lf 7527082324569524437036) (lf 1130514568553513002))) (node (node (lf 3288473613) (lf 1126002723126591642) (lf 132507191877809) (lf 8043645209526441345082)) (node (lf 118757524684948) (lf 14631403723) (lf 3244303) (lf 126458870415456)) (node (lf 15503646887) (lf 9076770979996205891734) (lf 3375485) (lf 1130525562327777302)) (node (lf 11216124826914795126800) (lf 129757943185604) (lf 8486484153190006341676) (lf 1130517868430622782)))) (node (node (node (node (lf 872488965) (lf 1130534362850115672) (lf 872488965) (lf 872488965)) (lf 12148170899) (lf 66528037642343) (lf 112162266251316)) (node (lf 10403111059) (lf 4362592305) (lf 1126035161941164210) (lf 112163071557696)) (node (lf 1286173) (lf 5302214727) (lf 3211569) (lf 1130496974085505032)) (node (lf 10994520702001000833058) (lf 52232909840411) (lf 8043645190834743672856) (lf 138001460477984))) (node (node (node (lf 13221798021) (lf 8191291198819703324692) (lf 13221798021) (lf 13221798021)) (lf 34638307680295) (lf 925805) (lf 126455917625396)) (node (lf 10256777044239291973655) (lf 15235326147) (lf 16712122600) (lf 1785946)) (node (lf 6375596059) (lf 123159329734800) (lf 3342673) (lf 1130507969470382092)) (node (lf 1062946280693907596) (lf 14832803997) (lf 7527109337371195686940) (lf 1130511269750145062))) (node (node (lf 774704907479523460) (lf 8120705077) (lf 16108085422) (lf 9150503894947532996662)) (node (lf 1677910025) (lf 12027736550504854511682) (lf 3318163) (lf 131955623329876)) (node (lf 11476967587) (lf 990910679573217428) (lf 3408241) (lf 1130525562193559572)) (node (lf 16040468655) (lf 123709958095064) (lf 100067101294636) (lf 1130531061228175402))) (node (node (lf 5435957257) (lf 4362575917) (lf 1085498367919390896) (lf 1523770)) (node (lf 32437673631771) (lf 44535388921869) (lf 3162391) (lf 136354877866086)) (node (lf 15637733541) (lf 53332287348761) (lf 3473789) (lf 1130494776270176282)) (node (lf 12953460911) (lf 1892455) (lf 131952938975276) (lf 1130534361105285182))))))
set_option maxRecDepth 524288 in
private def p17766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb04443878b0f86205409f8157065206c443f44df9142144a132c437098a0b040e587c31172144c26c84f7098a0b04443878b039622fc40a8329027e01ac0d8c0810f4503fe11784930916106c07f81b103321a320d8c4cb01fe065c0d8822f0916124c20d85fc81ff08bc06d88b7039603fc0c687b90faa1c7c193807d04ca137c39d45f78266048c03580550ba313cc2b984ec84cb03fc13241b182d206f20c6c4c703c6068c0c6885c81ff131c43b822f0916124c20d888701b622dc0e584cb0f721e043ea83270d86023c43a80ff0ba211f40c481bd0f5605540b8851109a214740f9873b00ee06c40fb41f3805a017a07fc1cb0996131423487df031206f43d5815502e2144c26c84f70d1a174c07f810300d607cc2fb468d898e1a3a2e8c4c7098a1bbc34681030ba121d6266887511af1334016802f025d1b0e06d822f0916124c20d88b7099611fc3ec846b0d85137e00f84df008e05c4272800b09a214bc16c489386460c9c40444e18a6a01ac27084fc89bf144428b84d109be1394299889284cb08bc0c6848b0926106c44380db116e072c3dc87d50e3e0c9c03e8265112a1f5c15982d90a5e14cc26884df09ca145c023800302e10996265847f04c9063626381e3034606e40c6426584ca072c26384c50f021f543ec871f064e11ac377868d020a235603584f309ee134426c84e50a62224e449804691a701ac16c84f70ad614c2461c5170a9a14ca45dc153034d22e60ab8170916f036c45b88bb11861f3c45c87e911a3020c3ce48cf916a131444a87e7079a22fc1b288cd8fca232e20788c985660b7a44ec237113922e645c8895898a2252463c22f11812316068804a9183131c24b848b049a0ab414948bb845e1eec06d88c30f9e055c0ea84c5118222ea45fc4c5117d230645a81d50a26136427b88c09187131c43bc1e310ed22f600a81a6916f036c45a822f0f76075442e888d0f9e22dc45e88c180d61e7409981350f06221c3b648bf86e60f3245ec15703aa131427b84d90a2622ee0b8840f0fca0b0445cc4370fcd22de39e80750f3922d62628323064e22ce3f382c10fc922c6160880c915f1e24160878a90c7025c43148ad80fa037c03588ab89e613dc26884d909ca1404000c043000202e228fc4ef0aea147a431c86300d522a62b58500914f02041528884914b1404450c56b09ed218e27c88630171050e450879102861d8a450c13b027e1dda449c00505b1149621b877284cb021403e8728845f079c44540d7845e035c13280b91126149244fc0d70b25224e2b984fe9103010c105c06b110213920ddc2370536227a06dc0db03761fc40ee84c7040a0a520ddc1bb0416036c26581ef037a078c037487f838e131c035888509ee0a6c26c82930a2608dc0b741bb8f52224c0f387cd10fe036c0dc87e102ae06ec3f88081038a06a444e82a5046e227e0fa886502dd224e43f80db0376222e263887690ff036c42e81dd098e0a5406d820510bb132c26381bf0382078c0af81a68417036c263806d052a082c15642b185fa13141608309060e203c403881d06320ac4072882107920f341e7836510b921e62b9852e81cb0c6409f806b09e613dc26884d90a7a14c419783c505ad036e3d484c701b6229408f889f02320ab43ca829500da21fa06dc88d0fc2227406d82470f9a07340ab82370f52222c06880e501d6039c3b0881f0e5a02640648371104221f443c88a100d6224c27d4879898e21e2452c88d0fc2227406d82470f9a07340ab82370f52222c26388a700da01c414a829b1149229e44687e1113a036c12387cd039a055c11b87a911162284453806f03ba1fc2453c2a5114b05bc0a585110ae6142a451c06b1102142a450c0db0f52133403a807b0e921cb4016888700be21d609580ed0095036e44e82370f52222c263849709161de406d824d03ce0a5414d82ad10ea02e427f84d10a16227c0a5807b03021cb244fc11f02321e5443f812301121d2208cc4c7098a046244ec4c705260a640ee82ac913713442728042913305bc281855b0a29225e05c804309fe15cc272488d898e223244ac30705ed21d6049809710e9224e0b784df0a2d224614a81e70499223e28b806b09be13ea443c4c7098a221a446c1e30345222e26384c5026604d43ca88870ef122260ab816e910f027c08e488583ea220e035851d110315cc279487f823e048409187610e9200d402f487d898a0c94190887b901e0b0440c4561898e01b414c44e389c6158243cc06d011a21de156829490eb21c43ca487382d608c2438c4c7098a0472437c4c703d60a52436c211055902b6056821b0465159e057812a87130d2c1c483bf015e0d7a2a2c567091112be25784be86d7160c2a24203842a080c03740b7895a0dfc05b836a90a7124c42943bd83c20682187c3bd089a0b34187486b801e005c169416182c2057c13b486984e609dc0af886783c60682160c2c105f5219628885730a3909de263827690c7156c2814861843608c242fc47b0902077c0374333862e0cca1dcc3b90629217616b832f10b714bc2b9853c90b31c9c1cf872a860b0aec182485785720b8242ac08f00950c1618282f290a70f04267485185ce11041d1c3a309921514427c5830aed21360f281a286a30b9c1d3434f869e0d4400d4445878a0d241d14301888a0c0225ec4a10979) (ReplayFast.packedGroup 6 0x256c22f496b8926122c0f081e508be1184239841892d30c941cf84cd098a132c263894905ee0bec17e8019055e0aec18a804d12d203944ae81e5034d039603f80e492d3131c0e181c900de069c04487ce9293131c3d187d700f607840f281a70f86057c0e987b300d6008c4a4496788be10543f2847710152596136868892c720841b4877892c31d1c44a881a92bf1d2444a881c927b1fec3fb873f073e24f24aec7dd0e761f641cf88950fad256e3e784770fb125663bb839f0ee5255e410839f10f525563bc83230ee5254e4a981cf03a21fcc20a87fe92a707843e887d5082a243a4a8c8a106461f8243dc4c510f5253e26287f30ff60b041cf87f4929b22841cf87dc929701ac4a4c4f30ae61394023494785fa0bda4a2c2fd065d250e06a80ba86cf0d9c17648dd91ba1e52487c1cf121d22a6279857309ca23a22dec1230b79043e136800905d6043a06cc0d91151250606c88fe9127224c407831f103124fe15185c8927b22543fa45e1854609b42f0493b922607243e8493980d6159427985730a3a225c3e881ab0f5d24de3c0893582ae223a457c4c506420c9445747ef8fde10443f24933898a0c8419287f505821fca498c93103aa075c3de49318f9a074c3ff48b191622052497c2a30d5524b60d3815302e124ae3df8739004a048c02a4929881e22e2493c40f05b12496121823f05d9223e44781709247153428b817092430c5c0354909898a0c8c193890890cb05cc43281f892171314263890b050e1a2248fc4c50d552476108845e851309b4144420b8416012248dc365079e0f1a48cc0230085245e06c807b038e001a48ac3ff08c1244e0e781c50fc5105620a84609223007c010873911ca1d4a361c4c50d85243e0eb87e0921b0784265846308fa10543ea87e50f421fcc0e7807d112f0a8c0fc487d84761fd2275c3d10669001e000854d0a2e05bc0038003112d0006275850500010ca6194887c89bf137c0b9490b898a19aa484c7a305821e8244dc89b09e5241e190806a920b1f8c120876c9207131c480c1dd053106d60af81b4836f131c0db81a28ba3174403541b5898e06d40d248ef8926122c47744e989d213c247fc09701710e961a483c5074923de47b806a91fb21c404d813091f707640d341e1898e0782454c07b026a052c05c88a90a192386438809b110e23843a580e30ec92246448824a91f30d941e3879089bb125c245824883c3058c0f081a68237153426e400f801e00b4098811a91ef156c27c48f588ee117a2a3c57b0a8d15be2b8856e91e71e14443876e91e30bec3fa4425884a120245dc4c7111205bc45d878091df117c20b48ed8fea0c8c3ff48eb898e069400a887091d3009402348e5898a131c47248e7898a131c00f80210e7e1d64472c09b0252046a471c1eb03ba00a2470c0d901aa1d3a2bbc5770991237e0f5847308bd23763c084370f15216642c871691b7025c2fe48d983d6222a463c4930916118422f8425083122de0e281c70f711b0e19283210d851cbe45b88c70e5e048439948c7824e048c3a648b78e9e1dec09287348ea31d440698766836306c43b181330ec9228626287d705821f5244ec1e3098e068c0d381a902a621fa441c4c505ee0c1c17e801f00a921de03584df1111217606a80b8909f1434274c56b09d11bbe2628323064e1b0e3e182c10f8117f603588a50181179e262836506d20f343e44307898a0b0417b8741060e202a26cc08100fa1c6226ac15502e106c609a813b0ef500a601488c682cb00840214063898e125c245824d053100a611784c702ca00a201bc7c3081e2022014c063110e036c45b81cb045e132c262803709aa14dc0d887c305821f0419384d908a615f423f8895060a1ce417b87bf035e00a417e81f70a3f147c02b457d898e13143798691033204142b2c88303ed1366042807708af1f1444a87388363036c117888700c6135429b8037116e072c262840308ae0b0445f81b1102e20540d58329027e1ecc0c4872700fa01ac27b84d90a262274444445781b6103c0ab88090aca036c20788b7098e131422b84530bfa225442e87410bf2179c03b857c8bfb22dc26584c7098a11fc40586f30d2202142bec10510fd159606d840f116e132c26381af0e82225423f880b08d606643484561846e222229bc4c50efe1e2c20782c10f11135601b84d1886e036a176c4890992213c2b24265901622fc40d418d8e8222fc3a340ff8afa132201bc88700c6036c45b81cb045e131c26287b90f02103c3ea82c1117e15843eb87dd064604fc1cf806b09e613d427b84d109aa136428e85070a6e144c07f803702de08dc149829b0217114c0fc40378352131420787d505821f5c19184cb000e002c0aa810b05da1eac08f845300a21bcc39d847f011600dc02f40ff8646072c03584f309a2147422981f680c7221c06d88b7039608bc26280ff058222fc132818d0f721f743c087d70652158445f87dd098e04fc031806b110a13dc14d84d90526144c11b81728ac302043cd4063917e1f741cf813f110e06a4031806b00e201f403b871f0e76063e43a81f280c706a427a84f709aa136428385370a2605cc0b88237000e002c2b0810b05da047c17e805100c61cea0c6c4c702cb078c0d181a7031a05940c784cb098e062443b81bc84cb03fc06d88b7045e09920d8c8bf098a)) (q (ReplayFast.packedGroup 6 0x1660d480550916131440182c10926106c17d82bb002e0bdc1ce8329027e03f426684c7092a01ac27984f90ae6156c27285270802101c195889500b20a34347823708a61a4419b868b078a1a141bc8375018e03bc096872f0b85016603584f30ae613b426282f705fa040c135826700b2220c39c87030e7a103c0ad4407899a132c263831508fe01742e981030d1e114c348440191d2201a1b3c803098a060c17d82af05ee0bf40e18055129a1f84072836700e625720c1c80300aa0ca409f84c512ee1edc0f0894d121e01ac0c1830511521f4a0c1c39d073e13bc0f087d9065204fc487806b09f615342ae84f70ad614c427985730a7a1f84384826b04ce0adc203840b080212243ef85690ac615640c187cf08d60cc4220843c856f0adc22c497780e201ba3dbc055050a24c42628803065204fc263806b09e615cc27687b706ce24960d3801905f5175600f80568ba7175422985d286cf0154194813f050a24c403584fb0a9a157427b856b0a62122c26288030582124c20d839d098e253438487b9081e1a3c22c826b04ce0ade21f82d905ba0adc1b347b7898a131c3f081a3034e06a400c815f05f21edc17e82b10046015c3a44803873e25dc4c0839f10061f5c4bb81c300aa0ca409f826d124a076c3f3807d00d613e42ad8527053e0a2a492c39f10061f5c13687c304720a1424b848b098e09243254435873e1f0c0ab826d086a10bc386839d027e13d427c85750ab61464293819f051a0a2c13f8924900725dc0e18055073e0ca409f81e303c207643fa87c30fce01f403584f90ab6149c401885784720a32401c055065204fc4bb81c3073e07643f3807d00d613cc2b984e503c21f0c40c81e30fea1c341ce826b04ce056c1ff803710ae23a4401415b80d613ec2a6855d09ee15ac289888f02e611640ad824308ca0bb24bbc97700aa0e7c40c839d065204fc26389790fae074421287f5053208dc4c1806b09ea13dc27c85750ad6156c28c85010a26149c4c2897a930701ec3d1442580de0244212497980aa0e7c40c8329027e25e403e80730fce06dc3a1497780aa0e7c1ce8329027e204403f8983038601ac27c855b0a4e261c3eb89771303238c3fa4977873e204440c84cb098e09b44bb81db130125de1cf89771031261e194813f102201fc0e1806b09f615342ae88190e1a132c26381e303c207643fa87c308fe1f9c235869108b215941358267081a102422182ec93070e7c408807f00aa20641ce8329027e131c4bc87d703a201ac27a84f709f215d42b5855b0a321404289852712f6260c3fa8299046e2616123895912821e8a4c1c26d12fd260623f87e708d61a424bfc811099a131c1f087a312fb0f44345497b83a2131c3e1897b0fea15862b0829892f71f0c0ab81d10e1a04fc136819f05160a34221827f086a24924bcc4c703c2069c3e1801902a6075444783ff05c200da4bbc26d027e0744146839f12eb08e43e1496f833a117a4b6c07d063e23524a5c1330f4d24ce18b82b305b1015602a84ee91170c94469487f80fa01cc39e467f8a620b622fbc39f027e25744508073003e0c944a545e180fa0c9420288d489e314f419844ef898e19fa26bc45f08ee066c03784258fce1f5c14284cb098e022c3d182ab0e8606fc19cc1af0bc1067626283388337132c26381a3034e01bc0af8974820f0c6c03f8335078a0b72064c2d7008a0d9406880c880ab0414081810700aa066c21281eb033a1fea212c777098e06743fd8299052a08dc14d80d90f4d085622f846303f1066e08181050bee066c19582150386077c0f581e5127a1f4449987e300e6007c0d785d100a508560cd84c508be085419cc33905ed08560cd846107fe117c23b85f7073e015408287f50fce01f403181e1082a1f5c40481c5064a23520cdc5f7099a1314265819b05ee0bec17e82af05760c540268215038607ac49e80e5129d0856265819b098a0bdc26682fb05760c5422f846100de0224212419b8bee0e7c02a81070206131c4ac87f503d60a6414a8237053603643d14055820a01540ce87fb03d6131c0cd419d8996131c13687dd03c207940d18973034e1f2440a815302be074c0ce89771035067603f831712d9015626385f700aa253c0f5819b852a01bc22f8215111501562fb839f020e040c08284c505aa0c9443f819d0656237c49e87f500e6007c17b82fb05fa0abc02a84f109de15ac2ba84d709ea00340cd806a91bf124c24584c703d6237c14c8461048e10620cec105073e17dc16a832510fe133426284cb12de0bdc17d82fd055e0aec18a804d033a070c0f580e5127906762658105073e0c944b784c505ee133417d82bb062a0abc17e806f0112067444587f6833b0674072496f898e1fd440881eb00fe0a6411b82470f86073443b487f898a21fc4b587d70fa20bdc0f5845f06730ce4037487f899a1314265887f05ee25cc17d87d1057607ac18a806f0112222a43fc4c70fae1fd440881e303c2068c14a807f034e1f0c0d4815310fe08143f345f7873e041426584c704da17dc4a681e103ca068c0d3815302be25cc4b7897788be01bc23b8975811607024b9c4c703ca069c00c8971898a0bea4b7c8110f8601fc18d81d312db11844b4c3ff111d17de1368105064a0b541cf84c512d20cac4b587d70f36257417b807b003e0bf42fb81c30392) (ReplayFast.packedGroup 6 0x13cc2b984ed0f621d04011819c803f01ac27a857509a613cc2b984ed003e008c13587c30e720acc029401f89ea15d426984f30ae613b43d987370566007c029c0ef00a5102e0eb813d00d613dc2b58531098a1f5c3dc840b0faa22fc203876a88171314159840f05160b7a204c05504de206417487e103c21f341428931027a131403584f70ad614c41ce880f117e1de4203c3cd012e09041b285fc873b0acc182c4c505ae0a2e1b283cc84df04f426283c9079e0a2c0f081e9082a117c3ea82b708c609bc29785310ae615ac29e84f7066a01ac0e4895a851713141e6813d04ce0a3414582b7117e0db40cd87b90fb61dac17cc0e105cb090400342b7856e20243ea831712d6202a15bc2d5063e0c643eb896b10210a360e481d30f750a2e133813d00d613dc2b585310a2609bc14687d50516079448a428d898a0f341b2813d117e066c3dc80590ed5066e26581e508be1184208819b09010a2e26387c10faa0794496426f898a0f341b2894905660b5a133c4c5079a0f240f6c4cd0926122c0ef845f08c211dc23a841902870db41f14059812e09042fe4055898a015402c8143058220340f6826704de1fec4a5882103a20c9c263806b09ee15ac280828b0f92079c14c8237048e1e9c4a0877685170744193815704d7103c447426780e601fc4b042438996131c195846b08fe1a42066c0d1019907b602a8059104213140a182c1101a0c9c3ee81e10f920754207826704861fec09e81ec84cf01643ee807d12ee07643f641ed898a0b0446a880c828701640a1807b0f4d06de0ec81b68287015402c8821102a0c8c07e84c703da1fec12187dd03a2099c3e481e7053208dc12387a701ce050c431895884cf015402c882104861f740e88029098e077414c87a7046e04cc43b4243898e07840f187c9034e0a640ea8153046e05bc28b854d09f6252c03541ed80aa016441081ed03c2090a0f6c05500b220840f68243886e1f720f6c0590f9201544108323027a075c03584f90ab6149c1d0870f03da1fb40d9846504ce0a341458243047e0a7421982ec84cf119409e81d704d6099c0ad840d08120bb20d9c1d700d613dc2b5851309e615cc28e870f098e07e42b2829d035206940a9815f111e05bc3da840d081208fc0d982ec83db13d42ba84d309e615cc2768059098e07640db81a3034e1d1c0d48153003e06762ea805305ca03be080800c80b30164077826f033a01ec039807f127a079c134822e833b016402a880301de09bc0c181d1065204fc262806b09e613dc2b9856b09da14f429882b7045e1f8c4a781ed033a24f215bc055065204fc02c880301de09bc0c181d100d613dc2b585010a6213cc2b9853d098e076c0728305056e1fdc14c8269046e091c07388ff0ee90ade07284c50582133426382b703db131417c84c503d90c160ed80e5027e074403584f30ae6142c2638103060a1fdc14a826905361162182c1db00d613cc2b9850b098a0b04203806b09e615cc29e84f70ad614c426288d505f3114c19a8331078a0bf416b82af05f109be13684ee83db0b6416e82af078a251417c419d835e251c2ea40ef80b2200c02a819d03da09bc03e807300fe24f40ee80ee84df01544018059033a07b40c184c505f60aec15781c305820ca409f806b09e613dc2b9856b09ca14c418281dd04de222c20788e90f7d0c1602a8183129e249c3de41ed898a070c24582c10926106c0cb8329027e131c142826d03da0c14035807300fe0c1c4af868f081e115a182c1c30916124c20d813f098e0c14347845304021a42182c4f90ab6149c42b87cc833b200c0ce807b00fa01fc077826981ca1e920cec05900aa06740c181d1098a200c1608329027e01ac27984f70ae615ac276851304d209bc1ce840b112a0c1417b82fb05fa0abc33f840f12561e621cec329027e060c0e8806b09ee15ac289892909960cac23f818303a21eec235857c84df00a43f9426980aa0ca409f8059033a060c0e8806b09ee15ac28984f30ae614f424584c510060b04249841b099a131c072852b04d21a3c229826f056f1e841f0897c84df103c275879884d304fc0e8806b09e615cc285839d020609bc13482b7091114ae205880a856f13cc2b9850b056e101e20383d10f41122626387bd052a0a6c3cc845981ce052a15bc4fb0a9a157427b856b0a2614c40e884c702ae103c15b81750e1608dc14c440b83a2131c3e287f702ae103c14c823702e9101e26387f3052a0a6c0a787a0833b01544018059027e09b420384c709161314160849308361a3c22986910996067423f84c709161314160849308361a3c2298691099a132c17b82fb00de067418ac2bb01120c52203c40700e601fc4af44078f9a073c194806b09f2156c293885681cb02440374059898a200c160848b098e125402c80e503c225343e881e705320a5411b824705361dac1bc879b012e0da406c81030d09039602a805903060ca409f80e5080e070c0f181d9129e1ef43f1840f00fa2352203c0e51006131426389248307036c3ff40e580aa1f843dc81d5129a200c26282f705f60bf415780e50bed01664018055065204fc262818303860bdc17d82fd055e0aec02c81e103b61f4c3e7802500fa01ac27983678ae614ac1634059900613140c182fb0032070c263836703b2069402c807d00fe03be43f88950fd1))) (q (q (ReplayFast.packedGroup 6 0x2402a801f03060c9c13582e5056214c42b584f700d604cc3cf826983ba09a2158c32705aa13141e6836505620abc1598971006e0b72172c1c303aa03943e242b1864e0c12135c00905aa007c0c18327098a01541e483cf079a0d9415882b504d6103c17281d100d604cc3cc426b80aa13141e6836507920f3c00482d5003e060c15882b5064e122c249841b05ba1a342978105020615cc035850b04d50b9616a84c5098e00dc20782fb0f72006447d42c785ba216c19a42b5864e0b5426284f309ee15cc2b5853d0a620cbc16b82dd05fa0abc17880368563002416a801f03060c9c262805507920f3c1e68365053b0acc16b852f0ae614f4173832e84d7070c0ea848882b313dc2b5853109e615cc29e84c5056624cc16b840f06ca1eec1e3846b02b107be346840f04861eea0ebc1cb03aa1eea004c055001201c403d807d00e601fc3ce81d704d609bc18387a304ce07ba135c00900f601cc03f873500fa1e740eb807104de09ac44a87a484df076c037426b85aa007c3d181ef886e1ea20ebc79b036e1cd2066c745036e1f6202cc7e1036e1d2200fc49309160332004c009003e01620adc1e903dd016626282fb05760b0440082af05ee0bf4012804709ce15d429682c6803f0164262805500120f2400f826d039e132c193831902b6075c0f4810112de07be135845e83af131417d82bb07920bdc1368197050a132c263826703ae225419b81bf055607bc33e85e303e219d20f7c4cd01fa04b4263873d0b7a1e720ebc1cf0f8a2014012804709ca15cc28881d682b7131417b80fd099a131c158895f0f5204b42de4059898a015400483c9079e0f341b282fb05760abc17b82fd0582007c0e7813d00d613cc27b85730ad613b429e85310a020b5c400802500b2056c08087e5065e0c1c0d780568203131417d82bb05ee132c0ed80e500de02241dc40598012131402a82fb05760b041e482f705fa0abc1e68365003e073c09e806b09e615cc29e84f70ad614c416b8801004a13d42ba84d309da0f3c0ab800d02020cbc4414009803e04f402a84c500120f341e48365079e01640f78809117e0db43b98813012e038405d84ff0ae6142c13787a302a20a8c3f381db01dd0a0e0f4841484df1dcc0e782e50f8507be174800880b313141e483cf027a0b5418f8319112620441ed84d70f46204c0ef80e90fce0a8c024884f02a1002600f81cf027a0154262806b09ee15ac280800900b210dc40488bf0ee60f3404b836506da02ec070881280b3002400f81cf027a01ac27b856b0a0213cc2b9853d0a3a0a1402a84c5079a0d9413781ef02b601640058809117e1dca0f7c4c507920f3c0f4845f08c207bc209890c84df13141e68365101e014c1b680970176038440f41ef83b607bc4b3845f08c60cd202cc4c500aa0f241e783cd06ca007c0e7813d00d613dc2b5850109e615cc29e826d0786131c0ad815705ce002c029896908b6118c1998059066e1a0a02cc2650ee9014e40788bf0ef1002e09e80588013007c0e7813d00d613dc2b5853109ea15d413680550786131402984370e1a0f341b282d70a32141c004800b056a04240cf8283085e0e8a0fac005008d043e01b893480a7132c08781f500a620640f4845f09ae09ae2308413090107d600f81cf027a01ac27b856b0a26014c3e181d784722222087c01f039e04f403584f30ae614f402a84c5021e076c029881908be135c1e48463102205661e78334821f0b54249848b00a62064066c1df08be118423a841880a7007c0e7813d00d613dc2b5853109ea15d42838055021e0c1200fc13d00aa1314263801f05c60b0417b82fb05fa006415d805302b225cc0d381a503b206a40eb887b0fca200418e8025060e147c06641d7864e0c64403895f080200940cec4e900ad0566171828501fa1334450832706321f843ec889512de1cec09681df0f360aac091893f0f9d014e26283cd06ca0bec15d82af00320b0414284c700a607844b981a71262076403584f309ee15cc2b584e50a62100416b819d0f81014e26283c9079e0bec15782f705fa0b8c45083050a5e14c42b9856b0a7a13dc197806b0fb2070c4b7890e803f04f402a826f0812007c19388930646254445f81e112aa1bbc12087a3122e1f9c0ec80ee803f10240eb813d00aa131403584f70ad614c4280801f03c21f5c1ce87d5117e1dac1e6809706ca0db405d80e10fb5007e20481d7027a01ac27b856b0a020154262840b003e014c0ad8159101222fc203877282b3015409e81d700d613dc2b5850102b60e840ac415b898a1f0445f8769079a025c1b2836d017603843e3415983ae01ac27b856b0a26140427985730a3a0a1426284c7079a0d940ce88bf06da09ac21981a5035207d40fb829d08a6223c0b9815904821c140ad443389ee15ac289801902a605c4206c3ff05c109ae48287eb0eda038405f419d89ee15ac28984f30ae6147427281d7098e1f9406681a9034a00540a9815f02de1ec411b824112321dc406880c6819b075c0fa82a30f41014e0eb813d00d613dc2b585130a6213cc2b984e505aa014c3e1803702e205cc0058003046e090416f80430ee60d94066405380d613dc2b585310739007e0358055098e07640da81b70346069c0d48153003e03bc029880881df133426283cd079201bc1b6809107c5014e27a857509a6) (ReplayFast.packedGroup 6 0x7bc0ef84590406007c06680ef03ad080e0ef845708bd03360ef845f08c20ffc06681ed0746001424b848b003e03bc0388203028a0cbc12788870efe074c49b445983be117c16a801f08af084c137441586d2250a209c4970916092c0bc440783a61ee2066c1df000a133426284c7019a099e0838784819b07b40ef8005099a131426380cd03df1e34083c119023a026c209806e819b001426684c5098e041c0668283082a1e22066c4c503da0e8c00f82c1020e077c22f846107fe03340e7800504ce05140eb806b09e615cc29e81ef01c21f0a0f7c46303da0e8c1738330820f077c0f683a308be118c23083ff019a073c00284c505aa0c6400f81ef028a01ac20384f309ee15cc2b5853d0a62041c1988947102910ce010842f81aa010a066c1ed000a133426284c7019a07843c084158232047404d826f08270224098440b85ae21e42724409800a1314263878508121f42066c0cd03be001400f846108be0b541ff807111421f643dc831703a603bc0a280e0819b01cc03f80cc881322f408e440785ce101a0a2c141028a1ddc4438790880f100403583ff09e611742b9846309e11006270893287b707ac03743b9892e122c03781ff04920cba1d1c07f00f61e921cec4dd06670a9c197c90b123d0c9626288b0863b060c15587a906370a8c48f4307916a1fc215bc97303360ada182c4c7042b07ac14c8237052a0a6c44485110ae6147410a42f1834a06a42b242e583361f4216dc26d04821922163c4c51165056e265815a856b1fb41b4876c8563131437941018562076c18f832501ca131440d881102020f22158c4c506320c7418b81d710f60f241418101101109ae263826a83df13141e683c906ca0f3c0f7429d898a131c344413f827a04fc3fd4265898a131c4b240db83ba036c194832701ca09920acc32b063205640eb426b923a0a52121c0e70086000c0b7420d89be01aa0f6c1df11e9024604881d900dd075e262831b062e22c20e5c23902e9038603584f30ae613940238003111d01c626381a3041a01ba02ac2d505ae0b7415782b312e200dc40c40098e7e06dc3e84005800a131435f400580120014038807b00fa1e7c3ce804583ba01ba002c1cb008a08bc02281cb03c2001400484c50fe61f8c1608283127623b407040458396011400284c500aa0f241e681d7012209ba0ebc4cd0286202a0e5c1cb03ae07b4228802883db075c02a815903ba03920ebc1cb08a2001400484c50fe6075c16088ec8397131402a83c9079a00240c181ed0396082e46c81828397015400484c5079a0f240f680050fe61f8c160819b116e1fd417480e0808b001400480450416060c18e8243045e1f8c0e580e08487002402a84c5079a0f2400280450416060c18e81e106560d9426684c703b6090c14c8237048e0cbc1f1836d0faa1dc40e888da8487002400280450416060c18e895301c1082e19584cb098e07a4141845f08c21fcc209829504221202022c32b00aa00240228183063a075c0ac802883af24c40704159898a0f241e684cd092e122c26381dd05320f8c1b8824c820b01ac45280ba808b0cac00280550996011408281c308be1184240841d08221fbc0e387c0820b015400480450656001426281050fe6038416083170fe9041626584c703d60a5414c845f08c20a6c11b846309020ffc20e84110fde21943e040e1800a015426283cd00121fcc45f836d0ede1fe409d80e10415011619584c507920f342668143003d001602a84c5079a0d941e4800904d604140ac81d7030608bc19387e303ea1e7c0e5813301d201ac27984f70ae615ac2728531008a001416b41d785aa131402a83c9079a002424584cb092a07a422f8461060a0ffc209848112de0f6c197837711be1f8c489896d0fe90566135800900aa05640c183270562075c298856b09ee01ac09980290f3d056616a826b020a0ad40ac831f00aa13141e68365001203f426684cb048607ac0f287f70fc61fd43e888950e7e06fc096879f024606bc2d9424385aa0ad4249848b098e117c230846307fe106423987f70fd2090c14a82db05360a7215ac4930916070c22f8461083211cc3e281c70fd10a7629a81f90a52148a121c2af056625c440841f58fee0f6c3fc415985aa015426283cd06ca056403584f309ee15cc2b584e50a6207d416b4159801204cc46381eb0f3d041613584c500aa0f241e783cd06ca002418c815903c207bc0c1822f0fa21f8c0e8846b066a14fc29484fd00d6041412141ef83d20b1a0acc31904d6131402a83c9079e0f341b28009053a060c0eb81ef020a01ac0ac82b483df122c16a8493083607ba14ec319058e070c0f581e50fa21ef40ab829d05ae0abc15989710fe90a7629785330ae6153429e8517066a05c423183ff08b509ae16a84c500aa0f241e680090916131c24a826b0202076c14e82e50306224c18281d1065e01ac18387f505e22042197c0fd098e04cc0d8879f048e0a62183c2b306ca13dc2b5853105ad0c160f084c507920f3424584c7092a1f643e882f187b60a64123837685cb076c263845f08ee1fdc1018294853b09ac0ed84c500aa0f2408081e1079e0f341b28009098e0c641638183053a1fd43eb829903a21e8c11b82470266236c3b9429d80aa13141e6836507920f3c18c829c858f0c6422f846108c60ffc163426b85aa)) (q (ReplayFast.packedGroup 6 0x2643a6816501c61dea021c00501d22464021877d003a00940af801b05721e1a074c0d1018e08dc0b78003008d01ce000803700e60784244888705b2119424484c5098e047404d8887121e0b5444980e9021e1dcc3ae802101aa2202087c4c5098e04740498887121e041403584f70ad614041e6836511c202ea074c489098a131c08e809b0126221c16a889301d201ac27b856b0a020414087843712c6250c3b0410f8eaa10543ee410588b21de2074c7730eba205406a8369020903363f387cf086e1fc2039c001006e24c40668887066200dc0008931019a1314245888705aa125407483cd00e60f22074c001126200dc066888705b21314263811d0126026c16a889300d613dc2b58501062a000401b8931019a221c26284c7023a024c24b848b049e0b6416a889301d2043c47581a905aa122c249841b08022214207868d050e0832087c9050eda0ad42fe40e9819a221c16c82d5112609bc0f7810f03ad033616a8893000a1e543bf81fd081e00143c1807d04720832000c037000a131426380cd0002056c0f482830f12046408e806f013606b2000c0cd006e03a44438331006e0334074888705b21314263811d0136024c1468001079a0d940cd87690ea61f0c06a80bb0a06156c27c82f900d5066e2628037019a03a444382d9098e047404d8017051a066c17080068337131400083cd06ca00dc06680e9110e046416c84c7023a026c11f81e501260a341ff819b1172055c28b89690a9a141417c87730667090406042f9892e122c127803705d20cca000c037019a03a444382d9098a131c08e809b051a000448887690ea61f2406a86c31101000601b80cd01d2221c08c82d9098a131c08e809b047e079400b828d0336001c170836702ae0ffc4b488b90642145c3bb875f0a9a090406a8000847f0a34265846108be01bc0d6848108221f0419880078ee2001c3ad41ad899a10320cdc755000e1daa074c28d000a13143c1878b0f121dfc03e80e9079a0dcc1b687630f1e050417c40e9800a1e240cd878102ae10c421c878300fa1c1c26284c7028a1e44457888f00d625a427b845b0ad6118c2898565111206b40cc84ab047e1a241cd82ec819b00dc26684c5098e03a408c811d013603340ad81e900de10360458130819b03a44438331006e0b6426284c7023a026c14680cd03ca09bc204c7c306cf1dcc3ae8007848203540034331828204dc3b242d980f601f43ce426f85660c7c14684c5098e047404d8093110e01ac27984f509ee15cc2ba856b09ca134c280851304de0b6418ac7690ea6179c4a142d9898a131c08e809b0126221c0ab800d00421d2c120888884df1314263811d0136221c3aa84330ed503a601b80050f061e2c0e480e903d211841ff896d03fb04dc3bd40e985660c7c01b80050f0601f4262849709161dfc0fe83cd01d21e3c1b88763049e0aac3bd824105461932074c4c5079a0d9400282d70a5e15cc272804901d21dea0fec0050efe03340f2878102ae0c7c0e4807d098a131c0a2879100d6178444784f30f260ffc2b9845b0a3a14f4231847303ee1e340cc833105ce1a22066c2d5118d0246489893b0f9d00de00284c5098e033401b87850306047400b8091086e23c2048c037081207643e84037819a133426284cb006e07840ed810708fe122419582f705f60c541374037800a1314263803701220b0405ec2fb0f12005c08e4091806e033449884c5092e122c2638091110e0474083824f002e024c04d81d903fa0f341b282fd06ce10dc3e188090ee61d740ab824101aa0b6405e4367910e1f5c3b58141040d0bf63bc87e10f9a203c0a0824102ae11d416cc5030ab61454206817483fb076426284c7023a026c0498887000a05140eb820711421f0c3b9875d02ae090406a864b0172066428185df0ab607f428a867108a605d2103c4c5098e047404d8093110e0c8c21b87b90eaa1dac06a82410172140c2ad84f900d601ec3cd41d7800a051426284c7023a026c0498887104211d419485030ab613e40eb806a8123131c24481d90346081c0374037819a00142628037079a0d9404882e305ee0bec17e8017055e0aec43887870f2a14dc012832705be0d9c2974091898a00dc1e6836507920b5406689310916125402a888700e70ddc1c588e10b49015616a8893000a1e543bf878b0912103c15981b505be1df42998155124500de0668931000a13140a2803705c60bec00b82af10e21e5429b832705b214c42b584f700d601cc1d188950e6500de24580cd09260b5420d8931092e125444980550122221c083824f06f207640f78401086e00dc40a84770ee5100626284c7023a024c4438005028a1de44b187cd048217f40ebc07b0f510246002878d0122122202ac0cd05aa224c00281451262131424b848b098e01fc2008887023a041c1278093013607640f781d700d613dc2b585310a02015423a83690a49100603f82d5112600143ca877f0f16103c2004107899a131426381068913001446e40d98ed603643cd447f800a03943c6447786d21b9a0f7c48b09260b5420d820303dd11d63bc876104ce1f32232c1410ef21dcc22cc4370ed5099e120885c83af0b542458493083620843e48777081e075a101c7e1081e1ee20f7c7b90ed6075e120866e819b001426684c5098e077c13381ed03be001426684c5098e) (ReplayFast.packedGroup 6 0x1c54391885905b500de020806311ba01ec034800700fe22fc16a88dd04da020c21b87a3064a0ca4132897f086a1094035803700ea1d0a041c26d117e0b5404684c5098e1ea44ab806f10ea00dc2e081230e9101ee034807b00ff01cc3fa407b8916124c20d826d00f61f0c4048819081e1a3203ec20100dd01ee136818b086e122c249841b098e1f344078823080a19ea039c437030501a6000872700cf10dc396406383be0004031806580421c5a031c041003e22fc0ef800100c6008442c406383be000414e826d00ab008439140499022020c3d140478fee020c3cf404380021c6404187288083001c00084c50e3e1f5c3dc80290fc20c8c02088bf079a1f541b282b304060b7c299854d030e145c26a87aa8083000438f808d0f021f5c3e887dd073e0ee201bc08d10ea07ec0f9402983be000438f8021811a01ba003c007039e07343de4007880e1f42002c237065e25d41cf82390f91000e477845c80030014000822f0006000402180048007000400284c703ce0a6412381b10005001626284c7004201040108001000a131426380070f02078c4924007800e00143c1877f000200a4001806500ce0c1400040218042001c00080290002221c0f580628043001c001806500ce000400284c70efe1e0c010888d03c6069c0d482950532054c0dd4021800a000c03280670002131c24482150f01001e001806500ce000400284c5092e122c26381dd00420a6412688870ef604e43c888bf0f12007c14580548007000401b8003045e00dc0018047000e000401b800303ce131c14c8247046e0a540f084c5058200143c487810ec6040406f88ab00d6074448e8794806f000403d807f04d20b62001c007098a131c020800700420004002877f0f06071c00180288043000400284970916131c0ee8299046e0934443877f0ef6039c02484e50ae6144445d81cd03aa1e044b98794800f000426284c7000e07840f3829505320a6c11b8247006e0e8c4c180210232047416c811f012607b426880d8806f000400381e703c200dc1178107098e000414a800509121e040e2891d0f0500de0008007098e079c14a8037055a011e000804383ce041a01bc001000e131c0f38299048e08dc0f080050f1612243b180df006e1e0c456831f05061e2201bc001098e0a6411b82950536001426281ed0ef61e3418b806b09e613dc2b9856b0a1614040a880bf079e0f4447c40078002125c24580070042221c16c8023849a240a010c07b000a1dea003c001092e122c263800703860a6401088870499008600080050f161dfc0e381cd03aa1e0c3c08795036a06dc44681ed0ef61df439981a90f1a039c011891905fe0672003c001000e238c44380630001001e0038001050a00143c1878b0efe0084191820a8043001400084c700d6227427b84890f0215ac0f585130ac1001e0008005092e122c26381dd053208dc12688870efe1dec003806b02b209ac06d400789e613dc2b9856b09ca144c1214001800a131426380010f0a047400b88f1000a00044798785098a131c08e809b0eb2035401b82d911ce001c3de81e10fa2024421b8183004a00844404025863e0a0c3f94007800a00044798007004304d43cf4007806e00043f1800511e61e1426284c7023a026c3ac80d505b20594272857309fe13cc0e3809300d602ec1908365079a1fea000c037000a000400381e10122008401281370662221c3bd4025898a0b0400284c7017a131426380250082001426287830ec61e5403e832700d613dc2b5853112e20abc16b836506d20f343c84025800a221c3c1879500fa0c9c03584f309ee15cc2b584e50a6225c400b82af05761e1c01280c8804307a44b7815a800f131400082c1000a001c0328069028a0f344b8833106ca0abc15d88870f0e1e24012840b008d001e01b828d098a000416082e3000a131c01082c70f121f0403e8887023a026c0034021806e000426284c70042010608e801705f50086146800305c600143ca87830efe14dc193807d01c1000e26282c1000a25cc4b88017057621c43c387830f121dfc3c0802500fa011c272857309e6144403588b906320ffc202878d08b611cc3c940018002000c0f08489110e1194000800303c2122426284c7023a026c01b82d9110e033448780730082010c43d88090ee61d7401080d5113601ac1948815079a0aac484836d054603d42d140438002000c0f08489098a131c08e809b006e0b6444380cd121e0104082804300d6224c190832305d21d8441080d5079a0db415587a901ea0a8c2cf404383c20414279857309ca010c21b84330ea9010e279857309ca10cc3b0400380e6000401b89310086221c1988037000201cc4988043098a131c08e809b05b2221c2048001126200dc0398043110e125c245824f01c6000c183832305d20c72001c8eb098a131c08e809b01260b64443806b09e613dc2b9856b09ca140423a80e9000624443b4842f0ea5000e03584f70ad6144c27985730a3a13b40d481f7110a114c485888f02e60b9c00181550482015c3b381b90e6103a63b6875704ce1eea071c4c5098e047404d8093002e221c10382fc808700143ca84890f061e2c3c4877f0646010c0a08145117e1d8a021c07d000a131c03584f309ee15cc2b584e50a26010c3b18241041a05bc229815305e1010e03e80050086)))) (q (q (q (ReplayFast.packedGroup 6 0xaac01a801d009e00dc02b800b053e1e6424b848b00a622fc12787650482195a029c7a90f32124c245841b00f21e82005c28d027a000426282a30102002c3e6871d0dde0f24451805880170204151813d098a014c191806b09e615cc285800b00b20f22005c13d01020c8c03584f70ad614c400084c5079a0d940058715117e232c392405381020a8c09e8001098a1cb41e483cd06ca0164286850f0ad6156c28084f900d60c7c0298097066501661e78087005a23140a8405787860a3409e84cd098a04b41e483cd079e0d9402b87990f52242439a807700d6002c27b87650ad622fc29888cb0f41015e09e82a30102016439c812300ad016609e805702461d24191800b00d61cc427b818d0ad60acc207853105bd015e2628058806f0014155803500c601a40328037010e00b4038839d027a0204146832300d613cc2b9851d0a16015c15183a100f6012c0688151112e0f3c231834080f70c8c09e881b08d606ca03cc40f0d5d01c602b882080d30004262871910b224ba031c2ab099a04b4031806580ae1e9a031c2a300ae01543a3404f851a04f400084cd098a1c843dd879d060e1fc402b87ed00c600b404383c9079a0d9402783e300ca01a445f876d120a025c44c80c080d3122c24a87e506ee103c46788c303950196263815302aa06940dc87ac80c704f4262873d00ea01ac27b856b0a620f341b2800b0eda22fc466405582461722020c0010e5a10dc38f4035800a00d426581e5098e068c0d3815f038206a40cb82b7051a04f402a804100021c6426c82a31109015600087210083021c0374035800a125c24584c7003a1f9c3eb826d04920a9c4ba829f0c89007600e8005051a04f400084c5098e0aac020871d0f721eec3cc808f04da0a8c040867705d20e7c03587c909e60f242b983cf0a16053c0a88121024603443a98739006a012a020c00505560074020805504da019414f806280cb001400e804105560154136879d0542018e263867480ab13141e483cf05560a3426387cf0f360a8c040839d0cea04f40818055029d01660a785c500ab143c17488f680830014155828d027a010402a8063073a0e7c3d382a301020ba403584f90ab6149c02c406380ae1fb202ac04d065625741ce4041899a132c26381bf025a0104136805500c60e7c3d383390e8d018e26284c70cee179415181af0e69015626284c70f3a1cf43f68123073e1702020c4c50f9e1cec3cd87dd02460a8c1cf85c4806f015c3e4401d806e1ee413680050f76010426684c5098e0aac00e8799010e00b41518677073e01543e4405984720a2202bc39f073900de0028041051a133426282ab003a021c016803700ab0f241e683e3009f0e2c0254037810e04f401b826d02ae015427a85750a0e14640cf81a903e6013c08f810d0212025c4ac405580a21fa43d2881b0102241a028c31700d60214468404f810e063a01bc4cd07c213143e7879b0fba1f64151839f07a21a9a00ec0050556133426284970916132c188812d006e0f241e683e306e2093c00e4037899606fc26684c5098e0f84027826d006e0e7c2e086810d0e19dc2f28051028e1cd2027c4cd07c21f3c39d879b0fba1f6417f82a307a21a6a020c28d027a000438e87290e3e1c84042831700d613e42ad852704da04f400084cd098a1c6401082a307920f3414483e304820dc438a40298316061c24984cb07f1007626684cb098e0c44096804104da007402782410f8a1e640148738809f131c3b2877500521cc2020c7d90f361ee439d876b05fe048c12085b6806f131c3a387a7103600a609182ff0b7d008626683e10002131426388590e561ca438c83d10d0d007626284c70c920b9c3234005800200740ec8065003a0764000805500ae131c00e81d9034606a40db81b5032e125c24584cb027a008416a80ef01ca00a4002824f00c6062c23d8037102e1f0c40c881108ce100c37e4037899611ec26683110082016401b804f04820ac43e284670f9500de01b84530ce101663e6824100b1018e249848b00d10166262881d00b2255c17f865a805300040148726800b007426381d9034e00840778015036e133424b848b0492031c076812f05521cbc00285ba805300043968323005100de262866705ce1972010c13d00ae224c263801d03b2068c0d481b7036a0394010803680af00740ec807108bd010626584cd062213144ac87750e620bfc367403780021c9c014c0010e3a1ca438d871103a6009c17f8079003f174402b401d803a007c46e813d0fea01cc3e8401f80521e140a08145003e1d8a014c13d027604fc3b7801f917e007a00ec03700522374020807f092e122c12784c704da00743e187730482192a00ec4970916093c0038063011a007402fc23900f5013e1cf895904821f2200ec26d098a131c32482e9073e041421b82eb012e1f344108157079a0d9400580c10a0614042ad856b09b6146c284800d033e042400e804f0352047c02f874880f708ec3b440638002019a020c02911ba125c2458037049e001c00084c50e3e1f443dc876b012e090402082d500c60f341b280c10a06156c28a81870f5605540b740698316105a031c4c5129a19aa020c49309161f5420d82030cdd00a600081df00ca07b401b84cd098a00a400f80410792050c1e6404183be008424b848b049e000426284c70e3a) (ReplayFast.packedGroup 6 0x131c4344049865a0c02023c4a306ad01162b88544808715c42a140238af6008a020c5530aa100de2a9854a806b154c2a0402f8aa614ea015c5630ab100a62b18538804f160c2aa40258b021322011c579099100862bf84c8803f0efc2b3401d898e09ca007c4c50755003626283ac801713141d44009898e09d2003c4c704e1001617180048003000439340058006125c2458005110e008a002c00303ba131c14c8003000a02340224005898e000c0ee8295000a08144464005846e000438b87190266000438e871f039a10dc005872c8007001c00187e7054e125c2458005110e092c3b9887d006a1fd2003c00501fa125c24588870496000c153801d000e23cc3cf87e3026a00243de81e102fa02443e887af086e06ac0c18025114d002615280fd11e604d426284c7047a071c329864505d2229c0d4819911d61f42003c0050006007424b848b110e092c153832f05d200240f0817d012200a443881410122125c245888704960a9c049809b001a001c3cb874f053e08ec06b4007828208ec003400d82821e743d687570476009a004c005092e122c443824b00060a9c00e800d03120022003c4c701020a8c442806b0c8a13dc0cc856b0eaa14040034009910e007c146805f065e0ba400784cd098a124c26584c702320474049809b0262021c02e88eb07ee0c3402580d10042050405c88a500110086010876a801b0aac44384970916093c19782e905d60a3401484c5098e0474049809b005e1e643cb874f04820554015816f001a046c28b402f898a131c08e809b0232047c0a0828d110e00bc04082a300d6221427981a90ae623ac285814b01a61d440d58754805f1eec3ab87ad120a055444c80068053221c3b2876d0ece04dc04082a3110a06a40d588eb0ed5007644380010e461c8438a81c902820aac26c8719003a0a8c47581a900a6221200ec88700021c8426c87150e320504151801d0e2602540698001110e1c542628119023e052c286850f0ad6156c28084f9017601ac1b28321079a1caa00ec0010e3e1c8426588e50e2206fc0d785ea8013014403587e901021e92003c09501a602e2001c00100060604391800303c2001400087270e3e019c0008719026e076c0f08887098a131c14181ed006e0ffc20980150239000e00280fd0002007447987230fea1ef43cf8135030e062c3d787fd047a0554003819711d60764004820900ea000c498818311da100c44740078f7a001c3e88889086e145c0c1854d03da13ec3fb80471241007e00f832e803b001444384970916093c014801c801f00bc26684c5098e003a013c2a101ad008626387690eca0a8411c86450332177200fc2e7003e08ec330401f8ed21d9415082390c9d00764438001098a1c7439387190e2a074c09b824100161cb419184370e3e23ac0da81b703521c6c3888075004e007c173866a8017000426381df03da1ca4021831700d613dc2b58513001605d40a98157034e1c7a005c1df1229001600084cb000a078400587850e2e1e0400e878302fa0a9c3be81bd053e06ac2f5401d8016001400081810e2d002e00281e1001600743fa87d100e61f8c3cf80810266000439181e1012207a4012845f08c605f449c401d800a002c155801d0926132c0c2817d07f100760f08001098e1c7c390871904da0a8c33a400b800a000400e800b000a06040f08040801700140008021000a076c005846107fe117c231828303da0784262813d00aa1f5c40880491012073c18c806b09e613dc2b9856b0a7a14c419a891b05b9015609e800503b611841ff828303da07840c0803780021c7c02187290e4a073c18b82b311a5002e0028001001600860c08722801700140058001003b0604393400b800a078400582a900421e9c3ee826d05420072010c39f04ca13143cd82a10d55002e00281e103da0604000871f04da0082002c00b0efe00143c28783092e122c153803680a70ba418d404f80662152005c00b0f7a00143f181c70fea13143cf81330102013c0c188ed00d613cc2b9850b0a3a014c15281f908d60f241e781f501d60542029c79f02661f8c04087bd038e23b403584f30ae614740c187f500021c8c3fd839f00a606243d78155054a042c447405383061f8c265847d0ffa11a4158404f8fc61e7c040813305561ef40e382a500b21fec029804f00d60c7c3f9805502ae0b9202ac0010e461fdc04781c700aa118c02b404f8102071c27985730a3a07e4231804f08be07943e840538fc61e7c040805109e613dc2b9856b0a3a14c402981f880b313142638321073e221433b81a9033221343e84057810204cc0008723098a0f241e688bf079e07d41b2876f012e037405d84ff0ae6142c28e814d03ee047c09181a903e61cfa02ac32b0266131422d83c907fe07d41e688bf02e20d943b78517012e03742a685050175013e27b856b0a26013a029c317098a118c236845b0ffa0ffc20883cd0fe60d94464404f838e118c22d83ff117100de124829f0472195a01ac29f0cad007626284c70cee0e7c21b8820801700141558035051a04f400084c500161c9c3f388190f460a8c040801d102a00dc1e480590a1e156c27c852100d6115444b40378f4613343a1812d00a9007600087270f4604f426684c5098e0ca403586ab0cf213cc08185730b92142c46b812d0296021c462400b800a)) (q (ReplayFast.packedGroup 6 0x1ac14d816304a209742cc406b82c601ac32a404d865a0b9c026406b84a61682014c2fb062500860ec81a0800f0efc003834d01ae045400683cb06ca0e2403a818b06ba0d841b780ab0162015c0b2849b044202540358021010616c2010c02105c6006c17780410052065a04ac449027501d616682bb05e9001e1e4800680d716b413086fa80af131c11283ed093d010e1c784c2800f06240038021005e0b3402b402f8882110c2f94021888610fc2ff4007823e001c01086bf094a010416682c5077e131c3648067005e0f141a488510d69010614085ec805f00bc16680750d99008600383bf098e041c01086cf0dea062c03386e50de60cb401585ab06fe12942fc828100820524355814d04a619aa015c3bf02e1008625283bf00420dec1ae8363069602bc01582810bea0dfc2c2402b86f60d741a583430d760f141bf88510b4d00861df815b00420a0430085ff0be6062c19682e7009a17d2010c15b094a0efc010802b00d6010c04a82e7016e062c37480bb01ba1b9a05bc7010dd602ec1c486ff0b62037c041c2530ce5010e2bb836b01fe010c1df83c5088a0d241d282e701fa05040958661015e02dc2d3406b894a008401583bf00d6025417380d503161a942fa86e903e20cb405d80830dce107425740d58e021ac4375832d071201040a485b0812b1b540c586cc80d715dc1b583bf078a11141d2809505ce03f434f812b029202bc2d340078312001c166806b02b60cf406a82810bfe17e42f9832d05ce21241ad822d1079035635f84a5059a0b14082818f033200be173802f0d8d01ae1be83850b4a0e2435d4007831a056c0838007050217fc2fc85f3065a0b9c02685f5071209842c2404d878a01ac2224007831a129407f856f000e1bcc08086f1021e037c0c140078232063c0cc82e7000e00a62528021005212ec11583bf030a0cb4181804d026202bc13080d483331b341c4819784c2169a0c7c4a50aee0dac1e283a50692214407e82550282198208cc3bf02320d841a1834b031e097c352418f894a0f1412f88510d3d06361df837b06fa0e141ae8363069602bc2d4414784fa0a042f54119815e046209fc441088610fc2f741298882110c2f8405788920efc263830f0626015c1fb83fd0932126c0948050823f17ec22182810dda12941df84c7023e1bec03386f9020e1b4401082e7005602ec06e86f6823f17ec22182810dda12940ad86f9020e1b4401082e7005602ec37b825f0d5a095409f866c81c30efc24c83ed07d6047c1b0407585a20b2c1df84c7069603841c380750156051c258801b044a127a0a3c3e905c101e61fb814707f9001e0a0800701fa065c03c418b86960e1c1ae415b877e056a0c4c3c901ae041c17b41858ce21c04374825b071216ba0c1c2550cd505c61c78170830307c423740df896e037a0bac28f055103861a580e0820f1134083417382ce0d3a0b8c0af06c50206263808081c30e1c070416f84fa0a042f4413382661aa2094c12906c1059613b88670039058e12f825504c21652002c0af00090206110808082bf0fb40b383f882bb11241f4842107ed056e224807282b3096c301413d889204f20abc4c7044212cc24f41558896041a0a7c449029d054e1a286e281d7198407586d282a30d1c01a413f851e05dc09f414f827a0bca0a6c221000e0a3c25980d3049101a61fe83f9059e01a20a5c42b0901051e24d8050806b128c01a40df800e0a3c06f407d842601f206fc0d301bd051624884be8287110c22085d682830884147801c827f12dc06f413d85860aec09dc42b07ed04e6128865e826f0fa421083f8826b09442dc413384a219a208fc0ab003504762c9825b0c1d046e08d861104f2185208dc27d04f619d2035c54700d502f605e863e8233098412f85a2821f097c355410d84aa194a085c6b104ba16c2084c2590c15041e1e0807281c312c41ba407980f2120c242843d017e0e9a03cc57700f20dac070410584be1a62080c41f017903d604f811681df0d4c24f40ed86f20dd4062839881d7085c04b40e9897a12a431b40e790720a7c41d40e58b22162412c858681c70e0c31440d78762035a05dc43f0175038624383a681af045406b40df8442092206ec427095d036e01d80b481b3036430a82610b39036612f82630b15035e1a6800e80a7127c02983ef003503562cd859304aa16c2069c163077903460ae8178808301041eb40cd87ba133a002c3f709320d82000c0050001032624c848d06ed031e25984be818301b423040bf8056152205ec4a7097902061a584b9093d01261fc83f7007e0202017c02f009102ee22983e7087502e61c784c0812f12ac1f382ec812b01041ea409385ce1112048c49b0461011e02380911076049441840478126211a01ac035008d024e41a8127105502460908123104d01060208024800f0a3c1108006811b0e44261406589660192042c1e3052d020e01084e308e100e601c830901030aec1694035806a009203fc4b9049501ee108847c80f30084015843c80ef12641fc83f7007e0af4169407586960d7a039c4c7099d01c61d784c5099d01ae2a783d280d30fb400d405f87da017a033c449099d019621484be80c70ecc006405f87d6006a02ec05305a5016610c823080af11e4267405585720b4a029c2bf057a127a017c02f0049012e018804a80a3) (ReplayFast.packedGroup 6 0x14201cc0c3049900be000800d089210ac0af82c90036029c1e0802f00020034224842b02be0b2400d80a7078204ac000800d089210ac0af82c90036029c04f803900a70e4c07b403980020034224842b02be0b2400d80a3013e001c005803900a6020c00f807e80a70f041498003099d014634c80d900c219ca01cc00105920bea017c3550226018c01c812e803f238c14a400d88920b3c039400b878210ac224821110a6133c24083f7061a02b2003c15500031124215800102d2082409b83f9092602f2000c00701761124215886d00a2000402d4007889210ac00583bf005e057c048801f000e0efc00d8053015604ac04f80a300aa00341cb80d500da01fa02ac3bf00a90186128864280ab04c40798041810e0182017c2110115007e1f582cb07ed002e224842b02be01dc032815d026e0fa402a816d0092002c05f886d0526000c028400b90d60b14003886d052608a40018041003e0f2c005401f803e001c08d802f00e9019603584490126112421580d7006e01ac03d814f00030194028818702f6000203dc21100f501ae224842b0172112421582130402032a01bc3fd07f20fac169400d806e01ac00640d984b2097c30740d7889210ac0b680730066065422b819081231124168807280f701ec04882aa81ab018409840bd80a202e202ac42b089204dc1f4817701aa05b402a408b810a120404580bc81ab12dc20c40cb867e118423d40c185ee000a05fc4c700a102261f68088801f044c00740bd815a133a05dc13d05e902e604280c108f902de01f83f6815b23f40964093898a0142048c1eb08c10226246849901da006a026c04d02a61b62042c33f090101d635b86b300ea1af2036c06d0529020e25c80ee810302441fc4079843a087c00d407588820542032c05108fa21bc001405b89260fe2029c3bf069e006c055835e803f007c029802984be00a2029c6970d260e0c34a400b876a002a007c355001d003625d800d04c60562028c3bb099d01361a383490dad011605f8350808312d4029403780d60222017c0af0c5500ae12f862a805309443394025804a1a72013c02704be0422013c10d0c35009609c862e804704cc31c401d842e12b40224007800e024c10d8872800f10b400e80070c5602b425f84c309620e5200ec0070456024c03c8107003a0454012401d8082001c1158093020e01e4012822b003a21b407e84a5000e08ac0498107004611042bb802700f200a425780b880531294220857706d6020435f4023800e08ac0498079095e041c0114025828a00aa011c0c7005e008c14085f280471b2c36784a5068e03aa00ec09300f2008c08a8025028a0072012c0c70125008e0a380790176019403c86c1094a001c014813f004615dc2af8027004a02e401b813f068e013435782510cdd01362528577004e014410b804c80a315dc0138097009b19c40428660805700ac0284025800e02dc07e8024806f1b3c37986f10bf21aac19684530301009635f813f004a00dc35c80810d6900a603c805b009a0b24088844d0052020c0b38068809b00a4226804d07ed019603c8093095e131c04980670782001c032802f00ea03f405e86ab04a219aa05ec4a5004a00dc05e8347010203aa05ec66304a21a8205dc4af012502e636586db0dba1b7c042c2e70175007613b8085003902de015822100a301440b2801107f501e6216809280eb1124214814500e9016e2268079059e016a059c2510d4502c622483fc812718ac04986c9015f095432c40938c561b240ba810481030d1c1a84011802200641694075805601441fc4073885605b41fe405b805611341fb83f905920584041405782de187413f85da80530f04226801300b60b3c014404d87da0fac041402b89360fb40b2401f8c4e038c310401581b2042c314400d80d60392003c02b003e013416582d1000e0d2c25880570105001e00f82cd098e0efc0268067067a003416882cb000e0f1c31e864100e602cc03a809310960d641ad883f010600541f681570196227c4204075877e02bc1c7835f091e02e2026c02b003e0134006c3bf069a045403a800c809b001c00f82cd02b6190c0268389077e131c26783f101020472026c63d01620132059c32d0c3d02c6314837d0c4502262c8860d04ae187200fc007077e007c1a68361016618aa00fc01f0057086c0598232803f007c01583bf0316001c31e80890127162c1bf86228113001c1df801f0316131c03381070c7a0136026864080e718ec1e28636809b187c311804d0c49007e00383bf003e0d2c1c483610166190c08e8081077e0d2c1b080b101c1007e1df801f015e02dc00f80af077e02f4003801f015e02cc083864300e6022420e8092816f127405e4089893202241fd80fd00a101ce039858f070218ca049c6430c7a03a42b685470c7618c404986368113007c24c8343000e02cc05781070c7a190c039808901d2107406a4089811218f2039c38506fa163200fc3bf06c60e5c1df801f00e604c2044c56d0a8e18ec1d283510c5901ce15482ad05220224037401f877e041c1b08499093a007c03980fd06860d8c1bd8007016e03561fd816d02e502de1fa82350c86107421180b6817b0e5c1ae40b7894202f42b681430a8e008c05b827f0c2e0d4430d40b78bae0d442ec40838106006c088816481070894113801a80d7))) (q (q (ReplayFast.packedGroup 5 0x2541f2805f007201bc00e8023004a0104014801b0c2500762e685b50b9e172c00e85b8808711242158187090205f4025802f07ba03c406688c10085012e2158027005e112402583f901620fac019804f00da0b4a013c449085600bc03e802708fa0cec1ec83db008500d601a86e080c30034030800f00e5019606881e900f101660068064808703042674041801a01ac31a80b30cc9007e006801f015e1b24216801f0082169400682530cb1010603d80590c5612fc246804100f6010c36386b900b2010c03a84bf09621aec2578345001a196436285ed042e111c140809680f7003c34c862b001a094432c4029801a00a4006864d04aa1a5a022c0450d910036022800d0d9101d625184a50c4101ae035825500e901ae30c82590c11017e1f4806a8073123401c805e808b0184015c00f0055007e007862a8037040c1a48044801f003c00d4003803e000a03cc17b02fe11f2031c06302c9012e02581870676120200dc01b00f101960ca8065032101e6364805900dd01b61db83e080430084069819280c30184156405982d6218402c806c805f10ac03e802e80cb076c0bc4055848a0192022c4410089014607d809901f1006602880550032210a03ac25f0ca101ae062806a805700ac34c406b87d601aa033c30b00cd00e61118038805f112c017406d80da0ab2037c06f0cb101ce03a864d00e61852030c20f00c101d603a825104ba165a03ac60504ae162a039c2530b3901be12c869880db2404154405b808e0a84142829f00b6039a035c2e1019100f6435803c80d304d42da402f866e1202012c02f0049019605080ce804f11240a5401b885a006a011c027004500161db8004808b0b9c022843a80c7026c08b401f898e007a030c1ff00dd00f601e80b480b720bc09288448033049441640178032005c114401d888212941a482e7003a155c21d404182d2113c1fc402d805a010202ac127024220a2029c2390ca901464128833024620da017c02f0c9e097c303402f84b2095430b401b82d60514118401580f2006c0548232801f0864439400d885a031a005c44900e5001e01e82d2800b0e341ef4001889210ac000816b01010006224842b0002001419b84810426217a002c001000a002c00a400580020f042158449000e0b34002400780020034224842b02be001c1fb849909360fac00784490856001c1fb83eb093612640af80010016003400d80a700a2029c224842b07ee003404f805307d6057417083c90111003e00d83c1014e003c08980a5018a0f2a003c02f07e6126c24c80010592001c224842b001601a4053805500a30294061805080ab123424d809f1122) (ReplayFast.packedGroup 3 0x1540068009002d002e436800b07da0fac0158007072200a40038391002a18a2005c00b07d200fc1f6800500b1001e00c802700260f7c1db8005005e0074058800701f5007600c8005007603ea00dc0b707f1006601383df077600bc1db8449006e001402880fb001e036a002c027005e1124025842b00320fe4058849309361234019800500b90066224842b030e120419d8169005e00b4025808d001e11f40be8001055a010c00d80f701ea003403783db003201a42e34019801a0064023805b00a5006e01884490856061c007804b011a009c02183df076e00040b482ad005e057c23e845102fa036c04e8063007a)) (q (ReplayFast.packedGroup 2 0x7a000c44900e210ac0004003818e0192000c061001a001c1c5838d005e1124000848d07f20fdc436806f072205a4094800f00ae0134162837b006900064368449001600bc003838d0092000c003838b005e11241c68077001600141fb886b001e0fe41c8801b05a6000406d80f301ea05a40088021093e) (ReplayFast.packedGroup 1 0x8a0014363807d0852000422484810006023c04284bf0916123403380948007112421480dd0326000c0ca400588c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17766 : (runProg 6 (evenMask 217) (s17766,get4 s17766 0) p17766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h94 h100 h103 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u53 := (R (R (R (R (R Z5704 u36 36) u63 63) u100 100) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s17766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6604,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1215 84),Z2619,(R (R Z5312 u63 63) u127 127)⟩,⟨(R u7 Z342 7),(R u62 Z1518 62),(R Z2930 u128 128),Z5534⟩,⟨Z606,(R Z1945 u46 46),Z3425,(R (R Z5872 u63 63) u127 127)⟩,⟨(R u84 Z1002 84),Z2252,Z3878,Z6248⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6708,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1274 121),(R u114 Z2693 114),(R (R Z5353 u36 36) u100 100)⟩,⟨(R u65 Z427 65),(R u28 Z1612 28),(R u62 (R u57 Z2966 57) 62),(R (R Z5616 u63 63) u127 127)⟩,⟨Z653,(R u7 Z1992 7),Z3548,Z5988⟩,⟨(R (R Z1072 u69 69) u117 117),Z2313,Z4836,(R Z6324 u80 80)⟩⟩,⟨⟨⟨Z141,Z7284,Z141,Z141⟩,Z1358,(R u62 (R u53 Z2780 53) 62),(R (R Z5416 u63 63) u127 127)⟩,⟨(R Z519 u3 3),(R u65 Z1698 65),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u7 Z722 7),(R (R Z2081 u100 100) u103 103),Z3713,Z6076⟩,⟨(R Z1128 u94 94),(R u126 Z2394 126),Z4971,Z6424⟩⟩,⟨⟨(R Z296 u69 69),(R u28 Z1410 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z5463 u63 63) u127 127)⟩,⟨Z555,(R (R (R Z1814 u67 67) u100 100) u103 103),Z3328,(R (R Z5788 u63 63) u127 127)⟩,⟨(R u65 Z845 65),(R Z2187 u122 122),Z3829,Z6168⟩,⟨(R u71 Z1167 71),(R (R Z2504 u80 80) u128 128),Z5222,Z6492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6632,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u84 Z1221 84),Z2626,Z5318⟩,⟨(R u71 Z363 71),Z1574,(R (R u57 Z2948 57) u61 61),(R (R Z5565 u63 63) u127 127)⟩,⟨(R Z620 u5 5),Z1957,Z3445,Z5906⟩,⟨(R u84 Z1012 84),Z2272,Z4786,Z6268⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6919,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1282,(R u114 Z2703 114),(R (R Z5361 u36 36) u100 100)⟩,⟨Z469,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R u57 Z3021 57),Z5630⟩,⟨Z683,(R u7 Z1997 7),Z3613,Z6012⟩,⟨Z1076,Z2342,(R (R Z4875 u63 63) u127 127),(R Z6348 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z7833,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,(R Z1389 u92 92),(R u126 (R u114 Z2809 114) 126),Z5423⟩,⟨(R (R Z541 u67 67) u79 79),(R u114 Z1744 114),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127)⟩,⟨Z777,(R u57 Z2095 57),Z3738,Z6100⟩,⟨(R u7 Z1137 7),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z4990 u63 63) u127 127),Z6440⟩⟩,⟨⟨(R u7 Z315 7),Z1455,Z2885,Z5486⟩,⟨Z564,(R u53 Z1885 53),Z3353,(R (R Z5815 u63 63) u127 127)⟩,⟨(R u114 (R u84 Z903 84) 114),Z2207,Z3839,Z6184⟩,⟨(R u71 Z1174 71),(R u121 (R u114 Z2535 114) 121),Z5245,Z6516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6656,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1226 84),Z2645,(R (R Z5328 u36 36) u100 100)⟩,⟨(R u71 Z370 71),Z1581,(R u121 Z2957 121),(R (R Z5585 u63 63) u127 127)⟩,⟨Z631,Z1974,Z3498,Z5956⟩,⟨(R (R u84 Z1020 84) u92 92),Z2287,Z4797,Z6284⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6937 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u53 Z2729 53),(R (R Z5372 u63 63) u127 127)⟩,⟨Z484,(R u1 Z1663 1),(R u121 Z3047 121),(R (R Z5652 u63 63) u127 127)⟩,⟨(R (R Z704 u80 80) u94 94),(R Z2053 u36 36),Z3645,Z6036⟩,⟨Z1088,(R u126 Z2380 126),(R (R Z4903 u63 63) u127 127),Z6376⟩⟩,⟨⟨Z267,(R u28 Z1395 28),Z2825,Z5434⟩,⟨Z546,(R u114 Z1758 114),Z3318,(R (R Z5737 u63 63) u127 127)⟩,⟨Z783,(R u121 Z2119 121),Z3762,Z6116⟩,⟨(R u7 Z1145 7),Z2463,Z5048,Z6460⟩⟩,⟨⟨Z334,(R Z1495 u94 94),(R Z2904 u64 64),(R (R Z5507 u63 63) u127 127)⟩,⟨Z581,(R (R Z1918 u103 103) u117 117),Z3375,(R (R Z5831 u63 63) u127 127)⟩,⟨(R (R Z940 u3 3) u20 20),Z2222,Z3861,Z6208⟩,⟨Z1197,(R u114 Z2592 114),Z5266,Z6532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6672,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1265 121),Z2663,Z5343⟩,⟨(R u65 Z415 65),(R (R Z1605 u79 79) u127 127),(R u121 Z2961 121),(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R (R Z649 u69 69) u79 79),(R u7 Z1984 7),Z3519,(R Z5972 u80 80)⟩,⟨(R u53 Z1032 53),(R Z2294 u100 100),Z4811,(R Z6300 u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7071 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1346 28),(R u53 Z2738 53),Z5395⟩,⟨(R Z514 u3 3),(R u65 Z1689 65),(R u121 Z3060 121),(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u7 Z714 7),Z2072,Z3675,Z6052⟩,⟨Z1108,(R u126 Z2388 126),Z4964,Z6404⟩⟩,⟨⟨(R Z271 u5 5),(R u28 Z1401 28),(R Z2850 u63 63),(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127)⟩,⟨Z551,(R (R Z1788 u3 3) u36 36),Z3322,Z5766⟩,⟨(R u1 Z825 1),Z2164,Z3806,Z6136⟩,⟨(R u71 Z1158 71),Z2482,Z5200,Z6476⟩⟩,⟨⟨(R u7 Z338 7),(R u62 Z1504 62),Z2916,(R (R Z5520 u63 63) u127 127)⟩,⟨(R (R Z597 u80 80) u92 92),(R (R Z1922 u69 69) u117 117),Z3386,(R (R Z5851 u63 63) u127 127)⟩,⟨(R Z969 u67 67),Z2241,Z3874,Z6232⟩,⟨(R Z1207 u20 20),(R (R u114 Z2608 114) u122 122),(R (R Z5291 u63 63) u127 127),Z6588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6608,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1217,Z2620,Z5314⟩,⟨(R u7 Z343 7),(R u62 Z1520 62),(R u57 Z2935 57),(R (R Z5541 u63 63) u127 127)⟩,⟨Z609,(R Z1948 u46 46),Z3427,Z5878⟩,⟨(R u84 Z1003 84),Z2254,Z3881,Z6252⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6712,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1277 121),(R u114 (R u84 Z2696 84) 114),(R (R Z5354 u36 36) u100 100)⟩,⟨(R u65 Z430 65),Z1614,(R u62 (R u57 Z2971 57) 62),Z5623⟩,⟨Z654,(R u7 Z1993 7),Z3551,Z5996⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z4837 u63 63) u127 127),(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z7294 u80 80),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1359,(R u62 (R u53 Z2781 53) 62),(R (R Z5417 u63 63) u127 127)⟩,⟨Z522,(R u65 Z1704 65),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5699 u36 36) u100 100)⟩,⟨(R u7 Z723 7),Z2083,Z3719,Z6080⟩,⟨Z1129,Z2401,(R (R Z4978 u63 63) u127 127),Z6428⟩⟩,⟨⟨(R Z297 u69 69),(R u28 Z1413 28),Z2878,(R (R Z5472 u63 63) u127 127)⟩,⟨Z557,Z1871,Z3335,Z5794⟩,⟨(R u65 Z849 65),(R Z2188 u122 122),Z3830,Z6172⟩,⟨(R u71 Z1169 71),(R (R Z2506 u80 80) u128 128),(R (R Z5223 u36 36) u100 100),Z6500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6636,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1222,Z2630,Z5319⟩,⟨(R u71 Z364 71),(R Z1577 u63 63),(R u121 Z2954 121),(R (R Z5571 u63 63) u127 127)⟩,⟨(R Z621 u5 5),Z1961,Z3469,Z5918⟩,⟨(R u84 Z1015 84),Z2275,(R (R Z4787 u36 36) u100 100),Z6272⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6923,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1288,(R u114 (R u84 Z2705 84) 114),(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127)⟩,⟨Z473,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u57 Z3033 57),(R (R Z5631 u63 63) u127 127)⟩,⟨(R (R Z701 u80 80) u94 94),Z2030,Z3632,Z6020⟩,⟨Z1077,Z2344,(R (R Z4882 u63 63) u127 127),Z6356⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z7843,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R Z1390 u92 92),(R u126 Z2812 126),(R (R Z5430 u63 63) u127 127)⟩,⟨(R Z543 u67 67),(R u114 Z1746 114),(R u126 Z3197 126),(R (R Z5716 u63 63) u127 127)⟩,⟨Z779,(R u121 Z2112 121),Z3739,Z6104⟩,⟨(R u7 Z1139 7),(R (R (R Z2452 u79 79) u103 103) u127 127),Z5010,Z6444⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1459,Z2888,(R (R Z5487 u63 63) u127 127)⟩,⟨(R u28 Z565 28),(R u53 Z1888 53),Z3357,(R (R Z5816 u63 63) u127 127)⟩,⟨(R u114 (R u84 Z905 84) 114),Z2212,Z3854,Z6188⟩,⟨(R u71 Z1175 71),(R u121 (R u114 Z2541 114) 121),(R (R Z5246 u63 63) u127 127),Z6520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6660,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1227 84),Z2646,Z5338⟩,⟨Z387,(R (R Z1602 u79 79) u127 127),(R u121 Z2958 121),(R (R Z5588 u36 36) u100 100)⟩,⟨Z632,Z1975,Z3501,Z5960⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2289 u100 100),(R (R Z4798 u63 63) u127 127),Z6288⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7055,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u53 Z2731 53),Z5383⟩,⟨Z485,(R u1 Z1672 1),(R u121 Z3048 121),(R (R Z5661 u36 36) u100 100)⟩,⟨(R u7 Z707 7),Z2054,Z3649,Z6040⟩,⟨Z1089,(R u126 Z2382 126),(R (R Z4925 u36 36) u100 100),Z6380⟩⟩,⟨⟨(R Z268 u5 5),(R u28 Z1397 28),(R u53 Z2826 53),Z5435⟩,⟨Z547,(R Z1760 u100 100),Z3319,(R (R Z5746 u63 63) u127 127)⟩,⟨Z811,(R u121 Z2125 121),Z3763,Z6120⟩,⟨(R u7 Z1146 7),(R (R Z2475 u46 46) u64 64),(R (R Z5050 u63 63) u127 127),Z6464⟩⟩,⟨⟨(R u7 Z335 7),(R Z1496 u94 94),Z2910,(R (R Z5508 u63 63) u127 127)⟩,⟨(R (R Z593 u80 80) u92 92),(R (R Z1919 u69 69) u103 103),Z3382,(R (R Z5836 u63 63) u127 127)⟩,⟨(R (R Z942 u3 3) u20 20),Z2233,Z3866,Z6212⟩,⟨Z1198,(R u114 Z2596 114),(R (R Z5267 u63 63) u127 127),Z6576⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6680,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u121 Z1268 121),Z2665,Z5344⟩,⟨(R u65 Z418 65),Z1606,(R u121 Z2962 121),Z5601⟩,⟨(R Z650 u69 69),(R u7 Z1986 7),Z3522,Z5976⟩,⟨Z1034,Z2306,(R (R Z4812 u63 63) u127 127),(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7073 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1347 28),(R (R u53 Z2740 53) u61 61),(R (R Z5396 u63 63) u127 127)⟩,⟨(R Z515 u3 3),(R u65 Z1692 65),Z3071,(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u7 Z716 7),Z2076,Z3677,Z6056⟩,⟨Z1114,(R u126 Z2390 126),(R (R Z4965 u63 63) u127 127),Z6408⟩⟩,⟨⟨Z291,(R u28 Z1404 28),(R (R (R Z2872 u103 103) u117 117) u127 127),Z5456⟩,⟨(R u28 Z552 28),(R (R Z1789 u3 3) u36 36),Z3323,(R (R Z5767 u63 63) u127 127)⟩,⟨(R u1 Z827 1),Z2177,Z3823,Z6144⟩,⟨(R u71 Z1161 71),Z2485,Z5206,Z6480⟩⟩,⟨⟨(R u7 Z339 7),(R u62 Z1507 62),(R Z2925 u128 128),(R (R Z5527 u36 36) u100 100)⟩,⟨(R (R Z598 u80 80) u92 92),(R (R (R Z1923 u69 69) u103 103) u117 117),Z3388,(R (R Z5852 u63 63) u127 127)⟩,⟨(R u84 Z997 84),Z2242,Z3875,(R Z6236 u80 80)⟩,⟨(R u84 Z1209 84),(R (R u114 Z2610 114) u122 122),(R (R Z5297 u63 63) u127 127),Z6592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6612,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z1219 84),Z2623,(R (R Z5315 u36 36) u100 100)⟩,⟨(R u7 Z344 7),Z1553,(R u57 Z2936 57),(R (R Z5558 u63 63) u127 127)⟩,⟨Z615,Z1951,Z3428,Z5886⟩,⟨(R u84 Z1006 84),Z2261,(R (R Z4783 u63 63) u127 127),Z6260⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6888,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1279 121),(R u84 Z2699 84),(R (R Z5355 u36 36) u100 100)⟩,⟨Z436,(R u28 Z1623 28),(R u62 (R u57 Z2972 57) 62),(R (R Z5624 u63 63) u127 127)⟩,⟨Z657,(R u7 Z1995 7),Z3581,Z6004⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z2318 u46 46) u61 61),(R (R (R (R Z4848 u36 36) u63 63) u100 100) u127 127),(R Z6332 u80 80)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z7296 u80 80),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z1379,(R u62 Z2786 62),Z5418⟩,⟨Z523,Z1712,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u7 Z725 7),(R u57 Z2086 57),Z3733,Z6084⟩,⟨(R u7 Z1132 7),Z2402,Z4983,Z6432⟩⟩,⟨⟨(R u7 Z304 7),(R u28 (R Z1415 u20 20) 28),Z2882,Z5479⟩,⟨(R u28 Z558 28),Z1876,Z3351,(R (R Z5795 u63 63) u127 127)⟩,⟨(R u84 Z891 84),Z2189,Z3833,(R Z6176 u80 80)⟩,⟨(R u71 Z1171 71),Z2507,Z5227,Z6508⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6644,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1224,Z2631,Z5325⟩,⟨(R u71 Z366 71),(R Z1579 u63 63),(R u121 Z2955 121),Z5578⟩,⟨(R Z623 u5 5),Z1963,Z3471,Z5930⟩,⟨(R (R u84 Z1017 84) u92 92),Z2281,Z4790,Z6276⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6933 u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z1300 28),(R u114 (R u84 Z2707 84) 114),Z5364⟩,⟨Z478,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u57 Z3034 57),(R (R Z5637 u63 63) u127 127)⟩,⟨(R (R Z702 u80 80) u94 94),Z2044,Z3633,Z6028⟩,⟨Z1078,Z2346,(R (R Z4888 u63 63) u127 127),Z6360⟩⟩,⟨⟨Z247,(R Z1391 u92 92),(R u126 (R u114 Z2815 114) 126),(R (R Z5431 u36 36) u100 100)⟩,⟨(R (R Z544 u67 67) u79 79),(R u114 Z1755 114),(R u126 Z3198 126),(R (R Z5724 u63 63) u127 127)⟩,⟨Z780,(R u121 Z2115 121),Z3756,Z6108⟩,⟨(R u7 Z1141 7),(R (R (R Z2453 u79 79) u103 103) u127 127),Z5027,Z6448⟩⟩,⟨⟨(R u71 Z321 71),Z1461,Z2897,(R (R Z5493 u63 63) u127 127)⟩,⟨Z574,(R Z1893 u5 5),Z3372,(R (R Z5822 u63 63) u127 127)⟩,⟨(R u114 (R u84 Z906 84) 114),Z2220,Z3859,Z6192⟩,⟨Z1177,(R u121 (R u114 Z2542 114) 121),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127),Z6524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6664,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1228,Z2658,(R (R Z5340 u36 36) u100 100)⟩,⟨(R u1 Z389 1),(R (R Z1603 u79 79) u127 127),(R u121 Z2959 121),(R (R Z5591 u36 36) u100 100)⟩,⟨Z635,Z1976,Z3503,Z5964⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2290 u100 100),Z4800,Z6292⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7059,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1339 u94 94) u122 122),(R u53 Z2732 53),Z5388⟩,⟨Z491,(R u1 Z1674 1),(R u121 Z3058 121),(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u7 Z710 7),(R Z2055 u36 36),Z3651,(R Z6044 u80 80)⟩,⟨Z1103,(R u126 Z2384 126),Z4950,Z6392⟩⟩,⟨⟨(R Z269 u5 5),(R u28 Z1398 28),(R u53 Z2828 53),Z5441⟩,⟨Z548,Z1765,Z3320,(R (R Z5752 u63 63) u127 127)⟩,⟨(R u1 Z814 1),(R u121 Z2128 121),Z3801,Z6124⟩,⟨(R u7 Z1148 7),(R (R Z2477 u46 46) u64 64),(R (R Z5055 u63 63) u127 127),Z6468⟩⟩,⟨⟨(R u7 Z336 7),(R Z1497 u94 94),Z2911,(R (R Z5509 u36 36) u100 100)⟩,⟨(R Z594 u80 80),(R (R (R Z1920 u69 69) u103 103) u117 117),Z3384,(R (R Z5837 u63 63) u127 127)⟩,⟨(R Z943 u3 3),Z2236,Z3868,Z6216⟩,⟨(R Z1203 u20 20),(R u114 Z2599 114),(R (R Z5284 u63 63) u127 127),Z6580⟩⟩⟩,⟨⟨⟨⟨Z35,Z6688,Z35,Z35⟩,(R u121 Z1270 121),Z2666,Z5350⟩,⟨(R u65 Z421 65),Z1608,(R u121 Z2963 121),Z5606⟩,⟨(R (R Z651 u69 69) u79 79),(R u7 Z1987 7),Z3545,Z5980⟩,⟨(R u53 Z1038 53),Z2308,(R (R Z4826 u36 36) u100 100),(R Z6308 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7158,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1349 28),(R (R u53 Z2744 53) u61 61),(R (R Z5402 u63 63) u127 127)⟩,⟨(R Z517 u3 3),(R u65 Z1694 65),(R Z3092 u64 64),(R (R Z5685 u36 36) u100 100)⟩,⟨(R u7 Z719 7),(R (R Z2077 u100 100) u103 103),Z3689,Z6060⟩,⟨(R Z1124 u94 94),(R u126 Z2391 126),(R (R Z4967 u36 36) u100 100),Z6416⟩⟩,⟨⟨Z293,(R u28 Z1406 28),(R (R Z2873 u117 117) u127 127),Z5459⟩,⟨Z553,(R (R Z1790 u3 3) u36 36),Z3325,(R (R Z5782 u63 63) u127 127)⟩,⟨(R u65 Z840 65),(R Z2183 u122 122),Z3824,Z6148⟩,⟨(R u71 Z1163 71),Z2491,Z5209,Z6484⟩⟩,⟨⟨(R u7 Z340 7),(R u62 Z1513 62),(R Z2926 u128 128),(R (R Z5529 u36 36) u100 100)⟩,⟨Z599,Z1924,Z3390,(R (R Z5867 u63 63) u127 127)⟩,⟨(R u84 Z999 84),Z2248,Z3876,Z6240⟩,⟨Z1212,(R (R u114 Z2612 114) u122 122),(R (R Z5306 u63 63) u127 127),Z6596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6628,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1220 84),Z2625,Z5316⟩,⟨(R u71 Z361 71),Z1554,(R u57 Z2945 57),Z5559⟩,⟨Z618,Z1954,Z3443,Z5890⟩,⟨(R u84 Z1008 84),Z2271,Z4784,Z6264⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6892,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1280 121),(R u84 Z2701 84),(R (R Z5356 u36 36) u100 100)⟩,⟨Z467,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z3020 57),Z5625⟩,⟨Z663,(R u7 Z1996 7),Z3610,Z6008⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z4858 u63 63) u127 127),(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z7298 u80 80),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,Z1384,(R u62 Z2787 62),Z5420⟩,⟨(R (R Z540 u67 67) u79 79),(R (R Z1735 u36 36) u50 50),(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127)⟩,⟨Z774,(R u57 Z2089 57),Z3735,Z6092⟩,⟨(R u7 Z1135 7),(R (R Z2450 u79 79) u127 127),Z4989,Z6436⟩⟩,⟨⟨(R u7 Z314 7),Z1450,Z2884,Z5483⟩,⟨(R u28 Z563 28),(R u53 Z1879 53),Z3352,(R (R Z5810 u63 63) u127 127)⟩,⟨(R u114 (R u84 Z894 84) 114),Z2206,Z3837,Z6180⟩,⟨(R u71 Z1172 71),(R u57 (R u53 Z2518 53) 57),(R (R Z5234 u63 63) u127 127),Z6512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6652,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1225 84),Z2632,(R (R Z5326 u63 63) u127 127)⟩,⟨(R u71 Z367 71),Z1580,(R u121 Z2956 121),(R (R Z5580 u63 63) u127 127)⟩,⟨(R Z625 u5 5),Z1971,Z3472,Z5942⟩,⟨(R (R u84 Z1018 84) u92 92),Z2284,Z4792,Z6280⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6935 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1302 28),(R u53 Z2723 53),Z5371⟩,⟨Z479,Z1659,(R u121 Z3046 121),(R (R Z5646 u63 63) u127 127)⟩,⟨(R Z703 u94 94),(R Z2052 u36 36),Z3642,Z6032⟩,⟨Z1079,(R u126 Z2377 126),(R (R Z4902 u63 63) u127 127),Z6368⟩⟩,⟨⟨Z259,Z1393,(R u126 (R u114 Z2816 114) 126),Z5432⟩,⟨(R (R Z545 u67 67) u79 79),(R u114 Z1757 114),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z5731 u63 63) u127 127)⟩,⟨Z782,(R u121 Z2117 121),Z3759,(R Z6112 u80 80)⟩,⟨(R u7 Z1143 7),Z2454,Z5034,Z6452⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z1464,(R Z2902 u64 64),(R (R Z5502 u63 63) u127 127)⟩,⟨Z576,Z1902,Z3373,Z5829⟩,⟨(R (R Z938 u3 3) u20 20),Z2221,Z3860,Z6200⟩,⟨Z1182,(R u121 Z2548 121),Z5265,Z6528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6668,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1239 57),Z2661,Z5341⟩,⟨(R u1 Z398 1),(R (R Z1604 u79 79) u127 127),(R u121 Z2960 121),(R (R Z5596 u36 36) u100 100)⟩,⟨(R (R Z647 u69 69) u79 79),(R u7 Z1981 7),Z3505,Z5968⟩,⟨Z1023,(R Z2293 u100 100),(R (R Z4801 u36 36) u100 100),(R Z6296 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7069 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1341,(R u53 Z2735 53),(R (R Z5389 u63 63) u127 127)⟩,⟨Z503,(R u1 Z1675 1),(R u121 Z3059 121),(R (R Z5670 u36 36) u100 100)⟩,⟨(R u7 Z713 7),Z2070,Z3663,Z6048⟩,⟨Z1105,(R u126 Z2386 126),Z4955,Z6400⟩⟩,⟨⟨(R Z270 u5 5),(R u28 Z1400 28),(R u53 Z2837 53),(R (R Z5442 u63 63) u127 127)⟩,⟨(R u28 Z549 28),(R (R Z1787 u3 3) u36 36),Z3321,Z5759⟩,⟨(R u1 Z823 1),(R Z2157 u46 46),Z3805,Z6128⟩,⟨(R u7 Z1149 7),(R (R Z2480 u46 46) u64 64),Z5197,Z6472⟩⟩,⟨⟨(R u7 Z337 7),(R Z1498 u94 94),Z2914,Z5513⟩,⟨(R (R Z595 u80 80) u92 92),(R (R (R Z1921 u69 69) u103 103) u117 117),Z3385,(R (R Z5846 u63 63) u127 127)⟩,⟨(R u84 Z952 84),Z2239,Z3873,Z6224⟩,⟨(R Z1205 u20 20),(R (R u114 Z2607 114) u122 122),Z5287,Z6584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6700,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1271 121),Z2671,(R (R Z5352 u36 36) u100 100)⟩,⟨(R u65 Z424 65),(R u28 Z1611 28),(R (R u121 Z2964 121) u122 122),(R (R Z5607 u63 63) u127 127)⟩,⟨Z652,(R u7 Z1990 7),Z3546,Z5984⟩,⟨(R Z1044 u5 5),Z2310,Z4830,(R Z6316 u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7164,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1352,(R u62 (R u53 Z2774 53) 62),(R (R Z5411 u63 63) u127 127)⟩,⟨(R Z518 u3 3),(R u65 Z1695 65),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u7 Z720 7),(R (R Z2078 u100 100) u103 103),Z3696,Z6068⟩,⟨(R Z1126 u94 94),(R u126 Z2393 126),Z4968,Z6420⟩⟩,⟨⟨(R Z294 u69 69),(R u28 Z1407 28),(R (R (R Z2875 u103 103) u117 117) u127 127),Z5462⟩,⟨(R u28 Z554 28),(R Z1791 u3 3),Z3326,(R (R Z5787 u63 63) u127 127)⟩,⟨(R u65 Z843 65),(R Z2185 u122 122),Z3827,Z6160⟩,⟨(R u71 Z1165 71),(R (R Z2503 u80 80) u128 128),(R (R Z5221 u63 63) u127 127),Z6488⟩⟩,⟨⟨(R u7 Z341 7),(R u62 Z1515 62),(R Z2928 u128 128),(R (R (R (R Z5531 u36 36) u63 63) u100 100) u127 127)⟩,⟨Z602,Z1928,Z3422,(R (R Z5868 u63 63) u127 127)⟩,⟨(R u84 Z1000 84),Z2249,Z3877,Z6244⟩,⟨(R u84 Z1213 84),Z2613,(R (R Z5311 u63 63) u127 127),Z6600⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17766 ok17766)
