import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s18601 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130525565817438282) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 936859778536783942) (lf 16040468655) (lf 16040468655)) (lf 122610177917086) (lf 3383707)) (node (node (lf 11879456909) (lf 972878683709308936) (lf 11879456909) (lf 11879456909)) (lf 13624713411) (lf 136904835915977) (lf 123158724870216)) (node (node (lf 981886983818403986) (lf 1044936278552674324) (lf 981886983818403986) (lf 981886983818403986)) (lf 6107521091) (lf 2105533) (lf 1103478675661520916)) (node (node (lf 843815) (lf 999900284157935664) (lf 843815) (lf 843815)) (lf 9002984002601856041108) (lf 3506497) (lf 1130514568285077542))) (node (node (node (lf 4630585349) (lf 6272523563778688778248) (lf 4630585349) (lf 4630585349)) (lf 12550824083) (lf 843875) (lf 8412724189696705167388)) (node (node (lf 14161191059) (lf 936823494653034504) (lf 14161191059) (lf 14161191059)) (lf 954873085387358340) (lf 16040706222) (lf 125359358771296)) (node (node (lf 4228112407) (lf 6494001601647080685604) (lf 4228112407) (lf 4228112407)) (lf 5436465227) (lf 3293443) (lf 1130500273559961622)) (node (node (lf 7046832137) (lf 882809992917844030) (lf 7046832137) (lf 7046832137)) (lf 14564368585) (lf 3490133) (lf 134702523875376))) (node (node (node (lf 1188989885118226436) (lf 6051225685288554807304) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12953559227) (lf 130307497435301) (lf 8412724198492798189612)) (node (node (lf 1237141) (lf 828743704692031500) (lf 1237141) (lf 1237141)) (lf 57729796874311) (lf 1859795) (lf 136354877866086)) (node (node (lf 1581213) (lf 1044936279626416164) (lf 1581213) (lf 1581213)) (lf 1071978771065200842) (lf 3326223) (lf 137999044624410)) (node (node (lf 26941055082509) (lf 936859785516154954) (lf 26941055082509) (lf 26941055082509)) (lf 122610245066907) (lf 3490145) (lf 134703329247300))) (node (node (node (lf 1302673) (lf 7969741112153366380552) (lf 1302673) (lf 1302673)) (lf 105015844126878) (lf 1071984270166999206) (lf 8486484160886587736122)) (node (node (lf 972878684649324680) (lf 7969759128750899150860) (lf 972878684649324680) (lf 972878684649324680)) (lf 128107132035269) (lf 136904835801273) (lf 1103512759717183496)) (node (node (lf 1351717) (lf 972878685722574886) (lf 1351717) (lf 1351717)) (lf 14295916739) (lf 3309867) (lf 1130517866685792292)) (node (node (lf 8707709974640019669132) (lf 1071961172301365310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 761885) (lf 3375481) (lf 1130531062570352702)))) (node (node (node (node (lf 548899) (lf 1130531063778312272) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 1044949469739221062) (lf 12819226791) (lf 12819226791)) (lf 1585320401457348688) (lf 3506559)) (node (node (lf 14026940553) (lf 7231979435594699227144) (lf 14026940553) (lf 14026940553)) (lf 1613893) (lf 1117020816129425608) (lf 9150611991234194735176)) (node (node (lf 51129237069837) (lf 828753600967917590) (lf 51129237069837) (lf 51129237069837)) (lf 13826089154) (lf 1941725) (lf 1130507970007253012)) (node (node (lf 15436406946) (lf 7969849220534656024624) (lf 15436406946) (lf 15436406946)) (lf 53332287332425) (lf 3162439) (lf 1103509463195516966))) (node (node (node (lf 4630814725) (lf 6051198663690790535176) (lf 4630814725) (lf 4630814725)) (lf 4228177943) (lf 15504007363) (lf 136349911810076)) (node (node (lf 14161240211) (lf 8560199052099731406856) (lf 14161240211) (lf 14161240211)) (lf 1026937276696404100) (lf 24831082578) (lf 1867876)) (node (node (lf 1302679) (lf 7674611236765148987428) (lf 1302679) (lf 1302679)) (lf 5302214727) (lf 3178761) (lf 137998776188950)) (node (node (lf 10994520702001000833058) (lf 972881985465417790) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 16711950553) (lf 3342681) (lf 138000521019440))) (node (node (node (lf 1155085) (lf 7674539163777948139528) (lf 1155085) (lf 1155085)) (lf 12953559197) (lf 9003074083391570215076) (lf 126455380754476)) (node (node (lf 1515671) (lf 7453151215494289850380) (lf 1515671) (lf 1515671)) (lf 57729259986953) (lf 2040053) (lf 1103472077786349576)) (node (node (lf 1008911880251736208) (lf 8191327236412815376420) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 123709085573321) (lf 3277077) (lf 1130534358689366042)) (node (node (lf 130303739125925) (lf 1071971072872398928) (lf 130303739125925) (lf 130303739125925)) (lf 9224371956933029609626) (lf 3424613) (lf 134704134553680))) (node (node (node (lf 1695903) (lf 7010555456314998652936) (lf 1695903) (lf 1695903)) (lf 106115691389105) (lf 1908841) (lf 109964048269376)) (node (node (lf 50031738740763) (lf 882806691430170636) (lf 50031738740763) (lf 50031738740763)) (lf 128106595131529) (lf 9187586568371679461560) (lf 1130496974353940492)) (node (node (lf 6778363941) (lf 855775193363628070) (lf 6778363941) (lf 6778363941)) (lf 51132995625029) (lf 3424565) (lf 1103509463061299236)) (node (node (lf 3288719399) (lf 8191327250706466537534) (lf 3288719399) (lf 3288719399)) (lf 15101305045) (lf 3506553) (lf 1103496271069052996)))) (node (node (node (node (lf 1597573) (lf 1103509466550960216) (lf 1597573) (lf 1597573)) (node (lf 4362477613) (lf 8560262142076933308496) (lf 4362477613) (lf 4362477613)) (lf 15101321425) (lf 8265006121918684200988)) (node (node (lf 1204243) (lf 8191210127429340741640) (lf 1204243) (lf 1204243)) (lf 117111478853827) (lf 199018987405386) (lf 1736788)) (node (node (lf 10537312397) (lf 7969876227838769135638) (lf 10537312397) (lf 10537312397)) (lf 5436432453) (lf 7449862207) (lf 1103503964429336596)) (node (node (lf 2617548809) (lf 7969876242132420296752) (lf 2617548809) (lf 2617548809)) (lf 1549304248956297300) (lf 3342663) (lf 138001058709546))) (node (node (node (lf 13221568645) (lf 7010429355525432049672) (lf 13221568645) (lf 13221568645)) (lf 1531963) (lf 57731139018789) (lf 105564659515436)) (node (node (lf 10182981046450943836164) (lf 8560262102494514708488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1468229558850879559) (lf 2007219) (lf 8412724223781565628506)) (node (node (lf 12819095707) (lf 7969786163542802956324) (lf 12819095707) (lf 12819095707)) (lf 7449731143) (lf 3326217) (lf 1130534358420930582)) (node (node (lf 95669055742114) (lf 909834889216999492) (lf 95669055742114) (lf 95669055742114)) (lf 51133398278219) (lf 3473755) (lf 1103500667773452336))) (node (node (node (lf 774704907479523460) (lf 6493992579054663139336) (lf 774704907479523460) (lf 774704907479523460)) (lf 4362592315) (lf 61029942616103) (lf 8486367067296275890234)) (node (node (lf 1515669) (lf 8559955859918876213260) (lf 1515669) (lf 1515669)) (lf 57730333745221) (lf 2039929) (lf 138001058430984)) (node (node (lf 11208532131) (lf 7010555472807673069606) (lf 11208532131) (lf 11208532131)) (lf 114912791167120) (lf 3227927) (lf 1103478676735262756)) (node (node (lf 130304007577765) (lf 1044957171689521246) (lf 130304007577765) (lf 130304007577765)) (lf 6241869909) (lf 3391851) (lf 134705745166440))) (node (node (node (lf 1140957193) (lf 7969786148149640167432) (lf 1140957193) (lf 1140957193)) (lf 12953526449) (lf 66527500755017) (lf 125357211287616)) (node (node (lf 10404369013426501156891) (lf 1071957875780075532) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 128107668906121) (lf 3113052) (lf 1130507969470382092)) (node (node (lf 125905692565637) (lf 8560262118987189125158) (lf 125905692565637) (lf 125905692565637)) (lf 12544200349672429617172) (lf 3359031) (lf 1103478676869480486)) (node (node (lf 4228243499) (lf 972885277557702724) (lf 4228243499) (lf 4228243499)) (lf 6510338139) (lf 3375485) (lf 138002265882694)))) (node (node (node (node (lf 106663500726404) (lf 1103512766159634536) (lf 106663500726404) (lf 106663500726404)) (lf 97318457409680) (lf 17248821457) (lf 125354795368476)) (node (node (lf 1812127763) (lf 7674728314962298044424) (lf 1812127763) (lf 1812127763)) (lf 117111478853765) (lf 1957999) (lf 136353669906516)) (node (node (lf 1302559) (lf 828753601236353050) (lf 1302559) (lf 1302559)) (lf 5436383245) (lf 17249018049) (lf 1130488178931875862)) (node (node (lf 7046750217) (lf 8191291214212866113584) (lf 7046750217) (lf 7046750217)) (lf 123709622493385) (lf 3244369) (lf 1130517867088445482))) (node (node (node (lf 11074183301) (lf 7010438362724686807048) (lf 11074183301) (lf 11074183301)) (lf 9224227824150620029098) (lf 1603338648727093284) (lf 123156845821996)) (node (node (lf 14295408773) (lf 6051198665889813790732) (lf 14295408773) (lf 14295408773)) (lf 48933166964805) (lf 2023603) (lf 125359358771296)) (node (node (lf 1302685) (lf 101166076182564) (lf 1302685) (lf 1302685)) (lf 16040730831) (lf 3162383) (lf 1130500273828397082)) (node (node (lf 1417261) (lf 114361557975110) (lf 1417261) (lf 1417261)) (lf 12765570287955625000986) (lf 3277151) (lf 1130531061630828592))) (node (node (node (lf 253969) (lf 8560027915313891016712) (lf 253969) (lf 253969)) (lf 105565935583406) (lf 13208364209916567371814) (lf 123157785346106)) (node (node (lf 1515657) (lf 7674584201973245181964) (lf 1515657) (lf 1515657)) (lf 48933703852041) (lf 206716307046488) (lf 1103496267042521096)) (node (node (lf 11476983971) (lf 882806693175001126) (lf 11476983971) (lf 11476983971)) (lf 1728595) (lf 3195163) (lf 134701180829732)) (node (node (lf 6936768500368374268044) (lf 936853181466984510) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 794717) (lf 3482023) (lf 138001460543550))) (node (node (node (lf 5435957257) (lf 855785093397463048) (lf 5435957257) (lf 5435957257)) (lf 4765294659) (lf 7047258185) (lf 125357211287616)) (node (node (lf 120409073885339) (lf 6494001592850987663380) (lf 120409073885339) (lf 120409073885339)) (lf 1044953874296242312) (lf 2056381) (lf 1130525561656688652)) (node (node (lf 125355399856260) (lf 882806693846089776) (lf 125355399856260) (lf 125355399856260)) (lf 119311307415701) (lf 3350935) (lf 1130507971215212582)) (node (node (lf 7449600047) (lf 8191291225207982391364) (lf 7449600047) (lf 7449600047)) (lf 1008928926708908190) (lf 3473789) (lf 134705744511046))))) (node (node (node (node (node (lf 548869) (lf 1130534361910591562) (lf 548869) (lf 548869)) (node (lf 11745452199) (lf 999910174259494982) (lf 11745452199) (lf 11745452199)) (lf 1843297) (lf 3408255)) (node (node (lf 14026940557) (lf 999900281473581064) (lf 14026940557) (lf 14026940557)) (lf 14161584323) (lf 136904835899593) (lf 1638472)) (node (node (lf 981886983952621714) (lf 855765297758978068) (lf 981886983952621714) (lf 981886983952621714)) (lf 745547) (lf 2007277) (lf 1130500273425743892)) (node (node (lf 127005338427555) (lf 1044936280431722544) (lf 127005338427555) (lf 127005338427555)) (lf 9003002017000365523092) (lf 3522881) (lf 1103496269055787046))) (node (node (node (lf 1409392645) (lf 6493884492663606050824) (lf 1409392645) (lf 1409392645)) (lf 2523172) (lf 15504023779) (lf 123155772080156)) (node (node (lf 10403111059) (lf 972852292208869384) (lf 10403111059) (lf 10403111059)) (lf 1026930679425286276) (lf 131407076245678) (lf 126458870415456)) (node (node (lf 6375596055) (lf 828753601907441700) (lf 6375596055) (lf 6375596055)) (lf 5436465223) (lf 3350935) (lf 138001058545686)) (node (node (lf 1333122667527847972) (lf 104465953243198) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 16711885013) (lf 3178841) (lf 1130507971886301232))) (node (node (node (lf 13490004101) (lf 6125012661583527231496) (lf 13490004101) (lf 13490004101)) (lf 12685107373) (lf 9003074085041039229124) (lf 123156845821996)) (node (node (lf 12416376981) (lf 7010429357724455305228) (lf 12416376981) (lf 12416376981)) (lf 44535120453641) (lf 1859763) (lf 1103463281693196296)) (node (node (lf 1843357) (lf 1071957877390688292) (lf 1843357) (lf 1843357)) (lf 1712209) (lf 3178773) (lf 1130514567479771162)) (node (node (lf 1351104630041640972) (lf 972888582535184458) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 122610245001371) (lf 3514795) (lf 16443179078))) (node (node (node (lf 1433745) (lf 8560036922513145774088) (lf 1433745) (lf 1433745)) (lf 175926223028272) (lf 1108013067185963174) (lf 126456320278586)) (node (node (lf 1269787) (lf 7674638245168773726220) (lf 1269787) (lf 1269787)) (lf 114912455598217) (lf 9445854497302812360920) (lf 1103472078054785036)) (node (node (lf 303139) (lf 999900283486847014) (lf 303139) (lf 303139)) (lf 14295916691) (lf 3457325) (lf 1103500666968145956)) (node (node (lf 8707709976289488437388) (lf 7969903271426765963326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101305051) (lf 3408249) (lf 1130534361105285182)))) (node (node (node (node (lf 1161964990027153412) (lf 1103512764549021776) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040452263) (lf 1044953867785797702) (lf 16040452263) (lf 16040452263)) (lf 1585320401323098192) (lf 3539327)) (node (node (lf 1450129) (lf 855758700689211400) (lf 1450129) (lf 1450129)) (lf 5704851525) (lf 136355080077512) (lf 126457259802696)) (node (node (lf 10537361557) (lf 999900282413105174) (lf 10537361557) (lf 10537361557)) (lf 14631420107) (lf 1941693) (lf 137998641971220)) (node (node (lf 15436464295) (lf 8191210149419573297200) (lf 15436464295) (lf 15436464295)) (lf 66526963769429) (lf 3211591) (lf 1103512761730449446))) (node (node (node (lf 9463472261) (lf 6124985639985762959368) (lf 9463472261) (lf 9463472261)) (lf 20804255782) (lf 15504007331) (lf 7084387488397454164012)) (node (node (lf 7748434236364146507923) (lf 7969930263337716285448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1468216364308684866) (lf 2023669) (lf 136354743648356)) (node (node (lf 1564831) (lf 7969759141945038684196) (lf 1564831) (lf 1564831)) (lf 6375989323) (lf 3211529) (lf 1130514567211335702)) (node (node (lf 96218878664867) (lf 999903583229689918) (lf 96218878664867) (lf 96218878664867)) (lf 16711885001) (lf 3359067) (lf 1130514568956166192))) (node (node (node (lf 3020136461) (lf 8559982879317617229832) (lf 3020136461) (lf 3020136461)) (lf 12684992669) (lf 9003074085041038983332) (lf 136350985551916)) (node (node (lf 1777815) (lf 7674512144379207122956) (lf 1777815) (lf 1777815)) (lf 48933703852101) (lf 2007269) (lf 1103473177297993736)) (node (node (lf 1335331) (lf 8560262117887677497380) (lf 1335331) (lf 1335331)) (lf 123709085524113) (lf 3326229) (lf 1103473179177041956)) (node (node (lf 130303739125901) (lf 999917876880851032) (lf 130303739125901) (lf 130303739125901)) (lf 9224362949183415074970) (lf 3457381) (lf 138002669437008))) (node (node (node (lf 1695919) (lf 7231916385199915925512) (lf 1695919) (lf 1695919)) (lf 12953575609) (lf 66527500755045) (lf 116561118134336)) (node (node (lf 50031738707987) (lf 909828289194442764) (lf 50031738707987) (lf 50031738707987)) (lf 128107668971721) (lf 9445854496202495295672) (lf 1103478675124649996)) (node (node (lf 827429) (lf 7969849215037097885734) (lf 827429) (lf 827429)) (lf 48933972254741) (lf 3473717) (lf 1103512761596231716)) (node (node (lf 4228259887) (lf 8781623061066245931070) (lf 4228259887) (lf 4228259887)) (lf 15101304989) (lf 3539321) (lf 1130525565414785092)))) (node (node (node (node (lf 1335443) (lf 1103509466953613406) (lf 1335443) (lf 1335443)) (lf 106114751783085) (lf 15101305041) (lf 105563585773596)) (node (node (lf 1543675923) (lf 8560145008904202862600) (lf 1543675923) (lf 1543675923)) (lf 125907571876035) (lf 199018987405354) (lf 8265123246295321624660)) (node (node (lf 12684861581) (lf 6125057707475405668378) (lf 12684861581) (lf 12684861581)) (lf 5436432397) (lf 25636487230) (lf 1103509461987557396)) (node (node (lf 7046750245) (lf 972874282441424944) (lf 7046750245) (lf 7046750245)) (lf 1549304248486494280) (lf 3457357) (lf 1130507971483648042))) (node (node (node (lf 10000375941) (lf 666607516339306504) (lf 10000375941) (lf 10000375941)) (lf 34638576050203) (lf 1603338648727339076) (lf 109962706092076)) (node (node (lf 10537312403) (lf 8560289124092278980616) (lf 10537312403) (lf 10537312403)) (lf 1468229558850871362) (lf 2056439) (lf 123159932829786)) (node (node (lf 14966579355) (lf 8191147092427720228900) (lf 14966579355) (lf 14966579355)) (lf 7449862223) (lf 3178765) (lf 1130493676758532122)) (node (node (lf 102266259734699) (lf 936856486981271620) (lf 102266259734699) (lf 102266259734699)) (lf 51133398278171) (lf 3162463) (lf 1130522265537675312))) (node (node (node (lf 85771571798148) (lf 828752500516749320) (lf 85771571798148) (lf 85771571798148)) (lf 532543) (lf 57731273252903) (lf 9150449853951027707962)) (node (node (lf 1777813) (lf 8781316788803793485836) (lf 1777813) (lf 1777813)) (lf 48933166948361) (lf 206716307046488) (lf 1103486371437723656)) (node (node (lf 11476967587) (lf 7969786164642314584102) (lf 11476967587) (lf 11476967587)) (lf 123159329751184) (lf 3277079) (lf 1130500274499485732)) (node (node (lf 130304007577741) (lf 1071984267011932264) (lf 130304007577741) (lf 130304007577741)) (lf 761947) (lf 3441003) (lf 134706147819630))) (node (node (node (lf 3288473613) (lf 8191147077034557440008) (lf 3288473613) (lf 3288473613)) (lf 17248559281) (lf 8121032807) (lf 1572928)) (node (node (lf 10404369013426501148690) (lf 6125057704176870785044) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1044953874766045380) (lf 2105595) (lf 137998105100300)) (node (node (lf 94569074278532) (lf 7969786166841337839658) (lf 94569074278532) (lf 94569074278532)) (lf 119311307530437) (lf 3408183) (lf 1130500274633703462)) (node (node (lf 7449468971) (lf 999906875724578884) (lf 7449468971) (lf 7449468971)) (lf 6510338079) (lf 3391869) (lf 134704133701702)))) (node (node (node (node (lf 872488965) (lf 5460866824533992112136) (lf 872488965) (lf 872488965)) (lf 105564995960976) (lf 9445746397716005191888) (lf 1277980)) (node (node (lf 5570256915) (lf 7969876220142187741192) (lf 5570256915) (lf 5570256915)) (lf 125907571875973) (lf 909415) (lf 125358956118106)) (node (node (lf 2080595991) (lf 7010555466210603302938) (lf 2080595991) (lf 2080595991)) (lf 1495245659191197764) (lf 141303889002688) (lf 1130493676490096662)) (node (node (lf 3288637449) (lf 8560226095687728234544) (lf 3288637449) (lf 3288637449)) (lf 136904298930389) (lf 3342673) (lf 1130525563669954602))) (node (node (node (lf 13221666949) (lf 675614715594063880) (lf 13221666949) (lf 13221666949)) (lf 9224227824150620029082) (lf 128108474425541) (lf 125355869110316)) (node (node (lf 954848892909928580) (lf 6124985642184786214924) (lf 954848892909928580) (lf 954848892909928580)) (lf 57729259987013) (lf 2056419) (lf 126458870415456)) (node (node (lf 1581215) (lf 936849888569327652) (lf 1581215) (lf 1581215)) (lf 14966972619) (lf 3211535) (lf 134702523695130)) (node (node (lf 26941055131685) (lf 118759604551750) (lf 26941055131685) (lf 26941055131685)) (lf 12765570287955624935450) (lf 3318163) (lf 1130534360165761072))) (node (node (node (lf 647185) (lf 6494001586253917896712) (lf 647185) (lf 647185)) (lf 105565935583390) (lf 131407277777063) (lf 125356808634426)) (node (node (lf 1777801) (lf 7969732107153134878732) (lf 1777801) (lf 1777801)) (lf 57729796874249) (lf 136905775456441) (lf 1103500665089097736)) (node (node (lf 12013854883) (lf 101166210400294) (lf 12013854883) (lf 12013854883)) (lf 6107603027) (lf 3457321) (lf 137999715713060)) (node (node (lf 8707709976289488486564) (lf 972881979022819390) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510321693) (lf 3359091) (lf 1130514569895690302))) (node (node (node (lf 5436219409) (lf 882806691161735176) (lf 5436219409) (lf 5436219409)) (lf 5570601027) (lf 8121032777) (lf 126456722931776)) (node (node (lf 837756402579759250) (lf 828753600833699860) (lf 837756402579759250) (lf 837756402579759250)) (lf 1044953874766045320) (lf 2105589) (lf 1130534357749841932)) (node (node (lf 1026915284114751620) (lf 101166881488944) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 121510330671253) (lf 3375425) (lf 1103489671985922086)) (node (node (lf 11879702699) (lf 8560226106682844512324) (lf 11879702699) (lf 11879702699)) (lf 123160269373598) (lf 3506557) (lf 134706147213382))))) (node (node (node (node (node (lf 286739) (lf 1130525566220091472) (lf 286739) (lf 286739)) (node (lf 12819226795) (lf 1071967769371164742) (lf 12819226795) (lf 12819226795)) (lf 53332690018385) (lf 3441023)) (node (node (lf 1187977) (lf 1044936277747367944) (lf 1187977) (lf 1187977)) (lf 15235326147) (lf 136355080093924) (lf 8486529204579442917448)) (node (node (lf 1286173) (lf 7969876226739257507860) (lf 1286173) (lf 1286173)) (lf 6107521091) (lf 2007261) (lf 134702523645972)) (node (node (lf 11678310562) (lf 1071957878195994672) (lf 11678310562) (lf 11678310562)) (lf 9003002018649834291348) (lf 3547567) (lf 1130517866820010022))) (node (node (node (lf 2483200005) (lf 7674476113383164837896) (lf 2483200005) (lf 2483200005)) (lf 2523156) (lf 15369789635) (lf 125354795368476)) (node (node (lf 12013723795) (lf 1044909887320539144) (lf 12013723795) (lf 12013723795)) (lf 8412670170696942895236) (lf 131407076245678) (lf 1835104)) (node (node (lf 6375858207) (lf 7969741127546529169444) (lf 6375858207) (lf 6375858207)) (lf 6376005711) (lf 3449251) (lf 1130507970141470742)) (node (node (lf 1400875) (lf 909831590682116158) (lf 1400875) (lf 1400875)) (lf 136904298930377) (lf 3227993) (lf 1103489672657010736))) (node (node (node (lf 13490069641) (lf 6493947543058389352456) (lf 13490069641) (lf 13490069641)) (lf 12685107357) (lf 9003074085041039229092) (lf 125355869110316)) (node (node (lf 14563860629) (lf 7231790286609372577804) (lf 14563860629) (lf 14563860629)) (lf 57730333745223) (lf 1728691) (lf 1103464381204840456)) (node (node (lf 1581201) (lf 8191210142822503530532) (lf 1581201) (lf 1581201)) (lf 6510223433) (lf 3195157) (lf 1130517866014703642)) (node (node (lf 97318390292645) (lf 972891881070067792) (lf 97318390292645) (lf 97318390292645)) (lf 9224371956933029675210) (lf 3375461) (lf 16845832262))) (node (node (node (lf 1695889) (lf 6494019600652427411464) (lf 1695889) (lf 1695889)) (lf 21475369022) (lf 1108016365787996326) (lf 109964048269376)) (node (node (lf 50029859676187) (lf 7969786150348663422988) (lf 50029859676187) (lf 50029859676187)) (lf 128107668906181) (lf 9445854497302812360888) (lf 1130493675819008012)) (node (node (lf 6778298403) (lf 1044936279760633894) (lf 6778298403) (lf 6778298403)) (lf 14698569875) (lf 3375413) (lf 1103503965503078436)) (node (node (lf 1433647) (lf 7969930293024530235454) (lf 1433647) (lf 1433647)) (lf 14832853205) (lf 3424633) (lf 134703328313412)))) (node (node (node (node (lf 1204357) (lf 1130534362313244752) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 1071978764487606342) (lf 16040583343) (lf 16040583343)) (lf 123710025179345) (lf 8043555121041219354652)) (node (node (lf 1712273) (lf 7674701293364533772296) (lf 1712273) (lf 1712273)) (lf 6778691653) (lf 7449698347) (lf 136352864600136)) (node (node (lf 10537361549) (lf 1044936278686892054) (lf 10537361549) (lf 10537361549)) (lf 14631395522) (lf 1810621) (lf 1130514567077117972)) (node (node (lf 126455515504802) (lf 8560145030894435418160) (lf 126455515504802) (lf 126455515504802)) (lf 66526963769417) (lf 3227975) (lf 1130534359494672422))) (node (node (node (lf 10000343173) (lf 6493920521460625080328) (lf 10000343173) (lf 10000343173)) (lf 16711688377) (lf 1876069) (lf 7822257251347178405932)) (node (node (lf 1220629) (lf 8191291192222633558024) (lf 1220629) (lf 1220629)) (lf 12027736546106405347394) (lf 2007267) (lf 1884262)) (node (node (lf 1826975) (lf 828759099465662500) (lf 1826975) (lf 1826975)) (lf 7449731147) (lf 3227913) (lf 1130517865746268182)) (node (node (lf 102816082665643) (lf 1071961177267748926) (lf 102816082665643) (lf 102816082665643)) (lf 1117015867454554312) (lf 3391835) (lf 1103496269726875696))) (node (node (node (lf 9887652997286160605188) (lf 6125057697579801018376) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1564735) (lf 1892455) (lf 7379562422871689527354)) (node (node (lf 14564139159) (lf 7969660049559096819724) (lf 14564139159) (lf 14564139159)) (lf 57729796874309) (lf 2007253) (lf 1103478674856214536)) (node (node (lf 2885984291) (lf 828755801064947750) (lf 2885984291) (lf 2885984291)) (lf 123159329751240) (lf 3162391) (lf 1130494776941264932)) (node (node (lf 103915728511141) (lf 1044953873154637912) (lf 103915728511141) (lf 103915728511141)) (lf 1810525) (lf 3539301) (lf 134704671424600))) (node (node (node (lf 113261375897744) (lf 792708305905909768) (lf 113261375897744) (lf 113261375897744)) (lf 12953575601) (lf 57731273498697) (lf 116561118134336)) (node (node (lf 10404224882845128286226) (lf 936849886958714892) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 119311039013001) (lf 2056411) (lf 1130500272888872972)) (node (node (lf 6778363941) (lf 8560145025396877279270) (lf 6778363941) (lf 6778363941)) (lf 12544200349672429731908) (lf 3506485) (lf 1130534359360454692)) (node (node (lf 7449485359) (lf 8781695118660283990078) (lf 7449485359) (lf 7449485359)) (lf 14832803997) (lf 3187075) (lf 1103509465208782916)))) (node (node (node (node (lf 1597587) (lf 1130531064717836382) (lf 1597587) (lf 1597587)) (lf 106114751766673) (lf 141302345441489) (lf 8265096193911231774748)) (node (node (lf 1812111379) (lf 8781505937789120135176) (lf 1812111379) (lf 1812111379)) (lf 125908377182403) (lf 199018181902378) (lf 123159530176596)) (node (node (lf 14832345229) (lf 6493992588950267789338) (lf 14832345229) (lf 14832345229)) (lf 5033730061) (lf 25636356158) (lf 1130531059751780372)) (node (node (lf 3288653833) (lf 1044931877553094704) (lf 3288653833) (lf 3288653833)) (lf 1549304248956297288) (lf 3490125) (lf 138000118366250))) (node (node (node (lf 11074117765) (lf 8781316786604770230280) (lf 11074117765) (lf 11074117765)) (lf 172627486793770) (lf 1603338648727339044) (lf 116559775957036)) (node (node (lf 14295408787) (lf 5534689831825006821388) (lf 14295408787) (lf 14295408787)) (lf 1646665) (lf 2023651) (lf 125358956118106)) (node (node (lf 12819095703) (lf 8560081973902582349860) (lf 12819095703) (lf 12819095703)) (lf 14027448523) (lf 3195149) (lf 1130494776270176282)) (node (node (lf 102266125508770) (lf 972885284000301124) (lf 102266125508770) (lf 102266125508770)) (lf 52232909840411) (lf 3211615) (lf 1130525564072607792))) (node (node (node (lf 94567664820356) (lf 7969732104954111623176) (lf 94567664820356) (lf 94567664820356)) (lf 516155) (lf 56631493189671) (lf 116560715481146)) (node (node (lf 12416360585) (lf 6124994649384040972300) (lf 12416360585) (lf 12416360585)) (lf 57729259970569) (lf 25233924200) (lf 1103489669972656136)) (node (node (lf 12013838499) (lf 8560081975002093977638) (lf 12013838499) (lf 12013838499)) (lf 1008921229322158224) (lf 3326231) (lf 134702523777060)) (node (node (lf 103915460010125) (lf 882809985267433534) (lf 103915460010125) (lf 103915460010125)) (lf 6241869853) (lf 3457387) (lf 138004682702958))) (node (node (node (lf 5435957261) (lf 8560081958509419560968) (lf 5435957261) (lf 5435957261)) (lf 9445602264933595545776) (lf 66527500738633) (lf 119859653066816)) (node (node (lf 102814874558611) (lf 6493992585651732906004) (lf 102814874558611) (lf 102814874558611)) (lf 972891882211803272) (lf 2056429) (lf 1130514566540247052)) (node (node (lf 125355869642914) (lf 7969849217236121141290) (lf 125355869642914) (lf 125355869642914)) (lf 121510330785989) (lf 3424567) (lf 134702523793446)) (node (node (lf 4228243495) (lf 1044942872669372484) (lf 4228243495) (lf 4228243495)) (lf 12913153249393756454942) (lf 3416479) (lf 138002668585030)))) (node (node (node (node (lf 1409359877) (lf 6051162634893771505672) (lf 1409359877) (lf 1409359877)) (lf 105564995944592) (lf 6913040483) (lf 8412697168098940895260)) (node (node (lf 10134659219) (lf 8191237149027105013768) (lf 10134659219) (lf 10134659219)) (lf 125908377182341) (lf 16040902862) (lf 1785946)) (node (node (lf 4228112411) (lf 7969849208440028119066) (lf 4228112411) (lf 4228112411)) (lf 1495245659191148556) (lf 3195139) (lf 1130494776001740822)) (node (node (lf 7046832165) (lf 8191327243009885143088) (lf 7046832165) (lf 7046832165)) (lf 15101272277) (lf 3277139) (lf 1130531061228175402))) (node (node (node (lf 13221798021) (lf 7453160220494521352200) (lf 13221798021) (lf 13221798021)) (lf 9224227824150619963546) (lf 125909316706469) (lf 1409068)) (node (node (lf 152834129715218) (lf 6272559594774731063308) (lf 152834129715218) (lf 152834129715218)) (lf 40136939708425) (lf 2056403) (lf 126459138850916)) (node (node (lf 1843359) (lf 972878685588357156) (lf 1843359) (lf 1843359)) (lf 16040714443) (lf 3244303) (lf 1130507970409906202)) (node (node (lf 26941055131661) (lf 127555697705030) (lf 26941055131661) (lf 26941055131661)) (lf 12765561280206010400794) (lf 3342687) (lf 134702926594110))) (node (node (node (lf 647199) (lf 828753600028393480) (lf 647199) (lf 647199)) (lf 864796144299262110) (lf 1108016365787996386) (lf 1523770)) (node (node (lf 1777849) (lf 828753600296828940) (lf 1777849) (lf 1777849)) (lf 57730333745161) (lf 141303956185273) (lf 1103503963624030216)) (node (node (lf 15235080355) (lf 909828290939273254) (lf 15235080355) (lf 15235080355)) (lf 12470404363979179180050) (lf 3162411) (lf 1130514568150859812)) (node (node (lf 8707655931444491223180) (lf 999903577189695550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 761941) (lf 3391859) (lf 1130517868430622782))) (node (node (node (lf 9731940489) (lf 101164197134344) (lf 9731940489) (lf 9731940489)) (lf 5033746499) (lf 136904835916005) (lf 136352327729216)) (node (node (lf 981871590655615122) (lf 828759098391920660) (lf 981871590655615122) (lf 981871590655615122)) (lf 8560262142083443753096) (lf 2105581) (lf 1130485979774369812)) (node (node (lf 125355869642884) (lf 936849889374634032) (lf 125355869642884) (lf 125355869642884)) (lf 9003002018649834406084) (lf 3408193) (lf 134701315047462)) (node (node (lf 11879702695) (lf 8191327254005001420868) (lf 11879702695) (lf 11879702695)) (lf 1008928926708908190) (lf 3539325) (lf 138004682096710))))) (node (node (node (node (node (lf 548883) (lf 1103509466014089296) (lf 548883) (lf 548883)) (node (lf 16040452267) (lf 972891874627551302) (lf 16040452267) (lf 16040452267)) (lf 1585320401457348696) (lf 3473791)) (node (node (lf 11879456905) (lf 1071957875511640072) (lf 11879456905) (lf 11879456905)) (lf 14161633475) (lf 128108541542600) (lf 125357748158536)) (node (node (lf 15944730714125) (lf 7010501420816051503126) (lf 15944730714125) (lf 15944730714125)) (lf 119860593516738) (lf 2007229) (lf 138001058529300)) (node (node (lf 126455515504802) (lf 7453340386469849055280) (lf 126455515504802) (lf 126455515504802)) (lf 1777753) (lf 3195205) (lf 1130525563401519142))) (node (node (node (lf 4630683653) (lf 7969624018563054534664) (lf 4630683653) (lf 4630683653)) (lf 20669825044) (lf 15369789603) (lf 126454307012636)) (node (node (lf 14161207443) (lf 7674755336560062316552) (lf 14161207443) (lf 14161207443)) (lf 1026937276495052932) (lf 811091) (lf 136354475212896)) (node (node (lf 1302683) (lf 8560036937906308562980) (lf 1302683) (lf 1302683)) (lf 7449747535) (lf 3383707) (lf 1130511268676403222)) (node (node (lf 3959791659) (lf 936853188446388286) (lf 3959791659) (lf 3959791659)) (lf 15101272265) (lf 3277145) (lf 134701986136112))) (node (node (node (lf 109960827576452) (lf 7010456377123196321800) (lf 109960827576452) (lf 109960827576452)) (lf 12953559213) (lf 9003056068993060733092) (lf 9150611975841031946284)) (node (node (lf 1237129) (lf 666609715362562060) (lf 1237129) (lf 1237129)) (lf 48933166964745) (lf 9224480056518695862450) (lf 1103466580228128776)) (node (node (lf 1843393) (lf 999889283538534436) (lf 1843393) (lf 1843393)) (lf 12396644407632502259728) (lf 3227925) (lf 1130525562596212762)) (node (node (lf 97318390292621) (lf 1044949475108126800) (lf 97318390292621) (lf 97318390292621)) (lf 9224371956933029675162) (lf 3391845) (lf 138002266783818))) (node (node (node (lf 1433759) (lf 828759097586614280) (lf 1433759) (lf 1433759)) (lf 21475369008) (lf 1108016365720846502) (lf 8412616123096857378880)) (node (node (lf 50029725442067) (lf 855785093665898508) (lf 50029725442067) (lf 50029725442067)) (lf 119310502109321) (lf 9445854497302812229816) (lf 1130494775330652172)) (node (node (lf 368677) (lf 1071957877524906022) (lf 368677) (lf 368677)) (lf 1744981) (lf 3391797) (lf 1130525563267301412)) (node (node (lf 3288719403) (lf 8191291221909447508030) (lf 3288719403) (lf 3288719403)) (lf 14832853149) (lf 3449251) (lf 138001863196740)))) (node (node (node (node (lf 1335429) (lf 1103503968992739416) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 8191291228506517274698) (lf 1450033) (lf 1450033)) (lf 15101321433) (lf 8043645193033766928412)) (node (node (lf 14027202705) (lf 7969849198544423469064) (lf 14027202705) (lf 14027202705)) (lf 97926681115941660810297348) (lf 6644391979) (lf 125358553464916)) (node (node (lf 86322065875085) (lf 855766397270605846) (lf 86322065875085) (lf 86322065875085)) (lf 119860593516738) (lf 9445858999802391134396) (lf 1130517865612050452)) (node (node (lf 3288653861) (lf 882802288686039088) (lf 3288653861) (lf 3288653861)) (lf 1549291054346960968) (lf 3260743) (lf 1130500274902138922))) (node (node (node (lf 11074084997) (lf 828743704423596040) (lf 11074084997) (lf 11074084997)) (lf 16644571321) (lf 55531981545509) (lf 8412580083304722071596)) (node (node (lf 5704491029) (lf 8560226073697495678984) (lf 5704491029) (lf 5704491029)) (lf 1468229558448218178) (lf 2007251) (lf 2031736)) (node (node (lf 10671579287) (lf 7674638258362913259556) (lf 10671579287) (lf 10671579287)) (lf 6375989319) (lf 3260681) (lf 1130525562327777302)) (node (node (lf 102815948431523) (lf 107764488126532) (lf 102815948431523) (lf 102815948431523)) (lf 1794139) (lf 3440987) (lf 1130517867491098672))) (node (node (node (lf 95118293049477) (lf 6272631650169745866760) (lf 95118293049477) (lf 95118293049477)) (lf 4362592315) (lf 61029942616135) (lf 8412580091001303466042)) (node (node (lf 1220745) (lf 8191020978444014092300) (lf 1220745) (lf 1220745)) (lf 44535120437257) (lf 16712130791) (lf 134702523547656)) (node (node (lf 2886000675) (lf 828759099599880230) (lf 2886000675) (lf 2886000675)) (lf 1008921229322158224) (lf 3211543) (lf 1130496975964553252)) (node (node (lf 97318390243469) (lf 1071975470918910040) (lf 97318390243469) (lf 97318390243469)) (lf 6510321755) (lf 3457383) (lf 138003608961118))) (node (node (node (lf 1187857) (lf 7674638242969750470664) (lf 1187857) (lf 1187857)) (lf 12953559217) (lf 7047274597) (lf 123158187999296)) (node (node (lf 10404368998033204142098) (lf 972878683977744396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 128107132035209) (lf 2056379) (lf 134702523580428)) (node (node (lf 125905692565667) (lf 8781505954281794551846) (lf 125905692565667) (lf 125905692565667)) (lf 12544200348022960848916) (lf 3522869) (lf 1130496976098770982)) (node (node (lf 3154468903) (lf 936856480001867844) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 3219847) (lf 1130534361507938372)))) (node (node (node (node (lf 1597603) (lf 1130534363252768862) (lf 1597603) (lf 1597603)) (lf 105564995961004) (lf 15101272273) (lf 116558702215196)) (node (node (lf 5570207763) (lf 882780298453483528) (lf 5570207763) (lf 5570207763)) (lf 125908377215173) (lf 15906676909) (lf 125358553464916)) (node (node (lf 8117414155484147122316) (lf 7010501423015074758682) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 6241787973) (lf 17249018081) (lf 1130534358286712852)) (node (node (lf 7046832167) (lf 7969930285327948841008) (lf 7046832167) (lf 7046832167)) (lf 12691900407449987481672) (lf 3178833) (lf 1130514568553513002))) (node (node (node (lf 13221601413) (lf 6272568599774962565128) (lf 13221601413) (lf 13221601413)) (lf 172627486793754) (lf 13134550210374361710628) (lf 116559775957036)) (node (node (lf 14295474325) (lf 5682263784414951669772) (lf 14295474325) (lf 14295474325)) (lf 44535120453701) (lf 2023635) (lf 126458467762266)) (node (node (lf 14966841503) (lf 855785095276511268) (lf 14966841503) (lf 14966841503)) (lf 14966989007) (lf 3244301) (lf 1130496975293464602)) (node (node (lf 102266259726498) (lf 1044942878038360132) (lf 102266259726498) (lf 102266259726498)) (lf 12765570287955625001034) (lf 3244383) (lf 1103509463866605616))) (node (node (node (lf 94568470151309) (lf 8191093033839028895752) (lf 94568470151309) (lf 94568470151309)) (lf 864796144299262110) (lf 61029808136231) (lf 119859250413626)) (node (node (lf 14563844233) (lf 6272568601973985820684) (lf 14563844233) (lf 14563844233)) (lf 57730333810761) (lf 25233924184) (lf 134699301781512)) (node (node (lf 15235063971) (lf 855785095410728998) (lf 15235063971) (lf 15235063971)) (lf 123159329702032) (lf 3162395) (lf 1103489671851704356)) (node (node (lf 130303739076749) (lf 7969876249829001691198) (lf 130303739076749) (lf 130303739076749)) (lf 6510321749) (lf 3285391) (lf 1130511271360757822))) (node (node (node (lf 3288473609) (lf 8781442887394336833544) (lf 3288473609) (lf 3288473609)) (lf 1597507) (lf 8121032805) (lf 123158187999296)) (node (node (lf 120407060603027) (lf 828752501322055700) (lf 120407060603027) (lf 120407060603027)) (lf 1044949476249731208) (lf 2056413) (lf 1130517865075179532)) (node (node (lf 1026915284114751620) (lf 855785096081817648) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 117112149942421) (lf 3391803) (lf 138001058676774)) (node (node (lf 7449468967) (lf 7969930296323065118788) (lf 7449468967) (lf 7449468967)) (lf 123160269373646) (lf 3441021) (lf 138003608223814)))) (node (node (node (node (lf 2483101701) (lf 6124949611188743929864) (lf 2483101701) (lf 2483101701)) (lf 12550824099) (lf 827491) (lf 119857237147676)) (node (node (lf 10403094675) (lf 909801896486158344) (lf 10403094675) (lf 10403094675)) (lf 1026937276696404162) (lf 16040902830) (lf 136354072559706)) (node (node (lf 6375596059) (lf 8781505947684724785178) (lf 6375596059) (lf 6375596059)) (lf 1695823) (lf 3260675) (lf 1130496975025029142)) (node (node (lf 7046733833) (lf 8560262124484747264048) (lf 7046733833) (lf 7046733833)) (lf 136903762026697) (lf 3391829) (lf 1130534359763107882))) (node (node (node (lf 1122313) (lf 8781325793804024987656) (lf 1122313) (lf 1122313)) (lf 9224218816401005428890) (lf 128108474179749) (lf 119858310889516)) (node (node (lf 10604437650) (lf 6493920523659648335884) (lf 10604437650) (lf 10604437650)) (lf 48933703852103) (lf 2056371) (lf 136354743648356)) (node (node (lf 1286289) (lf 999900283352629284) (lf 1286289) (lf 1286289)) (lf 16040845519) (lf 3260687) (lf 1130511268944838682)) (node (node (lf 24741897609229) (lf 130854232637510) (lf 24741897609229) (lf 24741897609229)) (lf 122610379350171) (lf 3408225) (lf 138001461477438))) (node (node (node (lf 1216014783430770704) (lf 7010510420318724866056) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 105565935485086) (lf 9076870068535266394278) (lf 8265123232001670463546)) (node (node (lf 14564139145) (lf 7969741114352389636108) (lf 14564139145) (lf 14564139145)) (lf 119311039013061) (lf 141303956054201) (lf 1103509461182251016)) (node (node (lf 8338730055520019054755) (lf 936849888703545382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698586323) (lf 3195179) (lf 1103496268921569316)) (node (node (lf 8707709976289488486540) (lf 1044939574134489150) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6241820701) (lf 3252619) (lf 1130525565012131902))) (node (node (node (lf 1187981) (lf 936849886690279432) (lf 1187981) (lf 1187981)) (lf 5570617411) (lf 128108608659657) (lf 119860189937736)) (node (node (lf 981886983952629915) (lf 999900282278887444) (lf 981886983952629915) (lf 981886983952629915)) (lf 1663051) (lf 2105565) (lf 1130496974890811412)) (node (node (lf 1368103) (lf 972878686393663536) (lf 1368103) (lf 1368103)) (lf 9003002018649834406036) (lf 3440961) (lf 137999849930790)) (node (node (lf 12819243183) (lf 8560262135479863541828) (lf 12819243183) (lf 12819243183)) (lf 123160269275294) (lf 3359103) (lf 1130517869235929162))))))
set_option maxRecDepth 524288 in
private def p18601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf402047b996020cc4197812d102d1c8e5648346831b1bf40c6872315021e8a391c18d00d2019c3918a8915b11c8e0c687a90dfa2b2c0c6878f03e2046402f853d0bbe163403484ed0e461ee41648af3055a09dc13e8ae895e701a4033844d089e2bf2391c18d0dfa2bcc39187ba94c30c3c00b81848e4704b438cc5110f690636034806709421bf45658a810e4e049c08c806909da063438c874915d604a40968731102e0264530805f0a7614f42f785df0ab2163407983b510060c3c3fe827705020aac15e87ee8e331bf45408acb0e4e063408c8af7091a1c8c02f853d0bbe16343918511093604b403484ed10020c3c3fb827705021c62391c3330e452bde0968abf8a221e6a391c331025a1fda0c6cacb025a1f8c3c987df091a0464391805f0a7a177c2c6818c8a8315043fe8329100529c629c805e94bf2a6c3ed472783ce07ac3c94723865e1f6238dc71b03ee07e43bc471b8f1a07d43f1471995ee1faa37ec12914be019c277871d0dfa1c7c0db815303221c6a37eca5f00d2019c55f8a5f0e3a04b43978a710dfa123439546fd95f2049c38c806909da0c3c39482770502115c3938021057a0ab42c585ef0a3a002c04a86fd01a21c8a57cc06709de052c0a781b70e3d297e57c822915f2297c0ca87bf0f4609c45824a5f80ce297a582c06100ce086c3d145dd8bea17742544b03829e08cc0dc81a895f3019c0348af9025a1e1c0338a5f0a221de2580c06900ce128257fc44d09491db63cf8add0ed92bf625287ba83cf07c40f387a295f712344004af989421e3253fc1f90f3d0636034806709da1f6c18787d9002e09dc53f818c95ef0af41564af5889a061a579c06900ce116c2524af186662982538c32f0e5116ee3d182290e4115862dd85608ea713bc3a98a710f1d2bae575874895bb054c56e4aef80d60d52576c597068d2bae119879e95d30c3c3d54ae782a6077a2c8c5790b212b9627781c703652b8e10084a095c314ec02f4adf8f1e08cc3d14add89de07140da4adb80e20134020852d0a6d2b6625087ba95a3019c5684ad78422099a56ac08b15a709c45664acb89de2b2a2bbc5f50aed2b46030821a959f022c10d4acd83fa086a54ec081039e2a72565c159040606da564c40307ed2b1e39785110e612b160fe818495871354560c4f10bc617d42f9455b8ad617642ad4a6580be29940204abf89421cc2301c1fd0bfd16b630185f50b592af626a822b032e098a2f2c5e70bc92aee39e87d50e49167e2fa859e8fab04bc3ea470989da13bc00d801d0de21c2404f810f02012ae612a823694c701fc5314ab7867212822a2c5450bde14aa554c737091a1d0a553caa9150205f425d84b3154d2ad619c806c956709f40054ab1865e1dfa557c19b0e992ab610684a0955705440b94aa9841a13bc130820d00d21282551c31f094115762f6855c8e9f1d3c55186e8954f119c324474f838206f43a7452d8bbe14b2552c48d0f0116fe11185bf09a92a8e0dd86e495431e0422b87f08a6b17bc29a4a27895213c451385da8a4f149c28a4a9f81062a7601a805095370cd45484541865a0cc43f845238b22017c2918540953314f402f4a9784f22a5602f82ad0a7a2a4e2ef858c8f9f09ac3e74a9189da0c2a159c27d05652a3e2768400951b004c0db4a8b840a06da544c3310f51192624d8648950304ac5404a878bbe1542542c5510bbe14f2531c11114c515362f6854c94cb29942944a8384120612540c20914d129fe22682b294fb13bc134815c94f708141304a798412098207fc10d01fd29de23f817894eb17bc2ac4a7389f213d427781df03c60814538c153036d29be19d84008b1317b42c44a6d825629ae27781ff04da097207fc4ef09da03fa534c4ef04c1299e2f785448ba317d42e847d589de13b4533417d84d61f520bac175001e05f2135c4ef04d60572533c0a3020529962f6853894c700cc0284a61865e1ff252fc4ef02560982517c2090bff05440c245f1806228ba293c5ff0a4e096e2f884f084b313bc276810282bb096c033825882b7056c0ae84c694bb13241cf848109c516fe2f185678bea159a292c5e50a4a15fc131440989e210242df85f28af715ec2b8c6010ae116fe2fa85be8ad315a413285250afd296e1128a4789e2291c2b445ab8c0216aa0d8c4ef047608f410f81b094b3179c2b44357840606c21a6c34d00ca0d5a52bc4cb088614241be4a5584a608aa529c15502a6293a528ca5111560b0445144eb8a2e13aa528c8a5115e0b14450423f89de090c11f4a4f89de08fa452c2d7057e2292526c00300020c8c15f82ab017a292e2c785538bae154a524c4f10b92291e2f385f682af05540ab84c6948b0cfc03643f9825a0fe2521c4cf09d129061f884088b6717b42d94a3f899213aa51ec41114770cdc1aa4a39843628de0338148946b122c24384cf09ce13cc2634a33810e011a518c2e9008d106604582710435104e10084a287f71064209850e860f0a0418343f787f601a41fb4a2f81120b8c0234a2d825a28ae208833707f90c1e19a830694530f4c18183b709e216ac513c6010be1289626a84351447178c2e3c5f50b8d0ef61e98303077928861e783b8943f0d241a5806c943b02a407e4a1b8416061250cc6a507161a4250bc36106c6006211ac24f046928560ac82030319284e332838d0cdd) (ReplayFast.packedGroup 6 0x17bc28e85390bda14cc3ad86f3003e0c02073c05f0a7617bc28e85390bda14cc372801f03221e04373827d01cd1b9629d85ef0a3a14e42f685330eba1b9413e801b01cf039c026476d83f2047402f853d0bbe16343cb876f0f2a06342768457163628ac3cc476781d613d43cf8acb0f1a2c9437cc79f15961e340c8876c8deb07ac0fa877289eb13b40c6833f080103ae07584f50dea1be40bb87cf0fbd05de3b3811d046605da3b3c079160905de40b81f310021fdc198805f0a7214f42f685df0a52163452f8ac90f6a126c02f853d0bbe163429d85ef0abe0ab40d0819b001209e440a876703521fac0a8843f007a06e40bb4ac99002205c3fb833103e6017c29c85ed0a5214f42ef858d14be06340fe8b35100a2b24575caf316292b262768b2294bf205c3fb83310f0e115c57582ac8df313d43cd8acb0f0e1be452f480189da1fdc15e82c30fd60c1c40246f983f62bd237ac0eb09ea205c40086f500ee01c43da86f915922b960fd8ae48deb03ac27a881710021bd43ef8ac9031a13bc53d46f581d613d440b86f515962b2237ac0eb09ea205c37a8ac9891a1e6a37ac4f50f0e03ac40b832d023a07e402f86f514bf06543da46f58a7617bc28e85390bda14cc27a84ef03f62b940d981b70df206e40a5801b0603013418080e781ce002a27ac0eb09ea2c7437a8ac9165601e45408a5e96572c7407584f50dea2b243f181f315e2047c276805f0a7a177c2c68a810fb22cb45a087dc96531f7453e87ca9593047c59480790a222b22594c51115e207c402f853d0bbe16343fe8b2d15911bd627a8b2b09ea2cdc37a807700f2297c5368b288deb2c740758b3709da13d459e8b3f0dea2cec5a0c33506151bd6578811f0fc607cc02f853d0bbe16345a084570de92d063bc826b84d61dda59fc77f032a1ea259ec0eb15e2047c58e8b370fc607cc02f853d0bbe163427a818d166a2cec0c684ef165a1f163ec825d04d21f1259dc18d09de09843ee4b3781d613d458e811f0a222cdc03c8ac8966f07c4578805f0a7a177c2c68b37164d2ce6140830c966f1ff4578818d165a203459ac3351667023c0364b2d858613b41558b2384ee0c3258ec18d09de2c8c58e8acb14f21e4a58ecb23165a2c7410281fb16631de4597c1950f452c7659684f509da13bc58e47e382fa1f8a596cb230f2629a427a8b2b89da2caa591c4f509da2c8c595c06b06152ca654d87ae964f1e34592c1950f752c8e07584f50a2213b4277879f163b06dc00b830c89eb0ed427a8b1d0fb608240ff8ab2963b0ed40758511100513d607583b5031a13bc53084f49627019410d40eb81d62c4c5918b1c962703ac5918ab701d62c4c591c20104161ed4590c1950f0d2c6e190827d162b0b0c1564b1381d620044028b130fbe29a60c68a68962703ac3fb82c304fa0c8403c811d15ea1e6c0f8805f0a7a177c2c682ad161b113424f4af589de2b2c0db878702a606443b340eb81d601ac1da84ed06162bd2376c07700e21bb257ac20b04022ace3d581950f0113e618587da81d7128407583b5031a13bc19e84f584c21f6a075cab701d503b627c84f509de06cc0db806d02a62c6a075c0eb162607c458e80ed09411bd619282c3056103b61da87ff00f2047c192805f0a7a177c2c6853b0bde157c2ac85390bda14a403287f105862acc0d486f501da000600080409567052c004814f055a2bd43c046f5820a06e402b804b0de903ae07480eb161a2c541068ab30fbd2c560c684ef156609843ef4b0d89da2c3458a83b5031a13bc3ed8b1f841a0982559c4ef04661e6c5658207163206dc3c388010296054c0fa8767003e2acc55b8804956701e4190805f0a7617bc28e8ab30fed2c7619e84a09637020c0f14b1989de081c0db801709da2c5e19e830e962b08cc589c3b509da2c34574c4ef0f2e2b2c1038ae896230ce410384a0961b0cf41854ae9836e1e040a986fd83221d720c6c06700d2049c0c680790dfa1d1454d84a115d11ee63fe8acb091a1e5237ec12d0256063403c86fd159613b42778b010f722c245868b0f8466195a586c7e30fba2c2e54d87d696131e4c583c79b0a221e7a3dccb01025a04ac0c6807914be2c1c3dc8a60960f2b242888b0595362012564ca9b10192986401851110011ee637e8acb031a01e409687b916020ed4246881694bf1f7c3ee83b514bd1ee63cd8799076a2a6c3cb418d824e06343a0818d0dfa2b2c08c8a61025204ac0968ac90f72017c29d85ef0ab21ca43ca87d901322bde11980f295d7000c0204a61831a1bf40348067025a13b43fb83b514c21fc2564cac903e21f62564cacb0f292afe53f8abe958f2a443f847b980d2019c2508af10fed06360c68b010dfa2b2c09587b8957f1e4c0f987e28f731e4c3f187b90faf12343ed47b98dfa2b2c3dc8119031a2c043f1879303e6017c034806709da0c3c56482810fad2a2654480f301322b1a544caeb04662afa0c6c6fd15962c040c68af70f3d06365808a8915d21bf456587b9023229fc02f853b0bde157c1198b05035206e40c64b058dfa019c0a58184831b063457ec06100ce086257cc05f0a7a177c2c682bd04f20ab4579c44d03152ba637e8acb024e2b66554874894ff07c453f4a8980d213b4187801715112b2629e85df0b1a09dc00b82bd15ea0ab2544c6fd00ce061239fc73f0042)) (q (ReplayFast.packedGroup 6 0x2b2c378871781ce13b42778b0f0f291bc6084818d0de2047408d88030e491bc60848acb0e2e2afc5138a6b0de21f7a535c10915961c5c55f805f0a7a177c2c6853b0bde156451381fd01ce1d6c11980f3000e2baa3adcacb0f3614e42f685970eb5289e161871700be14f42ef858d144e298e3f1849b0561289e02f853b0bde156429c85ed0a520b0c0738ae50df3144437c4803958a004c05f471782122b2c073833f067a1efc38b87d90f2a1fc43b6c23303e2017c247853b0bde1564078876d01e51efe08e811f0fbd1c5e38b805f1006289c0f887be944f042456588030f211c5e19e87169007019456981088e2f04240fe8455961a03ae29e85df0b1a14ec2f7855916362c5407587da8213042413fc18d14d5042608480e704fe2b8c22a87d88de70f8451344558fc61de427684bb09661bca13fc27f02121f743bc80e709da12ec25983390fb2119c22a87e2821306342768109063e100438b47e789da0c7c18585408e2f1c5c57888170662200a38bc31f15c50426084827f0eba039c27684bb09660cdc19f86e509ea1e14379c46708a904263798ae315ea04743798ae30e36042402f46fb88060d4a084c71b01ce13b425d84b308ce200c084845588ae1ada084c53b0bde157c2ac811d01ce13b427786f90466053c07880f30352198404a809b0372115451387170212298c37d46f384fe1bcc38d8803097612cc23387e715eb1e1c550c5110f191f9e07384ed09de1f9c22b82550cc11f9e08e805f0a7617bc2ac80e7101a1be419a8a61046603c4079848f0edb0f8404d8a268de701ac08e827f067a0ce43ff87850fea07d4159c05f0a7a177c2c68b0d056509fe379827f031a13b4200833f0de30cec3f186f10fb51bce379831f06460c9c57187fc8de709fc0c684ed0de6100237ec1fb00d91bce13f833f06761c6c379878115421e32379c11d00be14ec2f7855f06761bf416186f28dfb047402f853b0bde157c19f833b0dfa1bce37987f08dfb047402f853b0bde156429c85ed0a52039c572811d00be14f42ef858d0df21db422b8add16361bf213fc27f0fce1f62574c3250fed1f9e3f3827f15c6200a572c2330003000407947e784fe1f9c3ec46f1891a1e4c1898ae50de11f9e13f87e710071fdc28887fc8fcf047418f833d0fe21dfc0fa805f0a7617bc2af86f383ea019418883130fce1bcc57280370f2a2c0c02a427f86460b0c13f8ae30e362ba43ef811f10052ba613f8ae30e360b0c191811d1007017c29e85df0b1a200a550c48d15e9200e15582b104ee09f412e8aa1100509fe161832304fe1f7c3bc811f15d21f8c38d845700be14f42ef858d05612ba60358323067a1f6c5748b0d16352ba62c685df0a7a017c18981ef0de22b943c9427f8646047413f871b00be14f42ef858d0a7217b429482c30646000a13fc33d023a0b0c191827f00be07c40fa8ae915eb1dbc57283130dcd09fe29d853d0bde177c2ac858d055603ae08e80e7000e09f4079823315d1039e075827f01ce01dc03c8a7d14da2aba564caad0fc52a1602f8a850179039e07584ed031a039c20040038082000c1554a7d89da28b43ee47cb81022bca3e3c4ed145a2ca212ec4ed061d039e13f80e70fb209743e2c7a9150206543bf425d831a01ac277827f0f8a039e13f80eb066e039c3ee825d0f5e2a04391c1950f0909760c6806b09de09fc075833701ce1f7412e82690f95039e13f80eb067e1f8c19d80e70e462a043eb472381d60cfc391827f0fc6039c19d848d15651c8e13f80eb06761c8c3ed8a7d0f8d1c8e13f80eb067e1f8c24680e68cc714e42f68597058613b439140e784fe039c5658a810f25039e075833f01ce09fc3f1833b063e12ec259846710020c04074849b09de198a180c30103ef07b40fb877290031e3c374c1950edd039e13f80e715962b22073c27f01d60cfc3f1833b097612cc23380e70dd20c4c4008ae5159329b43c9480184fe29b437846e989de2002073c27f00d6063427780e915920c4c0738ae50f260974134879081cf09fc075833f0fc60cec18f86e901ce1b9a564c27f01d60cfc3f1833b063e1e5c3c080e783ee039a27ac3370fe909fe075827f00e201e403b8aaf151e13b427a830b15912bce0fe806c89eb03ac19d84f4959313b45718a2d0ffe12344064aaf89da28b43d74a8f89da28b452fc6f715ca1e62515c79f15ca1bea27ac27f00f201c403b80eb066e1b943ff87af0dee2b94246879884ff13b4075818d14de03ac0c684ed04fe0c7c200427f89ea09fc515848d0fe128ae13f80eb0f9f06342768401067e1ff213fc0eb031a13b420084f503e2047402f87cf091a14f42ef858d01d60fbc19b87ff0586126c156827f14512056032806b0431200655086628f9f03ac3e7830310060cfc3f5c20b09411f3e3e7830315651f3e075830310060cfc57146e5866e0cfc40644f581d61b9427a476789da0cec18546e589da063453744f581d613d42a0876703f20474075805f0a7217b42cb86e515961e543adcacb09da1d6c3aec18d151d1d6e19b879905861c8a372c76703f20474075876d01ce2cfc0fc811d06032acc0c684ed06021dcc299806b080114ce27781b702a62aba180c05f0a7a177c2c6818d09da115c58d8401066e06ce0ca87ae81cf017c27781fb15ba2b940d981b70372052c07387f10a76) (ReplayFast.packedGroup 6 0x4260458af281d7000439b84ed09de0634081809f0dfe007419e80eb02120ace182826b8586010415582618b1214a20fac33915c5039e000818d09da13bc39e80e70f2503b657182330402000419e833f01da0424075809b03ea05f2119c07100f2297a0bec31f04020aca084c001031a13b4277874101ce1e52076c001031a13b4277873501ce1dba075c001031a13b427787430f2e039e546810281370484092872f0faa1d1a037cb0d000b148c58d4001831a0004037807700f2001404d87af02fa083455a409b94da0016000807900ee001407680eb031a000403b807100f2001404d80e703fa2cd408487d70fc5042633180ea81e7144457d40e781d6000403b807100f2001404d80e716161f8a073c4ef09da039c0758233000a12ec25984670cc2001424d81810f1903ae000807700f2001407580ed955e13d2075c00100e201e40028a8f01d62b2c58440eb800201c40028a2b01ce001425d84b30601026e3d787dd101a297c2888805091a1ffc19d848e800b026c19c8ae3000201dc0c68079000a198c3d1409b800201e403880770f5e1f743318a5e800300043f380010136082c551409b81d613b451680ed1642026a076c0010136065455840eb81d61fd400080eb06520cbc3ff87671009026e04d87a90002026c194832f0f561d9c3da40058f5e1e3c10380ec800300040028a81021103c60358260818b08345344005818a001407584ed01e21f743f1848d16821f6a078c663018b03145658791018a2b2c07587990f260014135800101361c9c02f853b0bde156407380e309da28b40648a88800b03ac135800101360314565872700be14ec2f7855f0ab2082c22a80050fba0ce4252845b03421f82002c20b01d6039c11980f301e2001404a8105035206e40de81bb156e1c3c37b87610fd600e4032805088ab082c56587990672129422d81a10f3907de552878c818b031400081f708aa12cc25d84670136039c27684ef0cc2126c59341f7800207dc06280010b1a1e343b785330eba14443c3453380d614ca2c6c195000113e61708350818b03ac062826b823a29f43df40c584d6031404d81e70002039c02f853b0bde15642af81950ef208cc07980f1000a04140d481b9037a06ec3738a9f0e9909ae00080c516221ba2062c00101d61c8a000c0eb01361ebc00080c502fb2a043b987bb032205f42468a9b0f5505f63c782050ea50316000824d01d6026c3d7849906722b22000c09b000203ac3d784f5066e1d72000c09b01d61ebc19c87eb01361e8c08e86f500be14ec2f785590f52026c3d1811d01d61ebc0738b110f1e2b7c00080f3058e025404c80c481d703ac19183270f9e2ba2084c19504d503ae075809b0f8a03ac08487d9159603ac38b410981d6026c59f40eb81ce12ec25980eb02122a040be830188ce0c02084c109031a13b453580eb0b1a2b2c08484ed0b2e1f8c3c9848d09f1165e075858d15962afc02f85390bda165c08482c3031a1adc331c2330cc51ade276879f068e144420183fd0f35163604d80eb0212039c25984bb08ce0634276840109ea0c043ad44f58f461c643dd40eb82122ab408487eb031a13b453582c301d600043318455846607de0ca87788003026c0f3805f0a7617bc2ac85390bda14a40d280e715be0002075c09b03ee03ac37a81e90ef103ae0fb810900be1ba458c820715fe03aa0fbc09b0f461e3c58c820709e904260fb8acb02122a0422a811d0f7e1f8c3c9833b0fad11560fb8acb02122a0455f82c300be14f42ef858d08aa198c1198a628cc7039c39244558f261e7c288849b0f362c6c19d8796821301ac0c684ef067e1bcc035818d09de098419e806b0136115419e81f7159601ac04d87930f1e07ac08441f781ce12ec25986f108ce07dc08e87e3060313b424d86b683ef01ac0c684ef04c2026c37881f70602069402f80e70df21c840ca86630f0d1c8625984bb08ce13b4277877315be1eec22b86608df3026c37c819515421de237cc7a30a221eea0fbc71b03ee05f2180c09b00d613bc1a186f1100206dc00b86f90e420d04180875b832a1e32390c4ed06191be63b981910ea51bc6035818d09de0cfc37886f384c21efa378c06b031a13bc13086f0818b1c843d980c50e051bc619e806b01362cc427ac09b0dea042222ac1e70213115402f409b821207f404d831f09421f9a247ca910ffd05de18f832306422b1a04dc6f10136047453687c70f7d026e08481fd031a13bc130809b0de204240fe818d091e128427a8177144d13d659987dc891f13d424787d90a221fda247c7fd06721fd204dc10903fa063427782610de204240fe8acb031a026c250848f102e04240fe86f1013612840c681778a2201b4047880c81371bc40848acb01361bcc55f805f02ee1f7419b87de82ef1bc4379810915961d6c0bb833706761b9424687fe8de70cfc19c880481371bc408481fd1596039c0c6876d157e026c247c7930fba1f8c59a87d68137017c29d85ef0ab20fbc378810903fa039c27686f904662be407980f10a221fbc04d880d060e298424786f28edb0cf419c87ff0fba1db43cc4a6b88021efa513c18d09da10043fb481782122b2c0c684ed080205de40b879b02ee2bea378c6f1021207f40c68803811601b2378c10903fa063427782610de11c9627684ef0cad1bc637887d90212))) (q (q (ReplayFast.packedGroup 6 0x1692299c5df0a8d148e2f68a708a4316142c1451f8b0a15ba28ec5c30b8113d62e185a089e3170c2ca44eb8bb21752274c5d90b9d139e2ec859289cb17642e543cb8c020f2a271c5790b7912ee2bc85a8895315e42cd435d8bae0d72252c5d70b71123e2eb85a6878f17bc1e344558bde161a225c5fd09e111262fd84f0888f17cc27844458bf213c2221c5f709e10f2e2ed84a886bb16741ae400b8a42002a1e4c51f00150f1e28e800a878b133c52e4385899213aa1c1c4c914850e060468a3c86ff132c222423b89de08ea1bec4c909c50d06266837e860b13b41e3430189da0f22159c4ed079509fe27683c484d7132c221425d8996112a12cc4cb088d08f62658448847313341c24233899a0e020fbc4cd06f907d6266838283e3132427241e7899213a20dbc4c909cd06ce277823c831b13bc11c417d805e28ca0bbc5d90ac5053e09683fe821302341a840ff8bda155a079c013030903c60f08081043503b600a82a68003000436840eb82d62892073c1511435031600b82a6812305440bc406f805e011a02fc53f00bd001619b806c800313bc0c6800114f200040c684ed09de01bc0028103002a03c41874005800a03aa037c001031a13b4277806f0206004c54584ed09de01bc0c68103001a004c00280010122053c07f8a73154e05cc3a7409b8bae1522048c0c5000101be000818d09de29ec000818d09de2c7c0be400584fe0006000818d09da13bc002873d02060054037830d0fb501be00080050e7a13b4277818d0206004c037877915961e4c2468a1b0fc501be0738b2f000b039c000818d09da00140378acb01da026c04884ed0002063427780f302121d02079c4ed031a13bc07981098206005418640f380021ce43a480770662017c29c85ed0a520acc12e82810e7d026e19e87ea812329bc04d406f81ce2cfc073800500de13b40c684ef01d61f540818015061e07dc19a872d04521e12037c001031a0cf412e801504b201ba002c0910fe2001407980910f7103ce04884550faa03cc0908728812300140738109159605f43ea8177068229fc0be84ed09de063408180910faa15040d9805f0a7a177c2a880bd04d61cc20d9ca850e55053e3d5878f091a1eea084c00501ce000407580f3013606cc0fb823281e7001438d80e701d61f540bb84ed09de063408180910a82017c29e85df0aa2053c07380eb0faa06542dd4005800a1fac079877f01e6065407387a881e700143f5800501e606cc07381770942081c0848ab2836700040c684ed0802026a0bbc18d01fe1bb2084c27d06521bd427684ef031a040c04887d500be14ec29e85ef0bbe14742a888010212053e05e871c821313b4277818d0206027c048814f001600740ca870281e700143f580e701d70004037c7390002065439a400581ce063427684ef00d603ac0818013000a1ea40ca81850efd001607384ef00d613b40c680eb0206004c0db80ed013e000419f809b067201bc0c3844d08b60012076c1e70e4e1e3a002c005101206843d7406f81ce0ce4076806f156503b60d9878480df0c7c07386f500020cfc04d833902ee01ac03740eb80020cfc04d833902ee0c7c03587390e861d143a081eb00dd039e000818d09da13bc07580ed0e7a2aec3f181030e12005407381f3091a1f6c18787d9063e0cd419d81770fba1f7c161812314c9039e07680e703f61e4a076c18d01da0424076818d09da100407580ed0002063427680f3061e005412c81f081e703ac076818d03ea200c0fd8b0701e61f54252417d80022b62076c17d01da01ac0758acb060a00040c687450e922cd455440ed82fa03b4119c06b0002063427684ef066e1b9419d87450ffe040c2468013036e1e62076c0eb02fa01ac0c680ed166a2034288880481db03ac035818d09da13bc11987d50206004c0db80ec846700043a4873504662aa20bec18d09da13bc0be848f06021152247c17d08aa1f543bf82290e5103b624784a5091a03b2252c73104521e32247c76f04521c7a22ac0010e8100161618079063e0014386801d14c905f6075817d03ee0c1627684ef031a0c020fbc4ef00d613b40c68103002606dc3ea8305067607dc1a0c1210e621cac135c48d0e3d07de53f834104d607dc22b82290e610d0603c831f000a03b60768780860b13bc276818d020600541a1830d068109ae3cf84570edd05f6000874904d62b2c554833b02f909ae00087490e6a09ac55482b3867607d2135c00104672b740c8873283eb00040f8c74902fb14443a340eb831a08040fa817701d61f7440180010e7a1c2418f833d0fb61f6413e826a81d703ac27684ef04aa195a075c1f502ee08040c680eb0fba200c000873d0e120c7c19e87db05661f62075c20103ea05dc07584a082ef00040c6807100f21bdc07f874481d7000419f809b067a0c7c07581f103ea08040c684ed09de017c29e85df0aa205dc18282330e8a1f54081817d0e590c16000818d09da13bc3a083018206004c56242338002063427684ef00de1d0c3ea81030e5605f604880bc82ef03ac0f88001067e026c18f805f0a7617bc28e833d03ea0804119817702fa1ffa119c001031a13b427787410efe1fc4081814f060a024404f800b003a1c2a0bbc001067e026c19e831f00de1d0c3c087d501db08a439540eb83ea08040c6823301da2b2c3cc817701d6) (ReplayFast.packedGroup 6 0x1a4e1ee8692906b0f742ea435b86b60ef240bc00f002e0a82349c3d907a61a4a406c221031920261f8869c900b0cec3fe480386760ffa400c23b0443087c11080188feb096c2d583bc8f0b0fb412287f506be1e1407c87ff85660cec0d883fe8ffb0a0418447eb87da1faa3fbc3d90ba91fd634e86a50367091418181b28a4f11f40f343bb87da02dc1d0823883eb0d640fa4373896e0dcc1be41b180ce04dc0d8429b8942082c23141b3879e096c2d5844509d60fc41dd829b01c6129c24a8527034a06ca0fac7b903e91fae1d187ea8fe30eac1c147ef82ce088a2d6c5ad0a291fae05b82388fcf0fc434d416d82da1c3a353c3f10d4d1f8e1e986b0836709340d942d185ae0b4416289ee8fc3288c26947df87420d02310c3d90c4118461ec83e10c2118861f086208a4b149426a458584a61612379c6f30e4d1f760c284668bf30d6c2fc45e78bba179a3edc4ab095a11723ecc00f15891f5e1ee84448e1b1c3426b47d582da088a3b0c76108951f3e1c586a0836b06d412280f900d601a40d8814104bd18561ee83e107b218523e3c03500a51f1612982848f7f083c0ed47bb80d2097a2e9c5d30a761c9a3dcc0ad04491ed6126822a8f67132428b850e8a27094c28947af827201b23d5c47d0846151e267845c8a7f151c29f40eb88ee03aa3d4c01102f11976128865c8f4705c411e479f8c5202bc34c479d824e01b23cdc5e309a91e660fd821a8f2f027c05d472387c21c8a001c07900051c2619b87088edb02543b6468b88d61a2a37fc1ff0dfd0eee1e783ba8f2b006c56d4793879e290238cc3e90e311e161f2878487fb04cc1fe458182661602394c201083117be129851483a7020c0e940a9826602a2143c02b0e5106d61858309002e0a1c2f781b48f230cfc103806c8f0b03e43c2466388de05a4331478f83fa062a3c6c013001a05e2028c07f00a11e1e0a881888ebb00bc555474f84f20aba37ac03901751a161f483408a8f1a142a34689810e086a29fc685115e14fc45846858eba1d3a1e0c6890dea1a12054c0a90781077603e81dc8f0b0d7c1824781885600621abc15906ad0ff619d83c307f9127e09a825e893b1274035849e8eff0434029436d87a20d6c1b64581878603f2133c267081614742c04779824602f23b7c76f060d1dce089850e85ab0b543f2476f8bee0a823b6c023020e02c2271c3f509c615523b3c82b08ae20d20d3c1a704691d8628f82268ea71d4c26a475d858e0b0c1648a108eb7064449d47538bc6159c112474f8e9e0b6416d8a0a8e9f281c16e8a088e7f108c1bf44658e7e218a219c41d0865118623284b508c11d3615e89b28e07046c38145338a6602c23a4c87d0e8f0b0c16789ae8e8b125c28745bb84f216ea2b2c56504451d0e0c7819110e11d0638b82228c171484305473f831e21d239ec195032224b239cc42308c51cde0ca897a800714bc2c782c300051cd626084c502bd1cce121823a8e6309e415c82aa8e5f0fb40fb472d85020c3a395c1ed00e62a621e0c3c10205056e0ad8184814f029c05f472980fa011a393c41f08651c9609586e888ff108c23f472380960ede22284e706390a6e1e783f1076d0a4e149829b003103b600680ec8e43094c132471f873a17da38ec85d12b20af44ad471b899e14640f8447f88fe09aa376c1690871101e37684068e330e640fb471789ca15aa387ca4704451c362f18567044510d620f84348bf317e41b64055806e0152385c151030d1c261ff806106a51c0e04c8a848dff022c095806c8df304b403646f783f60862345c4750d151bd6238846b0d0d1bce51184d48de312ec29846ed8a3a11222bac0270ae91ba6102806c8a8b0b4c1b5854500811b9e0498099116d15162a280b08dcb20fc246883c8da300f421f81788d6f00f400c421d80ca018c250412f825e028c05f4217843a018c10b457f94b215fa331c41d0869182628e86088cc30fa40fb4657813e03ea300c1f7098209aa2fec20504bd17ee1af81f68553020c1a9429f853e004415445f989ea11222fbc3e506be0d022fac297047117ce1f385ef81f20c122f6c29714ad0eee1f883ba8bcf178c26b45df86be09fa2edc4b50479176605b83408baf2b0426945d59582135a2e7c41f0929172e03f806c8b9300340b945c3806e014a2e0c03902f116f603c807100ee238a0fcc5bd10d207e443b4005825a023400245bd83da07ac44a45bb80420af41568261008116e600680528b53021c2d3c0311461169603583508b431684192832f140116865078323140516761f6850e8aaf105c1a643fb8066155a139c1ff04d2165a137c11507f609cc137850e87f7044c1fd821b0b3701ac1a941d383a6015212bc12b04ad158e04085628b2f023c10d44a989520d1a2b1c1cf0ac5165613681ff159d164e13c82aa8b1b027405f400980120aaa299c5330a6d161e00b81788b0b088c2b3857d04c5075e05e8553079107560eb81d50a1d160e00b82a28af30834251457586d602c204dc09b0791155e08885568acb0f2c2b2456f84f20ab20eec02b00a507660ee850b03b1014608980508ac700d402a455f806a15660418052850b112c290826485070a1414184c68aaf01fc0294551841a097a2a4c08d069d151e2348a508a83022c51c453f85b2229229ec5e70ae914ee2f385c8888f17d422345398bbe)) (q (ReplayFast.packedGroup 6 0x8a456a88c284d322ec4608229118622dc134825e95ab07fc0ca88be88030ebc2004ab584022ad2139cad5117609cc13b88be95ab008413c83310572113415685910a622b5445f8adf80ee0102139c8bb118209cc46180c9045222d254bc2b7152d22de5708adf116e08a445d441988322302570c12b11852b3603b8acc916f2b2c45b4adf825222d245bc81b00c2019c0c281511172066c45f821b103623040cd8271117d1b9e04588be826b04d405f41458dce232c10588d300d6019c2888145119d1b9e10188bd03fa22fc10588d303ca01ac033807b064e2b8453a848d0a2223244678401075e0f0c45b86e715ed1ade14186b695bb02fc45a4adb84e223023ecc7d9008d127e2ff88b884ef0654566414588220ffa08cc33b023201ec1918277055a2a4c2cc834708060ff445b811d0236230c45a820900da051424f427784ee218a56cc0c911812b4e0d08acd90362b2e06c88c08caf0d042ec865695932b2444d82c313ed2b2615b82bd1155252e0d0819b1295193e12982550c9d194612986508c57094c12a862a909b090c426409189960242512c8190ff2115c3c44955807a0a9a3fdc03b0175031626584cd001e0312254c07905b212a23c5c78b08a2114c3fd478b8f16113c3be4941899208bc3e8426787b6099a42dc0070555214e429894112ca0644442485390b606640c9885290b7248c0cf885c90a30ea41be484d847e04c40c647ff8ffe2892410c8e302e91196232885b10422134232885b1042214242dc465033a067c0c9885a909b065c4264921810e219601880468f270b3450342a5801e005c15246098c121e4a305c0af12a917d61f483990be917be30585ee909f12e4261845c904306640d0819f124106ee410884f103a06ec411484f837a06fc428483789421182372c6e5106d2086410884f03822192563c3e1088d1f863f087268f47125c14e87a2958b0784560c08100a52ace2658ab295631b7c40382c30ff1156e558855b09921aba2adc38b0ab52afe03c80770f592aee579845e957306b40c644a9808212a42984587807a161c152464182d6059c3204ab3839e05d2558c4cd0d212abe26584c909152ab62c485a294af098451d47bf80f2295a2adc6a5028602bc30d426388ee1aa20d1c55b034508d6127823504c606943df495587be296a2cec4cd0496167249ac1af047d160e0078582924f05ac2df4365892e0dfa099c13306c91196493846510b1249e4938195032224d2493c927033625521f5c017001e091440643e387c60fac07e4aab8a1214340ef4aa9807607da103c2071461194612a8650954f2a9c4a08983031e2592553caa7033a064c4a74aa7925a065c491460b8c161c82552c08d08352a8e1ef84469543145c1cd837c8cbb19743394a9f953e11cc23b86bc953f1afc23786c0953711e435f4a918036013204cc09901792a3e0ab85c0951b0ebc07e4a8b84fa0ca41564a8980360102542c3350ff909ae017817902e6125c1354a81884611f41bf4a7f82b2080c0c24a7d810e2b3253dc2011626104a53cc20b031505ee01e80c502f5181e0568684861f0cec18745b587ea03bc53a85b489d313a43034a7388ae11444de4a71835a06c23b9c12701f5045608a877294df048c5134a6d865e1cc2535c3230e6128ee194827d055515160518580881b00742a242ed85da02242068a3a88ff0a5c24b847e94d326b422b89a294cb091411d45d987da1762531c0af04491f7e1f680b70fbd29863dc823294ab038c55c453d8a2614f452a4a5f90ba115c43e4a5d852e17ea001c32300051fd61f387f481ef0f9c07b492b892e24aa2fdc3e50bf509be041826e94af0b3c010804094a30854109806c94870f4c2214a4182c206940ec4a39850e0762519c03b054128c60468ab492e70e7434245f9896e12e405543d187a217e2081c35f06c6040a495c42702de0dfa470c127020520064ab819110f103d600c80f51001197e1ec83d30cbd236e288893686cb04dc11d425184a225cc47281bf1261094612881bb03822382128c8db037a24aa11bc251046d03de07b836491c7130c0aa88e28b93004c2e44a2b85020062513c09301791a9e1ce82388d3f1a9c34f45698ad2088a4d4c209030d26364d489cb0a22273a329c2530ca51cf600e80408c0b1814429873d1245068e0b381a28c0b289c3024893931a224c0ca896c8ca709543294a278336063c42e4a25910a260c0ca89649447045c09c81028c0b253c39e88668a7b14f430247af827e1eba3ffc7ff129e06644334a1b85022c5a1b2c36506091ffe0cb81a110b91fd607c82b28f03018c030825e8923107c248446d88da1b023a0c1ff04bd0e962678517074a12041be463587a61fd22e9c4290f0103ae20f80ea894b0e2c31a420d84be08341048460892711a422f43018ba60c020d9c4d3144610d202fc05f094a0fd20d8c6a5028206c40d94301883e124a0dac16b0e8106c607c82450ffe131452781b5036217f20dac3e701f206d418047ff87ce03e412287ff0be51d063a0843488b3060422c4a0f86060c6a500c20b02b5238e135803d02e51e16533858a8d270d14334438987121a0a33ac037022d06ce3c286930366111c2be87210ce922be149826a914b200c1594895825617f243bc2210bfb293c2fe823a90c70cec184483f9432175241ec4fd04b9) (q (ReplayFast.packedGroup 6 0x226410689390896148413288c4841b166c55b84ef08be0832221c08d06a508364268461041a29fc21e413d88d204f4211836502c20a4c387429b8536117209ec61508f60e9c22180ed0ff617c409e444385261754268847b0c2a0d241a5822f107e057449c870f0886268452c84310d2e0dac112483f88d212fc41f8b01109920fe1218469041a2ae4036413d89a208bc070813d025e02fc3c680a5107e057449c88f8907f090c2fe46158c2a20fa4d8c92b030a1182427c8990ba9117e26284b902b6117a3f3ca170e2f0e841a083a10e2e02d2350c7e70d4112fe25884be909b213c2308a7f10991f3e3e7868e934f2a1417c493988ee193a471c8e303b51ad603f81de88f711ec34143d587aa1ad2497c3e107a6187a30ec3d30c391be612e85d48d03092c37c4187942a061a149c3dd052509660b0825884bb0f741ec869484b3096412e84c10d0111ce23986ac830f061c0fe81da8b37018c2cd4929852e0eea471c7c703bd0dfe26188e306fd24360328069029123e643c819f126d23d626684c709ee0d02021c3a100860a6417c442b84fe141426344298856130421480b5068123be0ed88bb03bd23ae554834091d300f417b46818a1207da33fc67f07e21a02470c3f10bdd193612982550c99181e1ac860691b3285c1a048d380c61692468c063146d19d61f685f706820d8c51145658aca19d4189831111d119d64d8831911d5159647689c1062a26ca151c3ed0bee0d0411c836306c2238415141f583ea179a151c675054503c607881da883b05ac20e8564919f004c0d788e08f33022c3cc48cd9376258422b89ce91970c8c2dd48c9831e1b2a416c8f9105a064447a48c795420e6c25b86849147125c2ce483d93da25bc22989e08f271e4c49c47ab899e06da3c9c45712851d760cd88608ceb00ec33a468d86be287225fc4c3097212fc26284631402213a300c483052e0e7c1be84fd09fe1802343c483107a120c1be84b504b1192e1f682388c73021406d8865047117b625a84b7073e17b2252c4a50c71185e3e885f98bf211dc23d86868bf32a6c346444185761e4a101c9ff14160adc50840b382a200bc0598202887b090c0c643318422192a149c3e10c2d09ae13c829281671e1c13580b285270cc454a428f816a08ca135c26b0f0d009e1b58027051d09ae0178292816702cc0a8802f02f2108c13540ab898202aa149c15114ed02ce3c38151117e031c173815105d20614105806b005e10f414987fd08ba02cc22080d9019e17e43bf88ef0626270a220c7ab052e1d8434883dd0f8a05ce0a386728167031c02282e902a200bc3ae80d5016605cc23684408ebb0ba42fc802f0eba03643bf844182a200bc0bc84410be229fc3018a2f1146077c123865d134d231633c84770cf9230e063890c91830c9c1a348bf805e05e2451c151005e090c4068179002a109424b88a304050d562cb806b06a922f6096841a917700d40bc476194321aba1efc3df015e1d8245cc92911b206f449748b784820632101c203008d22d64e98a7312c921de43b815c915f0cc42dd4355811e0d5222fc4b90986117a2efc3a10bbd14561f885148af715ec13248a3925622ba2e9c3b50656017a055c0ab0ba522661ec83e10c4504d60528134816b02d405c80188bbf0f942ef447180e22a22154c3350551042e08584708107020c2e1489787d21a9a07ac24501e9206e267846689c7138c513480382ea05e40a98aaa8feb01fc2e1477f80fe1dfa04cc11b01311fc60de8a908e9300dc14082a2855b0ab456482c7057e0ae444c42ad855a1d2416982cb11411d264f782d9112d0ab615689f08e8b1d244dc473f87d20e6c28b841a8e7308240c5458d899e1eac39c80e70e7d029e053858d06811c5e14881f68bbf17ec54285de8df3132c3a242ad855a281a373c4810fe11b0624d86c08d6f0ce41aa468b882e15222f9c209031915ee2bd822a8b1705ac387455988b629e2235c46b0b7d015e03f805680b7162c29582ab00b6010227cc095081911d6019855888e3027c09380fc88db00cc029421b843611b423a84710d7911b623686be886f05ac21b822687170e2c2eb44378e2e10da24fc039005e038220cc33b0df10f061f886a4855b2b2416788a284ef125c11e4273948e1fba099c2450be61fd4099880284370f04345868c830700dc51540cd819a1b9c565881b033606540c188b902a222ea101c0630309060e06680631596206c0ca81851175048620783fc8233054435b40f3866a13e2066c0f304ee03cc5668acb103610640f2820b0406082446988bd118603344658327118e0b0c569819b11a222e40a88121089a144424688cf11921b4408c8a97118904865658121103503360798acb1036127c4638acb10360334090c0f30f0e086a066c4190416234c10488c303ca01ac079818309f2231413c844d06622b34565881b033622e446086d1118a0af413982ad119a2a4c0668a99024222d224fc1a111a110660798acb1036066c24f421b833622e2079c8bf083203cc45b8af311762b6c10d81ff118608a456e4ab594fe180c0f0441980d610623ecc44d0f1d15be04387d884d30c8c15b856e828b023c55a40f3828a2b5445f8ad9116a03cc1344ad581e609de13b88ba828b03cc45d8ad915aa22d2079c0f315b222d410488c30242051256acacb1036) (ReplayFast.packedGroup 6 0x2c4a28fc19710e1146e53f878f03b113c644a873289db08cc11c84b709fe0df2275c06315dd138e1f3825889b3256c197896283e311f40f844d584221912149c2930f32078a012c54100490a560fb82950169109e24b842702de08f2269c4c10f46285a268c6b511c5131e08681de87d706bc1f544c3874202dc33a44a7802e1ea2252c2e105d607da24ac175089112464ef845712d912361e986b307b6187a23fc1610b7d11ee14c823888e71124005445f83ba170c17a439987321802151c24b0545116608f85d2885713b42154451819e18e2225c1810d7511260218141028e03ac04b86211585109624587d085fb11dc322428f82ce24b20b6c35f07ca0bf412c4097812e0504005409782da025a13bc043158505b62248297051e0e1c2fd804309aa178c2b3827709aa178c2b387ef02da2b0a13bc27709822982147c449052e112c13b84c1084a109c147444b8086112414b84d30bc6159c3f783a10bf605b42eb428f87420a3a224c04309aa178c225844108920e361c6868288971fdc220804309b2178c224cac70c4511060a3800a886b0a1c2d481d8825314340f140e181c204a405f43ad85ca0eb2217c1af052510a640089368843048c271441f8332254a0afc15f098d0f5e06782fa82bf057c50b43c98b36165a198c3310cf90ece20f85af0b6214ec275843514821252055c4c301550e764728827032a237a1c5c18d04be04c60c68131149d029e09480a686df01ac3dd430588a2113c4b442d180c60194251420384060b4418289fb057e27d2101c203088227dc16089f0860b0b2c15c8a08853b22444ee82c313cd0a4e56281da84cb278c4ba848d13d5093e1fb824e84b32294182424f8366272a11bc3b5115108d6414818f10550896112885c845714643d542298452114422989be8453256c2278966844b256c161895e8447088c3a18855032a24c2111c9530eba24920dfc92311ba06fc4a641f59356242c11489628037007400d80cc82ff1d140bf874d10fd06ce40486a4834f11f438d417f8e8e0adc43d416d87c20f4c3064165894e0dba04dc42109361162012c7f503c5002e0058025012f010c1498ac2804b010c04d800b09aa178c2b38225015a0e1c2fb892f1585002e04b809b0016050c1c3804309aa178c2bb816503622b0c1ee8025094a069c32a402589aa178c2b38225015a17842b885f7004a197a0b2c043070e286426a85e30aee16fc0b084970bd6148412582350ace089405685e10ae2176432585f7053a05fc32f8ac28137059404d82930ba905960a186f90137010c26a85e30ace0894056809b02861c7c49785d48137213c04b80430016134404d85d502ca13bc0d884970a3616720b2c3d90cb1026e26a85e30ace17842b88025849e088a005c0430136002c01287cf0286135413285e28017026c04b804302da06cc3f084d50bc617442bb85670baa08dc005409b82ca010c04d8387008602dc1f6823905121bcc354416582ca07d40a180430baa13542f18567044a02b438f825882cb07d41ce804309aa178c2b3841f02c907d602181f50baa0f6435c41f589aa178c2b381f50fc1059611286070bcd026e26a85e3004a2b1c30c4097812e010c0b2809b012e010c26a85e50bc608ac1af8ac71486183a13dc0ad0ea508ae2b387b912e5059626a85e30ace184c531866c8137025c02186111585025e0a1866f0086025c1c5866a812f010c04d8a13012e1e6a04dc7f70ced025e1dd82890b8e1c9c4948670804b13542f18567044a16fc563802509aa178c20f86f302ca177404b827b013615d20bfca17098a0f5c0d7817f0f6a10f2111c2230a4a063c11543b1842218f21aec2eb09150a6e0ca8976846f135c2f0829b0ba9002e3ea8029083e08940b285e704f6025c00583c90ac20d741d883b30922173c11b81f3035107d656183cd03e90f5e50b81af0e6907d63868289085e07d21eac07b11810f2e03887f08733120c2f6438b87ae0e2a1b4c51710a10d9608f85b4869711f42c642fd8206195a14dc41f0de60da41e542658d2e2a8c3124263943a17f20b6c8350d2d010e131816d08f6010c494825d088e178c26b816d08f6010c4948a18841b13f428081da82db050c021413d88ee1a5a021c04302da04f423d8399125e2974106425987aa1872021c4d1008604f423d816d028e11a412c88c5088e15cc2be85e304a62af212cc3990bea0a5c06782fc82db11cc1498263084611a40b6860b0c3505b6225851f04461fbc0b083650c6d04f644c826308f605b430a4043827a11ec021825904ca24ba12cc293008704f412c804284cb0a5c1af85df0e321c2212cc47b02db0a5c234844b0baa147c1c382590445010e021844b0a3e186c53187ef0c6d04f614d813d028e226209ec0430896147c22484f1027a0d0c2ea8a5b04460e1c05685f702da10c4354416d84ca05b4507863e84cb0994312429b8536083623b820c8537010c130c44b0a4209cc13042658e46191209ec477027909863908630827b1a5c3058624808704f40a38042841b0f84312413d84c611a42cd8ab7136211ca021c47308f604f423f813d09a208bc23d8469074208341f4842904ca057449c834906960e8422680431346014c473826105c61c6425b829a84c30ad44d38879134a11c41308a8a84cb0d241a5883e841b04f426884cd08d2))))) (q (q (q (ReplayFast.packedGroup 6 0x28420b89608143023447d8095065e0d941d7830712b2027e53687850ae902760978918811b256c0468959064a258406b800308060ae404e836707d207dc05080c112120e3c2d185890a9a15c451d809912c60e944ae409d813a257c00180c11212027c20884d8813f035c1928961011a256415c80030806164c2c78553091e02641ca891908e6027c37a409d811a04444ac408d811a257c4ad832512c217c442e82c7011a257c2f8885d01ae020c46e803b08e214a4297854d091e0ddc1b380bb013a027c2ef4377864a25840018403071d02364ad8379011a0c944b082bf068600ec0018403019e21741bb88dd08e228cc153852f05f6123c21f847307290236140895d06ee02321bcc0d700fe0de4140895d0b8602321bcc36712b6033c42e832512c20afc1bb85e111b90dde03f80d708d90c96192837712be04444ac83790222256406b807f0b8628cc46e828108890dde20b8002864b0e9c001411181ae1732085c94d0796253a06bc1430007000c2b080c112ba000c06b82b500fe0444177895b10ba042c26a852082230444016803910a50446067890912ba035c15a837702160444294854d0132175a088c85d08e21ffc4298a9d11b9042e0858959062a044446e410b8006035c15a82e310ba256c06089090ac2257426a8a3b11ba163c0418553021e13d2001c0c11212257c08589630b6e256406b82b512b60c94174885d0aa2000c2a9809912320f0c4ae84d50a810c9606983d701ad02f62c4854d0556001c05e410b92be0c940698961080a035c0608909021617ac15a85e68217048c2a685b301320fd448c83af0215179e03c8325080a2bb22dbc95f0bce258c19280d312c2101406089090bda048c48c810b075e0fd406785b710ba14b43df45ed92be030448480990aa614bc3df85eb819e21722e6c07f0b99148623688dc81af035c29045e792be0c444ae833b029d14864b0852112b2033c42e85e585a61a0a290c07f0076256c06b852112c1177615f868281af035c1a682250d05175e3cb89188a431a0c163852086ef0ddc4ad45518006154c04c810b12310dde2eb89610aa2257c15f868306ee175c2a880cf05e90dde2ee82b50bae25842a8895f06ce01fc1bb829105d221744ad85e111ba1f7c23645e188e214bc24785290a9a13b41c7895d080a258c06082630bbf13d448445dd8bae15441eb44a9864a101425445d786f225642a8895f00fe02dc2e6c46d063223722b9c2b90d0515462a889590ac2257403f80b708da0c5446e456180fe15822a8c07f0aa2158619a83528aa30d34171885d12b60de44b0895d09da15061fd88dc8a4f2ab41c94521808e217227ac099123113b616384d594ae11c224cc70312110b6e16d86828927032c484442785ee1a0a046c31311b901fe046895f00fe2374213844586262572213c08d12be019418c87fd12b10ece15f895a874b160448c43578e2a1c4c287430389c2264a151c4271256120c40b429d899e0df20b2c4f502c90a4e22d820b0e150a16245861684c70f0c1874257875e0fda122c943130a0704478421d82ea1da40f8c16b03e10846156868283e3059c3234137826e1ba20dac4cf0a4d068e26781f082d31fbc10881a2822f010c2df40fd874603f40da85d706be08741e284810dce13f427f850109da036433a8289053215043f3848d022e0a4c0a984d0822f0fdc08b81b3088a13940ba815d048a18ac0b482630dd909160ba8945050a171a10ec35f036a03f41d185d7043a0a8c1d280d911a2095c486854907ee09140d9865d05390c0616185d2843b0d7c0da83f701fa175c0ba815d022e08740b5864d0cfe251210ec35f0bae0e8c0da80fd022e0e9406c817507ee05ac0d9894910ae0b1c4a3411782ba085c1fb86a10c9e0ef44c540fd836a0d8c1af84c50982045c10e824309e2038c09380fd0fd60c041ab806b0a4a0c0a1abc4c1096e120422e43038bae0d7c25b84c106b2160c0c283b309260c0c34e43018f5e206c53885f2843b045c0da83a3098a13040d888d110360d5c1c585010a1a0f1411c8375036a0e8c2eb8451069a0d7c144830104390ef626a867886030d7c0d9821707ee0ec44cc887305b2267210ec175042e0fdc33f821d02d61484131c9330342215a08bc1b50746045c180836106be13141e284810a0213b414c8a171602154413185fd101a233c0d8430186be0916332867f0bdd08762f78666822f0ad41d280d9036a0e8c2eb835f06b20d3429f82ad08d21ca414483750ae61264580821d029209140d8811703b2038c0d2830107650e961d18363096e06dc07084ff08a106d62eb83e90d4e0e941f784b7154211a42f781b4874b12dc1d284c10e7e0ef4084806b06721f721dec3a50b0506d60da8678876718d434d430386060ecc1de452182d610e42e685210ac219a22ebc3a3096e130423e846306c6131425e84cd06fa13b427e81191501169e04285a68bab2074411818f103d05c60b8816f0031174e00d80408ba3224c2e881a1033225422e8c869032e217a2e7c3291531171e0b581670c5d16d628685090b6307840f181fb0d1116be4c4896b032a223a2d2c50109fa085c56886fd03c1163634f80eb0d4115ce2c186d08ae315342c4832f10b61de22b3c637042219b20e8c1d1042d0ec61d886728ac32b5c319453b8b2e023c2d2452580d6) (ReplayFast.packedGroup 6 0x9c00a800912ba256c13e87750eee135451d805b11ba1644086853112321cf404a8077078e253c0b1826f124600d40e94027804e00440638224804f257c008802700f201c2013c00912ba256c51d85910a62004404688fb0e7a01c200ac01112b600244ae808d11f600544af80c710ba089400e807902390056008800912ba256c04688fb00fe031c42e80cb12c213b416388dd1476020c2c78959091e0dac1c987c708e5004604688fb1212024c004895d12b60ca403f801112be009c4ac831511ba012438e801512c60cdc0794049811a23ec049800912ba0ca401581dd0efe036c082891912c2046c15c8575017a150a013c9090022257c4ad807f004e2374024885d05c628f44b181230092217406d896105c6023447d800912ba0ca403f8a270aaa2a1c2c88a3b058a25942d4894f06a21cac19c8966809300244ae805509da2582013c9090022257c004895d12b60ca404688fb0eea1ddc041810d1232046c013894f0be2217400e80770092258402ac2df0aad01261638041017a14a2013c083006e074c1374011811a23ec049800912ba256c13e807f06260c4446e8959006e1fd402a877f020a246408d801100f201ec42e894f01b6071c0e78961129a248c526814d03ad004608d808d11f6024c4ad800912ba00442a78a8714ea173c07781e5076a258c09685cb067e259c0f681f3129e071c4a640118236023451388fa8013002403f811112be256c004849306460024024801112b2009c42e87bf0a521534296807900fe1de44b1840f07fa106448c81e502362a62024c08d11f6024c249402781b6002200ac7790aaa16442c940118012023447d801111ba256c00a895f009201d4083891901b6217411285d30a52032c48485710242258a00ac009066a0b7c34540118502002401b8011002a0e84153401580120044172807f00aa24ac0c187fd006e01fc029833b01ee2ce2008c03700fe014c02a828100121ddc1508749114600444af8335082a0d3a008c07f006e014c14082a106ce023447d801110ba0074082895b058601e4020852b14ce02740584011806e01fc00482e7008d002600a88dd001200ac03f80530022258c4b0895b09b2002404688fb004e246404a8105013e256407d895f07661014341836505d20ebc4b28a1b045211840a186a2801300444b180271232005446e896105fe01fc42e800900ba01dc4af894f066a158c4ad82c700b2041437d80a080b3023447d808308e625641b5852714d9004602c801110c5016640289590676023447d80271232025400a88dd12c201fc02981050aea150c07f830b075e03bc02c811b081a035a079c41106a5035e4848071818e2172013c01511ba01fc0388963004e04142dc8580804f009c4af896100e2258c19d83c30e5a256404688fb01ae242404985750a861624535895a81af01c44b1801511ba04342a24071802a2374086801511ba0bfc013895f03ba017642e80790011009e03f801511ba0cd4013805300220c22013c015021a237200ac961011a23ec013885d00e2256c1638471002a246408384f9021601240518958802b009c17f80d712c60f0c51682ff004e035c4b183c310ba25844ad82c7067601c44af8049020a15141fc80151211009e4b0808d12b6009c4ac80fb12be0afc079402792b6258401380c71212023447d82b9023e03cc1c08962804f258404682b501e60d0c07d82ef12b22594118895b04f2023447d836b004601fc049811f12c604b40bd87310e9e01741148a2703ae1e442a78555129a115425d814d004e11ac1c9417b86d6163c247838f07b2102208fca6f149629b2079c95b12c2023447d895f009201d408281071232031c484801507fa258c20280f2802b100c07989630786160400a830e81e70c8c2b88aec81af2174038800992c2257404688fb10ba007400484a912bd002603f833506a6217403f811f01e61ffc429856312b6237400480d71231047e4b0808d11f600744ac82d3008214a42c48a6d12b5047652b80408093023447d8049013b024c48480950139012608f895f011a23ec011811d12c206f414083b3040a217423887950a5606e453380b106ce012401e817b054210fc17d40498372012403f86050dee06fa102c95f023e04744b081bd0766023447d8023040a02c42a584bb100a258c202838e8463031c484420592be01d408e81bd023e0a044ad832300620d9c15082e9040a25944af895b064604744b083b300ea0d1c2cc853900860e52102c96100fe10144b1841904c6079448c80c7093106f6222895e823b257c22280db10ba047c4af8075011a01244ad83010a52153408e89630ef2124a08ec08d00ea01244ad83010502103c18783fd023905161a28682823f257c18c8958823b0ebc48c810b811a23ec08380950a5214ac07f8535021603ba088c335082e0d4a085c08d11f6041c03f811f023a258c4ab833b0e4a1bfc08540fb850200c4171876e81470ebc1834009865e0cd4201808d11f601fc0248023082e049c3ce896103ca044402c81250246255c48482050dfe028c4a6894f037a0514026810501f608c4063885d058e174c294855d0b1200240d4414592c214dc5498a6d064904464b08335022201cc4a781450dfe259c2888956864b2a144ac4111865e2a6402f8a93075e29b4183895881af023447d8403020e)) (q (ReplayFast.packedGroup 6 0x8bc0a3813b040e0ffc0ef82a908560894407855b0e21026603c82b50022132c26486d70daa1b7c13c82eb090a1b6c22680990d8a030c2ad86c28133132c3c681750016141c26685030ab60abc361858f0b821bd42a981630132043c36340798d062abc04f401180221f04010c03d0996133425382a68023002c26584c90f421b3c00887d1090a11343e18021032a0022010c00b0f4201dc14988af0fa5004600581a10f41002e03c800b09961324245800b002200842b786de802312b4255801101d6118a008c09d0016132c26484890ff2004419c8412813b008400586830996132404e848904361b7c49087ed0ff20ae440880df0fa1027607587da807f12540f8402180161a0c26584cd155e0a7c01f81230139007e010801f0ead027e04f812382460b5436b412385760b2436a40eb80162aba03cc00b099613242fc40118d06132c2668807056e0a7c3f6400b80222b3c0ff84b10a0e132411787bd0f3206340058652802309c4008808100f21b3a040c2f1019e05ea03cc14104da09c415a8505099612c428384fb099a140c03c8755156605d43c681230dea1bbc0dc8773023a1e54083873a80f3051c13880110992133403087cd075a0bac3e087c30f920c8c03c81910b761f64004406189961324266816b0f9e1aaa008c2b501d600440408061099612b425585070992140c4a08211156a023e2318a9e80c30204047808700ca018426584c9042a08740f882050d921b8c3ac875f153e11c4191844d0a5216241584011826603ac0088205042606cc10c84a10fb506ce07582050426141426484af0366062c3ed833d067e051c13f869f102506ce07584ad0956118c0fa4011826603ac28284cb095a12ac26484af153e118c3ed801106720cf419f814704fe1a7c0d98765016623a404841b3899613240b586aa802313242658a9f0fb604cc075801104261282099c22901d7110426580eb0d7204cc14484cd099603ac3e784d70bd2147412e81b30686102a099c22b099a132c07587cf09ae178c2cf857704ba12c4257836d06e21a6c0578619026604e42718a550cb508ae26684cb01d61a3a113c4c90c51086626584c9044d004626584ad0956132457e8815043208140088a9e8453149456884cb095a12ac264806d0022089e54f81f4844b132c264858c843b132c528817484232b44264822f099605d43aa85c70e82094c3de42058996132410e41f589921274360881880eb01d44a141f38c1214520e3c6ad038e20f20ebc24311a224343ce84f083a71fbc2bf8ad6838f0c14248411f89ba137c4584015823e00520e2c2c70d0505ee0bd87cc837f26cc21f893a812f1e1c04b41bd89a60a541a041b385ee036c17941b18746000a0d1c1a309fa2a02090c303132903d609080f4817b02f4438417b8ab61c1208fc11f032a06844b8411f883e267a033c067017d011e042804710ca00b44db890102f627444de811f01b6273208fc11f118505ee4de8865136e05ec4e3857305da27320bdc86502f626da0c1c163117d05fe15682f50d0505ee15b868282db0ea40014165816600220b1cae703c5053600c82211269017602e804882430fac0d8411d8e0a1c1c2874031847200c446c40c1825a2912001c22d000502ee0a888ba817314fc34140ad869a0842050c43b11e9025e53f878f03b501460b58096800702b40288519036e12e425b822b0006016450a811d03121ce40c588b70a1a09240078013027601ac3b980bb028e053c12c81b311fd000e0508519147e06dc25b822b0cc208cc0fb85fb0a1a06cc1fb81210d06120c08e80cf018202e400183fb100609b40fa41218cc217ec1fb81b3056a04841a6814d02c60b4c16588ac82c727e416c889c829b19842fd824e814302b40288519036e12dc1158a3f0b4e0604004811d03121e1c0c5878f0a1a0924120801300ce00743fd8773028e096405081b3127e26040cd88828247091c13a81c5116d04860678232816f0f340fb825c8007000c49f81911105014602880ad84561ab2028c519045606dc25b80ad00a20d04286811d00b1014605b8519036e12e451f822b00b2156450a87390f0e06243c7811d116e003c1238051093626b412282550c59047639c878f04e902de05781410c35016e02d8276812f059c31d405b8016051c02d848d04ba0e1c021827b0bed016e12e838700b602dc2fb405b812e0f6412e892907760a2402d87e2812f12340d9825d079a0e1c2ec80b706b208e41c6828900b6010c08e847f012d047651486b0822320b411a819b032a23ca085c027108a063c42140ff8eb621fa07dc5bd00f601cc41240f7815e03ce0b58227086e05942b640ef87b2162a06bc7870a35032e1748434818f0a2c34140bd90ce138443a40a187ee04b40b6409f8dbe02763fc82bd0fd9026e0bf8682812b11f414e408d8936026c274851280ff01fc1958333140901fe501832d141901d646d893e80e30a6c43c4063845222d202ec1910f25016e02186f280b306040044055910e06544c2404994be221a01ac049006a015432281670b7d015602489270069012601a817505fa08bc23b8217077a0a3a01ac217066205d40f8822f1259009e4208913032a245200ec8f711fa066c417401590c2147c458401180c6080455d40098022031c008895b10ba002416380cb12c1002604688fb003a) (q (ReplayFast.packedGroup 6 0xaaa0c3c2c10d05060e15e868282f70b0c3414165859e1a0a0afc2c90d05056e16b868282af0b14341414788f21a0a09ec2cd0d0504ee16c868282670b743414129875e0c32080c3af0201048e159869c823b0f0c34e4119877e1a7207cc0f90d39045e1f3869c822b0f9434e40fb841e03ea087c24309e103ae0ae865d130e246c1da898a81cf0bcc101868281bf037c45383291141037e1918321113d002e0058392818b002c1cb40c380160e42060c00b0d5d02ce24d86bc813f0d7c34e409d850e05f40c14099830e002203fc5a1065201fa048c53b0006122a047c767106502262848128800b00140af4081800a046203dc005151d01e6002811480c300140ad405b800a0752021c005050500fe0028156806b001451a4029800a143a010c15d0cba071a00fc2530ad1002e2398161022d001600280d909f6140c005801f00420e1c00285050996141c26484cd007e1f040a18081019e1f4408e879f06d604f2005c01f0016001426584c905d21f6c54f80d90fa1007e26584c9155e17e400f800501aa0084282850709f6140c2ad83568043001406c800501b61f32005c00b01b20012005c029006a1f4400587a1000a132c25684ab09922a7c0108462807f00d43e8800b0f4200143e68061032e05943aa403581020012014c029000a00d43e187c90d06048c15b87c0806b022435b402980521f2401a8683007e0b043e1403f806a132c2648424806b001401a80810fa100d600587a1000a132c264803505ce1f040cb800901661d5421880430d7d00d600587a10052001428284fb08360214060820b032e0022014c005099612b425584c9003e0bbc3e8808f000a007c17787d100161e84010c0b3033a1d5200fc4cb09920a12008c2cb0d0500160148011000a132c264801f004200d436586cf01321b7c245803f0512037417a403f8996129c26689550da900d626584a7032a1e0c22680350ef61efc294858904d21df201ac4cb099a2552010c00b0996004400f84a70052001426687ad0d9a2afc01089550f490086226800b11961e9a00fc01f006a008436440358336232200fc00b0d9a007c3a840298022002c26584c9090a2a7c36f87b7032a1e22008c00b099613240088485153e285436f87b70052002c26585070a06054404f4011899600440ba803500a21b2201ac03f00f6004403c803500b501ee00284cb09920ad42458ab0806b1324265803502ea01ec22d8449040901ee34184c9099600d40ba84ad09561174172819b0ec6132426681470ec1016e265801102ea01e401f844d000a01ec22d805b013a1fca03dcab1084d016e0058005157e113402d819b0ed5016e193819b0eb216ec3ab401180f200fc22680050996132400886df08b6122c370807b01220b9436486db02d6016c35f407b8db207b415a86d700f61b5417a826904d60e1c549859907aa0c5c1f98406802301e4008819b01be1d62008c079007e0014008845b15621a0c17b8091005100462268005099612b425584c908ba122c00882f5013a0c8c0058005157e113406e85bb0f8102760058abf101622bc3f440118016141c2818091002101e6002800b0a0e140c3d6809d0022002c00287ad013a01e43a8409d8016132c04880bb0f4a0c64375403f8016132c28385030186002c01f86cd033e1d42048c03d012100fe0d0800b0996141c281819d01861b22008ca7f03b50016008800504162ada002c00508d2132c25684ab0992117454f4011800a11a426584ad095613240474005813a001417586df0022043a002c09d002212b425584b1099212bc0028335066e0d24215803f00b61a7c0308764807f004401f40058022001401fc1330ec5001601f801100160014062819b003d03160058751004306543a5401f83221dc2002c011013a039c01f8021021e0b8400f800502b22a0a002c2b50016141c28181db000a14a40bd8079899613240f884490069001610482e10b1201e43ac875714da00143b240798b120ad4005819b0f4e1d3c3d24021813a008417c844d01ce03144d4857900f100862268020807f0044364800b0d9a232400886c90016132c28384c90a061b3c53f81db007e08ba04ec0110016132c26480eb09160272091c4cb099a0a7a075c4cb0992122c36f40e781ce03ac36f82eb155d03ae073800b024604ec17580ea8277039c55780dd0fa1048e0738011099613241ae876881cf039c226801102460ad409d86c90ed21d64170801f0eae05ec29485890e9d05ee0058adf0ea104ee073800b026604ec36686df0da6063c365845b0dc205ec28886dc82f71044030413b8266002c0cd87a101a2156c380413380161b6c0cd87b08247132c264812309162042091c6830996133409186d705720a7c36a41238d06132c26682d3058e0a7c3f2410f8ed2002c075c19b0f6d039e008802100161b7c04ec7b70053066c3b4402189961324242401f803e1b5401486c88023008400840798f162892008c0790022058426484cd045e0504021869907be089a04cc00b0332065c3664079813201e404e40df8016132c28385030187054453f809f91de05d204ec09d013e1e1c3c4409f801606543db409d895a12ac3ed80e708c501e603c84cb09920bac24284cb02ea004400585070a06034404e815114fe23ba04ec00b095a12ac25885070992140c25784670672) (ReplayFast.packedGroup 6 0x93c4e58709003a05bc0658249139a07dc0ab80ef031d093e356849d07de233439c898c849312744e7844f1375076e0bd81db137505ee2ee817b1101029e01280a68483090443e85e5135d09062b981c510f5075e1018120823f080c4d6410f82ba07fc11387250b2a043c263811e80df02140d881dd01ee169c03785da8243075c090813b0bba222a0ebc88d13b207144f24121911e05ec4ed40bd83ae090409080bc848f06c4552424583620d320c1c13b0bba21f2090c183024109062b985e510d9075e435898f038a2642016c45f03b1000e001802c81e3000c07840eb800603aa010c0030041047e00181d68183047c06040bd817a0302090c121018108f61b480c0846f000c3a042358006169207ec0c1000603f2119c003077908c6001853a83a3000c0e8422f80061492116c003076108ae0018ad0821f000c08741b5836a0302114c00306a9089e001836e844b000c1c542218006243210ec00311a1086e00187988433231c06042178732030210ac6870181084e001887684230d2c060420f8e7e0302105c0030c9d08260018650840f000c53d4203800619720ffc0030f0107ee1b980c083ef000c34941f58fd603020f8c7b30181079e0018ace83c30f1406041dd870a03020eac383018107061d580c0837f0ea406041bd947e03020dbc37d018106ce26e80c08363145c06041a789b603020d1c4cf0181067e1cf80c08327000c309415d800605720a4c0030291063e001867882e3000c12f416f800619ea0b6c47d018105a624080c082bf000c10b4157890603020a0c4e1018103fe0f380c081ef06dc06040db800618c2065c0030ced026e26f80c081330e6c0604095800619ca00ec01d127605ac06080950132120c240809b0166272204dc0c10006025404c8481003a24ec53d897d031e29e40044099938e000c00e893b033a067c0c9897d10fe29f4004401d81820254373801c80170104378800a803b1e1c00e4095812a02644dc80f703aa10fc0af40998182025406583a30b0e036c04d40959276059c31e8099018202540d1893b041e063c0cd800910fe285451c40998006030404a80cb1276059c31e849707521a940d186ad0ce60e8c1c3897d04ce1494209861b1392092c4dc84570546026204ac93b019602544be819b01b621fa04ac0c11276032c1d180f710fe067c07f89c70012121c0fe809503a903de06d80cb8182000c06584cf036a06dc27e850101ee0a1c04e85b10006085c1d8897c813b02740ba40f7938a21fc0e289b8819727144dc81c510fe0a1c4e28157038a21fc2b989b311da21944e389b30b5225f41688487139206fc21f81c1031e002450a80cb0c9103ce06083a3004a125c0de800f02de03ca00bc017044206bc21e40f3848610ba06ac3a3018102d605a871681a70fa422840af81a2225a02cc56700070304116800301aa007602c86ac8007030405780d500061e1c3c780db01a6007206ac0c1028203540d3871b08d203cc0b6825d0d2a188c35c828d01ed03ce06080af0e3611a40d3816901aa100c12e86a9051a03ca0b4c0c101aa100c12e81a702d102be0a080ae82d3162c34b40af81aa186c0578690824713140914115828e1bb206ac1b101810186060818b00c213042a340ad83e22122050c0f914c9007e129801f032615ea04ac0c10bfe06140d182a4807f14444c0403b80921ab201cc0390076222c2f289da807715cc0c1888e8073275c44481c513a900d643c8937033625da016c46f0c9d009606084ff004a28fc1be84b707da000c01683cd04c10096060803507320094001811507d200ea012c3ed07d20094016837501b20304001890d088605fa012c0c109fe00d41cc83ed07d214342848003036e12dc01c837b05d203843c68024806b030401f83ed07d214342848003069a00d40168375012a028201ac0c109fe06dc25b84b9096a025401a40a182fe077404e85b4812b0304284850d007e000c1f683e9012a028401c40958a1213041b1836106ea05c411e403f88d200fc04a80c1000619ca04ac0c1022a0fa412b8003012a0d3410b814507e20ec44cc409587d213fc06086b90c8602542258168807f030408a83e9085a000c01dc3cd03ea1c3a016c0c1005a00e408a83e90a1a1424001803b004a030428684f7000605e401f858302a2054c0ff84cf09b602b45558a7b004102b62af81dd05f500ee06084ff0a12143401c800307d200ec25c837d014310fc012403b818200e41cc83e903660dec01d80d9017100ee06084db014100e606081f70a1a142433082330e5e000c01c847500760f240b185c103c500ee0608399069900e610182328067035405c402d8182000c47585090a1a00ec14c8233005a00e4019808903c207ec2cb817e807723ac1f480ad046600b401d40ad818223ac284803d0a1a00dc0f0808903f6000c567403b807602b2018c163006104c626281310d1a293a05ac3a106c2285c05a847a840b22044da81831375080e067817e832f07fc04f803e830f23bc0a8820c82bf065c0af818710fd065e0cb888483ff004c10f8a5302a604c454641f58b8e238432041f1914e0ed445641db827621f20ddc251037604ec45c41d5936621fc0c189b8838f22cc11b884a83670a5c1a64199813e04541a0419782f6271a020c2b50081002e15a800a818b0ad4062418d856a)))) (q (q (ReplayFast.packedGroup 6 0x74006816901b205b40a0829f02fd00be0688000803b00340b4834d000200bc0688143112e020c00e402f800200340b68469028205a406c8091053e02f4084831f069a234c1c083430192034400880390d22031c0f5840307ba1f5c1db825b09ce01cc2d5831b005e00d444e81c513e500d6201812508b20d6c02f402f922227f448283d10841009e013819b0215003600080dd001900460958170801b068c0db81b1001a0044110821d094226c40d181b7036200340048011043a088441b4011827e04e4008822f03ce2bcc10084608023068c0db800d09fa00441088008802b02b444784051121004600080d1001a068c0648011021a013c05584628023068c0db8501001a13f40ef8a7f08c6108c00081a3036e140400684fd03be29fc0f18163027203640d88179007a039c17c846109d628c2006c0130002036400882fb034606dc0d8859b0002036400882f9001a068c0db84f3097e010c27e8211030a003c1534011834606dc0d884f300221524275833900c21182008c1a3000206dc0d8815f01b200bc01b8059006a0e240db815f09e613f400a803b027a0b6c0ce8011113621541bf85c9010100ee00081b709e613f40608165129627fc2e48821010100de0af802f0d2200d41c48a11034222aa01ac64303a6032a017c02f006a266c099886e806b04ec0ad8874805f21c44cb82db133d00ae01b80fc803b03f44b9401381aa00742ec809f0286004c06d802b0195004e00e8143045a00bc0098642805f18f400e80d50bb2027c015c3cf04e5007631e801d03a6064c3f783db148d007631e801d01961fbc0d8856b09ca00ac0f0821702de198c0c7402b800218f400e87ef0ad6139c0bb84e50196064c0b380d502be015c06980af07c2012c14481c3063a04540d28343031e02e421f81ba803b074c31e401382ce1612008c175046601440a388588013140427e8a7f030e07f430180f08003000400486a480030004004834d028a0072006cab708c100060e08000801306fc000c011001a004c04e80010d5a08b44c1897b00260274229844f001229e44c240138002057a008c00102be004400980010459004e024897e802300040af822d12f500360ab800102ea057c028822d1259000601a8011005600bc0008069045e02fc30287ff02ae1e32000c03b005600d404e8001007e081c006800908520174104400d813a00bc008803f045602fc0068013040e00d40bc8157008900fe000803b005e00ac0088035013a18143ff8157007e1e3403384a2807f002403880470411000601d802f025e00ac0008011006a090c11d84c50972029407f80bf01c2055c115807b0c0900ee017812f044e07fc09a815d0e4a08fa017c02b013a00d401782270af2165402386ac805f00bc04e849c805f00ac01a8009013a014c0178055007e00ea02ac05500d201940178035013a0044031802b066e0cec17d817f02ae01b412b8149014203e408b812280db090c00081b101ee12e421e823b00da07c4012806e80db00d403e4055805e00d404e801100c6090c015800100aa06c40ee80f702ae12e421e823b035a049c50f806d02fe01d4200811903e201f60e4860480eb091c107806f81da0f8a02ac02f006a02740048053005600ec0a7803f80aa065401f402f806a02740088063001200ac115822f01161bf421e84b901ee06c41ff803b01fe06440ab8075039e08bc11586fd087a12e410f80f7046a127c0bc402b8022027401a802f045608bc1038087046e1bf40158063087a12e410f80f701fe08d40ab88be80c70024077805394d21ab2015c02f045608bc04386fd046e02741038035005616a407f8021097210f2015c011005e073c10a80870056014c05d8ac0805f01bc0d8801100c60bbc00e82e902ae00bc03e808903b222f420d80850f22033c05b811d0832159208ec035001202740d68209041605ac3c940cf844e04da03ec07d0056014e0a1805280df0044031815700de004403182e9004a033c11c4063805e00d4553402f805e027401a849d008b018c356402f805e00440ab82e902f2011427e85010362058c03e801102ae014c05dc1f500df09740c14045805e00440ab817902a60ba4022806f028602ec284850d11c502ee00882ef005e0ba403780f70966055c0bc815302aa007402d88bd083602ec200811f047e04742b2411f806a002404e815d016e03be0c0820881770cec2b240b791ce0c644d0406f81ee12dc05b801102ae060a022c0450023027405d801103ba121c24b806e8177076c00e8231013a05f405d8487087e00d430240bb83ba03ba01ac1d514fe081401a81a3036a03dc05d820c806b07541028a7f03121ce43c38a79001e083400b81bd023e080c49b803502d607dc1434205845608bc3e541d594fe035c0d181b501ee13f42808ab5030d060e2c587c5031d05f6120820482f708bc0be409d834607540b480f703620042024c5dd0ae6071400e89790be2219a023c00900aa012422b873680230274077834d003a056c02385a7013a0d3400e85dd002226ba077c09d030605ea04ec0ef03aa05a4114809d02f70d3400e409d834603dc28084fd03aa05a40da817b12fe0a1c04e893d03c605ac119422981de07540b481a301ee08bc114801d02f605f6043817d050e08d20bdc17b137503be12785ef01dd07de0ab80b281df) (ReplayFast.packedGroup 5 0x612284fd0a02004c27f8037003a02e4000817b050e00c2001c00d06ce0a4414c8025005e0d0425e83630076004c00c800302a606ac0d781590436004400486ad000e00141118203006500160048025005e0d04009829906c60a4400c800302b2054c25e800700090026012802f0682004c14c8363052200640018043035e056400682e10041001e10d803b0fea072c03c803708c90016012802f0682004c14c8363052200640018043035e086c0ac8153033204a40dc803d00760d9c07d800500360104295853514ce001c005839c800f03ec0268105020204443b68026800b03ec06f808f0baa001408281070202009a002c023009a001429b800701262a4c0c6883a800b008c299804c80070a440178199004a0d0425b801305320d8c14b8019008604a40a581b9007a00ec1ac836705120034004800309fa06dc234802902ba00141f7812d04ae10040548403028601ac18f822f0fea062c0ec8161008e16bc00a8033808a21a200ac01503da07a44b7401581f600342d780c50b46148c00a84390066046c07280e9007e20e200ac6250166039448f400582ba00941a08013007a00ec1ac8199001a083c03f86a5000a05440c5878f01ae07943bf80eb002a082420e820a802b00540cd8077122e1c0c4834005804a0d0425b800d041e1a940ae84fd036e11a4285801300760d8c26284c1097a06641b3800503a2016c2618101008e00542d780458b7a006c0054029804a0d04285819900260d8c1ac880d029a04c412680e302861a941e085ad144100260218025005e0d0400984c5052e003417081fb04321404004859b044a0082001c291005e06640128341096e004c14c8297008604a401d84c5098212f41b38289001a011400180290a02090c12581b702ba1fd423485bd0036011c0058264808f0824105843307a62922014c00d03e200a404b810f09a203d401b82030ba10116012878f000a0bec0e680370051000e148802f033200941a0801305320d8c14b8129007612f400680450efe1fd4089814d028604e42ce80970426095c01b81c70ba2000c1044045852200bc0cc80250682004c14c83630032010c094803d0076058c121824b02ba1dcc0fc80df0dca057402280fb040621a2022c15d04061c0c4234043801a127201fc5bd00360104294852b0aba14d4533804d019a02c404988d511ae07bc0d440338b8a16ac1e983b8800300cc000403d8192000201dc0d9000100e606e8000806f06cc0004035834e0002015c1410001007604d8000801b00040688001001a05a40b680350b06050400e8025068200ac46c4035800200340a0801d004a034411c401d8002)) (q (ReplayFast.packedGroup 3 0x60008003007200bc1a0400380720092000c003000212dc06a81b6800700ac0128035000a13bc0038013048602d40078017035e000c0cb8131094a0022001c00303e900260ff85950059001e0158025000e00342434007800a13bc00080130d0203ca002c203000a057406a803b005e00940cc82390006075c1a181f2800b080c0ae80050d4a0d9c1f48099014e002404c800680130e04017819904721a14051800b002200ec004401193c627a41da891c8017049c08140098186168c2a68009038a27744878a6f12050026448883914de20c2002c19f004a0012003c03b0241000600084ff003a0016001802f0471) (q (ReplayFast.packedGroup 1 0x126c0c0853c800b121c000400382d2000604a801f0002000c11e81a302e6050c348860b0009000e00187210129001604686268007000412e84470af9) (ReplayFast.packedGroup 0 0x8003000d0006002800102da001e00386ac800b00340024007812a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18601 : (runProg 6 (evenMask 217) (s18601,get4 s18601 0) p18601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u27 := (R (R (R (R (R Z5478 u43 43) u56 56) u91 91) u107 107) u120 120)
  have u38 := (R (R (R (R (R Z5722 u43 43) u56 56) u102 102) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5811 u43 43) u56 56) u107 107) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18601 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6664,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1165 71),(R Z7818 u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2453 u107 107) u127 127),Z3881⟩,⟨⟨(R u71 Z363 71),(R Z6844 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1692 65),Z2700,(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R Z650 u69 69),(R Z7135 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u38 Z1876 38),(R u126 Z3203 126),Z6126⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z7694 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,Z2186,Z3618,Z6428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6719,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1280 121),(R u57 (R u53 Z2518 53) 57),Z5036⟩,⟨⟨(R u65 Z422 65),(R Z6864 u99 99),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1760 u102 102),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),Z7490,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1981 7),Z3325,Z6192⟩,⟨⟨(R u20 Z989 20),(R Z7733 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u76 Z2283 76),Z3713,(R Z6494 u28 28)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6765,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u126 Z1530 126),Z2605,Z5292⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z6891 u28 28),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,Z1824,(R u121 Z2961 121),(R (R Z5866 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z7529 u28 28),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,(R Z2024 u99 99),Z3390,(R Z6268 u99 99)⟩,⟨⟨Z1088,(R Z7754 u28 28),Z1088,Z1088⟩,Z2334,Z3762,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6814,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1605 u91 91) u127 127),(R Z2662 u99 99),Z5561⟩,⟨⟨(R u76 Z596 76),Z6978,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1856,Z3117,Z6026⟩,⟨⟨Z864,(R Z7593 u28 28),Z864,Z864⟩,(R u121 Z2117 121),Z3524,Z6384⟩,⟨⟨Z1127,(R Z7781 u99 99),Z1127,Z1127⟩,(R u62 (R u38 Z2368 38) 62),Z3858,Z6596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6684,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1172 71),(R Z7825 u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2478 u16 16) u64 64),Z3885⟩,⟨⟨(R u71 Z367 71),Z6848,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1712,(R Z2716 u84 84),Z5696⟩,⟨⟨Z661,(R Z7217 u28 28),Z661,Z661⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u126 Z3207 126),Z6136⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7701,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,Z2253,Z3642,Z6442⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6734,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1358 27),(R u121 Z2547 121),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u65 Z431 65),Z6872,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1764 u102 102),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z7507,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u7 Z1990 7),Z3351,(R Z6208 u99 99)⟩,⟨⟨(R Z1044 u5 5),(R Z7737 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u76 Z2287 76),Z3732,(R Z6508 u99 99)⟩⟩,⟨⟨⟨Z247,Z6774,Z247,Z247⟩,(R u126 Z1542 126),Z2611,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z6895,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,Z1828,(R u126 (R u121 Z2992 121) 126),Z5974⟩,⟨⟨(R u80 Z808 80),Z7561,(R u80 Z808 80),(R u80 Z808 80)⟩,Z2061,Z3417,Z6292⟩,⟨⟨Z1109,(R Z7762 u28 28),Z1109,Z1109⟩,Z2345,Z3778,(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6830,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1637,Z2666,(R (R Z5595 u56 56) u120 120)⟩,⟨⟨Z615,(R Z6993 u28 28),Z615,Z615⟩,Z1860,Z3121,Z6056⟩,⟨⟨(R u20 Z877 20),(R Z7598 u99 99),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2141,Z3566,Z6394⟩,⟨⟨(R u7 Z1135 7),Z7791,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2386 126),Z3863,Z6610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1193 20),Z7844,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u80 Z2489 80),Z4984⟩,⟨⟨Z387,Z6853,Z387,Z387⟩,Z1740,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 Z689 80),Z7268,(R u80 Z689 80),(R u80 Z689 80)⟩,(R u38 Z1925 38),(R u63 Z3231 63),Z6158⟩,⟨⟨(R u20 Z973 20),Z7708,(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R Z2265 u12 12) u43 43),Z3651,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6739,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1447,Z2576,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R Z462 u12 12),Z6879,(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R Z1790 u3 3) u43 43),(R u121 Z2953 121),Z5817⟩,⟨⟨(R u71 Z745 71),Z7518,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1996 7),Z3359,Z6232⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7742 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2300,Z3738,Z6518⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6795,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u63 Z1557 63),Z2620,Z5516⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z6899,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,Z1832,Z3071,(R Z5992 u28 28)⟩,⟨⟨(R u65 Z840 65),Z7579,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2079 u102 102) u120 120),Z3425,Z6358⟩,⟨⟨Z1115,(R Z7766 u28 28),Z1115,Z1115⟩,(R u62 Z2354 62),Z3803,(R Z6562 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6835,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u80 Z1649 80),Z2674,(R (R Z5619 u43 43) u107 107)⟩,⟨⟨(R Z623 u5 5),(R Z7000 u28 28),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1864,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z6068⟩,⟨⟨Z909,Z7628,Z909,Z909⟩,(R Z2162 u58 58),Z3572,Z6406⟩,⟨⟨(R u7 Z1143 7),(R Z7799 u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u63 Z2404 63),Z3873,(R Z6632 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6710,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1231 u84 84) u120 120),(R u80 Z2500 80),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u1 Z398 1),Z6858,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1753,Z2825,(R (R Z5786 u56 56) u120 120)⟩,⟨⟨Z705,(R Z7322 u28 28),Z705,Z705⟩,(R u38 Z1937 38),(R u126 Z3303 126),Z6172⟩,⟨⟨(R u20 Z980 20),Z7724,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2279,Z3691,Z6476⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6755,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1495,(R (R Z2586 u54 54) u58 58),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u76 Z481 76),Z6887,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1820,(R u121 Z2957 121),(R (R Z5840 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z7524 u28 28) u99 99),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,(R u71 Z2013 71),Z3382,Z6252⟩,⟨⟨Z1076,(R (R Z7749 u28 28) u99 99),Z1076,Z1076⟩,(R Z2318 u61 61),Z3754,Z6528⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6804,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1601 u91 91) u127 127),(R Z2635 u59 59),(R (R Z5552 u43 43) u107 107)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z6954,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,Z1836,(R (R (R Z3097 u28 28) u58 58) u64 64),Z6010⟩,⟨⟨(R u65 Z849 65),(R Z7589 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2083,Z3443,(R Z6374 u99 99)⟩,⟨⟨Z1123,(R Z7777 u99 99),Z1123,Z1123⟩,(R u62 (R u38 Z2362 38) 62),Z3830,(R Z6576 u99 99)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6839 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1663 1),(R u20 Z2682 20),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨Z635,Z7096,Z635,Z635⟩,(R Z1868 u99 99),(R u126 Z3199 126),Z6092⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7689 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2177,Z3613,Z6416⟩,⟨⟨(R u7 Z1149 7),Z7809,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2449 u107 107),Z3877,(R Z6646 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1167 71),(R Z7820 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2454,Z3882⟩,⟨⟨(R u71 Z364 71),(R Z6845 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1694 65),Z2706,(R (R (R (R Z5677 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R Z651 u69 69),(R Z7138 u99 99),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u53 (R u38 Z1879 38) 53),(R u126 Z3204 126),Z6128⟩,⟨⟨Z956,(R Z7695 u28 28),Z956,Z956⟩,Z2187,Z3619,Z6430⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6720,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2535 121),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u65 Z424 65),(R Z6865 u99 99),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1761 u102 102),(R (R Z2876 u120 120) u127 127),(R (R Z5797 u43 43) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z7491 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1984 7),Z3328,(R Z6196 u28 28)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z7734 u28 28) u99 99),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u76 Z2284 76),Z3725,Z6500⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6766,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u126 Z1535 126),Z2607,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u76 Z575 76),Z6892,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1825,(R u121 Z2962 121),Z5958⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z7530 u28 28),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,Z2030,Z3412,Z6272⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z7755 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2336,Z3763,(R (R Z6542 u28 28) u99 99)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6816,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2663 u99 99),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨Z599,Z6987,Z599,Z599⟩,Z1857,Z3118,Z6046⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z7594 u28 28),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R u121 Z2119 121),Z3531,Z6386⟩,⟨⟨Z1128,Z7783,Z1128,Z1128⟩,(R u126 Z2377 126),Z3859,Z6600⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6686,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1174 71),(R Z7828 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2480 u16 16) u64 64),Z3886⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z6849 u99 99),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u38 Z1723 38),(R (R Z2718 u84 84) u120 120),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u80 Z679 80),(R Z7254 u28 28),(R u80 Z679 80),(R u80 Z679 80)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u126 Z3208 126),(R Z6144 u99 99)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z7702,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,Z2254,Z3644,Z6446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6735,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u121 Z2548 121),Z5222⟩,⟨⟨Z436,Z6874,Z436,Z436⟩,(R (R Z1787 u3 3) u43 43),(R u121 Z2949 121),(R (R Z5805 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z7508,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u7 Z1992 7),Z3352,Z6212⟩,⟨⟨Z1050,(R Z7738 u28 28),Z1050,Z1050⟩,(R u76 Z2288 76),Z3733,Z6512⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6777,(R u38 Z267 38),(R u38 Z267 38)⟩,(R u126 Z1546 126),Z2612,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z6896,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,Z1829,(R u126 (R u121 Z2996 121) 126),Z5978⟩,⟨⟨Z811,Z7562,Z811,Z811⟩,Z2074,Z3420,Z6350⟩,⟨⟨Z1112,(R Z7763 u28 28),Z1112,Z1112⟩,Z2346,Z3780,(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6831,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u80 Z1638 80),Z2668,(R (R Z5608 u43 43) u107 107)⟩,⟨⟨Z618,(R Z6995 u28 28),Z618,Z618⟩,Z1861,Z3123,Z6058⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z7601,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z2151,Z3568,Z6398⟩,⟨⟨(R u7 Z1137 7),Z7793,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2390 126),Z3864,Z6620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6702,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1210,(R u80 Z2495 80),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u1 Z389 1),Z6854,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1741,(R (R (R u53 Z2741 53) u54 54) u61 61),Z5761⟩,⟨⟨(R u80 Z692 80),Z7307,(R u80 Z692 80),(R u80 Z692 80)⟩,(R u38 Z1928 38),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6162⟩,⟨⟨(R u20 Z974 20),(R Z7714 u99 99),(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R Z2266 u12 12) u43 43),Z3675,Z6460⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6741 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1461,(R (R Z2581 u54 54) u58 58),(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u76 Z467 76),Z6881,(R u76 Z467 76),(R u76 Z467 76)⟩,(R (R Z1791 u3 3) u43 43),(R u121 Z2954 121),(R (R Z5820 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),Z7519,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1997 7),Z3372,Z6240⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z7743 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2302,Z3750,Z6520⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6796 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u63 (R u27 Z1560 27) 63),Z2623,Z5519⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z6900,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,Z1833,(R (R (R Z3092 u58 58) u59 59) u64 64),Z5994⟩,⟨⟨(R u65 Z843 65),Z7584,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2080 u102 102) u120 120),Z3427,Z6360⟩,⟨⟨Z1118,(R Z7768 u28 28),Z1118,Z1118⟩,(R u62 (R u38 Z2356 38) 62),Z3805,(R Z6566 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6836,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u80 Z1652 80),(R u20 Z2675 20),(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R Z625 u5 5),Z7082,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1865 u99 99),(R u126 Z3195 126),(R Z6076 u99 99)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7639,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2164,Z3574,Z6408⟩,⟨⟨(R u7 Z1145 7),(R Z7800 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u63 Z2411 63),Z3874,(R Z6634 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6713,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1233 u84 84) u120 120),Z2501,(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u1 Z405 1),Z6859,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1754,(R u63 (R u53 Z2836 53) 63),(R (R Z5790 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),Z7344,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R u38 Z1945 38) u54 54),(R (R Z3315 u120 120) u127 127),Z6180⟩,⟨⟨(R u20 Z982 20),Z7725,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2280,Z3696,Z6484⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6757 u99 99),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1496,Z2589,(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R Z491 u90 90),Z6888,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1821,(R u121 Z2958 121),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z7526 u28 28),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,(R u71 Z2018 71),Z3384,(R Z6254 u28 28)⟩,⟨⟨Z1077,(R (R Z7750 u28 28) u99 99),Z1077,Z1077⟩,(R Z2319 u61 61),Z3756,Z6532⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6807,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1602 u91 91) u127 127),Z2646,(R (R Z5553 u43 43) u107 107)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z6955,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,Z1837,Z3106,Z6014⟩,⟨⟨(R u65 Z851 65),(R (R Z7590 u28 28) u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u57 Z2089 57),Z3512,(R Z6376 u99 99)⟩,⟨⟨Z1124,(R Z7778 u99 99),Z1124,Z1124⟩,(R u62 Z2364 62),Z3833,Z6580⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6840 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1668 1),(R u20 Z2686 20),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R Z646 u69 69),(R Z7097 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1869 u99 99),(R u126 Z3200 126),Z6100⟩,⟨⟨(R Z915 u90 90),(R (R Z7690 u28 28) u99 99),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2180,Z3614,Z6418⟩,⟨⟨(R u71 Z1158 71),Z7810,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2450 u107 107) u127 127),Z3878,(R Z6650 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6680,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1169 71),(R Z7822 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2459,Z3883⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z6846 u28 28),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u65 Z1695 65),(R (R Z2714 u84 84) u120 120),Z5693⟩,⟨⟨Z652,Z7148,Z652,Z652⟩,(R u53 Z1888 53),(R u126 Z3205 126),(R Z6130 u28 28)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z7696 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,Z2188,Z3620,Z6432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6726,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2541 121),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u65 Z427 65),(R Z6867 u99 99),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1762,(R (R Z2877 u117 117) u127 127),(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z725 7),Z7497,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1986 7),Z3333,Z6200⟩,⟨⟨Z1023,(R Z7735 u28 28),Z1023,Z1023⟩,Z2285,Z3727,Z6502⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6768,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u126 Z1536 126),Z2608,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u76 Z576 76),Z6893,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1826,(R u121 Z2963 121),Z5962⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z7536,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,(R u38 Z2041 38),Z3413,Z6276⟩,⟨⟨Z1103,(R Z7759 u28 28),Z1103,Z1103⟩,Z2342,Z3775,(R (R Z6544 u28 28) u99 99)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6818,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z2664 u99 99),(R (R Z5589 u43 43) u107 107)⟩,⟨⟨Z603,Z6988,Z603,Z603⟩,Z1858,Z3119,Z6048⟩,⟨⟨(R u26 Z873 26),(R Z7595 u28 28),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u121 Z2128 121),Z3563,Z6390⟩,⟨⟨Z1129,Z7787,Z1129,Z1129⟩,(R u126 Z2380 126),Z3860,(R Z6602 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),(R Z7831 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2485,Z4929⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6851,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u38 Z1729 38),(R u53 Z2735 53),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u80 Z680 80),(R Z7255 u28 28),(R u80 Z680 80),(R u80 Z680 80)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u126 Z3209 126),Z6148⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7703,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2259,Z3645,Z6448⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6737,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u76 Z1439 76),Z2560,Z5225⟩,⟨⟨Z440,Z6875,Z440,Z440⟩,(R Z1788 u3 3),(R u121 Z2951 121),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z7512 u28 28),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u7 Z1993 7),Z3353,Z6216⟩,⟨⟨Z1051,(R Z7740 u28 28),Z1051,Z1051⟩,(R Z2289 u107 107),Z3735,Z6514⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6793,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1553,Z2613,Z5509⟩,⟨⟨(R u76 Z582 76),Z6897,(R u76 Z582 76),(R u76 Z582 76)⟩,Z1830,(R u126 (R u121 Z2997 121) 126),Z5986⟩,⟨⟨(R u1 Z817 1),(R Z7568 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2077 u102 102) u120 120),Z3422,Z6352⟩,⟨⟨Z1113,(R Z7764 u28 28),Z1113,Z1113⟩,Z2348,Z3783,(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6832 u99 99),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u80 Z1640 80),Z2669,(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R Z620 u5 5),(R Z6996 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1862,(R u126 (R u121 Z3156 121) 126),Z6060⟩,⟨⟨(R u26 Z882 26),Z7603,(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z2157 u58 58),Z3569,Z6400⟩,⟨⟨(R u7 Z1139 7),Z7796,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2393 126),Z3866,Z6622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6704,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1222,Z2497,Z5014⟩,⟨⟨(R u1 Z392 1),Z6855,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1746,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u80 Z693 80),Z7309,(R u80 Z693 80),(R u80 Z693 80)⟩,(R u38 Z1931 38),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6164⟩,⟨⟨(R u20 Z976 20),(R Z7716 u99 99),(R u20 Z976 20),(R u20 Z976 20)⟩,(R (R Z2267 u12 12) u43 43),Z3677,(R Z6468 u99 99)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6747,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2582 u54 54) u58 58),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u76 Z470 76),Z6884,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1818,(R u121 Z2955 121),(R (R Z5825 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),Z7520,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2007 71),Z3373,Z6244⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7744 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2310,Z3752,Z6524⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6802,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u63 (R u27 Z1566 27) 63),Z2629,(R (R Z5542 u43 43) u107 107)⟩,⟨⟨(R u76 Z586 76),Z6904,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1834,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5998⟩,⟨⟨(R u65 Z845 65),Z7586,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2081 u120 120),Z3430,(R Z6362 u28 28)⟩,⟨⟨Z1119,(R Z7769 u99 99),Z1119,Z1119⟩,(R u62 Z2358 62),Z3806,(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6837,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1654,Z2680,(R (R Z5629 u56 56) u120 120)⟩,⟨⟨Z631,Z7084,Z631,Z631⟩,(R Z1866 u99 99),(R u126 Z3197 126),Z6080⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7656,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2167,Z3575,(R Z6410 u28 28)⟩,⟨⟨(R u7 Z1146 7),(R Z7801 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2423 u43 43),Z3875,(R Z6636 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6717,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1234 u84 84) u120 120),(R u57 Z2509 57),Z5030⟩,⟨⟨(R u65 Z415 65),Z6860,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1758,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R (R Z5793 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z719 7),Z7366,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R u38 Z1950 38) u54 54),Z3319,Z6184⟩,⟨⟨(R u20 Z983 20),Z7727,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u76 Z2281 76),Z3703,Z6488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6758,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1497,Z2596,(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z6889,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,Z1822,(R u121 Z2959 121),(R (R Z5854 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z7527 u28 28),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,(R u71 Z2019 71),Z3385,Z6260⟩,⟨⟨Z1079,(R (R Z7752 u28 28) u99 99),Z1079,Z1079⟩,(R Z2320 u61 61),Z3757,(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6808 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1603 u127 127),(R Z2660 u99 99),(R (R (R (R Z5556 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z6961 u28 28),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,Z1838,Z3115,Z6018⟩,⟨⟨(R u65 Z853 65),(R Z7591 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2105 u43 43),Z3517,Z6380⟩,⟨⟨Z1125,(R Z7779 u99 99),Z1125,Z1125⟩,(R u62 (R u38 Z2365 38) 62),Z3835,Z6584⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z6841 u28 28) u99 99),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1672 1),Z2694,(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R Z647 u69 69),(R Z7118 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1870,(R u126 Z3201 126),Z6104⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7692 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2183,Z3615,(R Z6422 u99 99)⟩,⟨⟨(R u71 Z1161 71),Z7812,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2451 u127 127),Z3879,(R Z6652 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6682,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1171 71),(R Z7823 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2477 u16 16) u64 64),Z3884⟩,⟨⟨(R u71 Z366 71),(R Z6847 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1703 65),(R (R Z2715 u84 84) u120 120),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨Z657,Z7206,Z657,Z657⟩,(R (R Z1919 u69 69) u102 102),(R u126 Z3206 126),(R Z6132 u28 28)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7699,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2242,Z3633,Z6440⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6727,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2542 121),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u65 Z428 65),Z6869,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1763 u102 102),(R u57 Z2945 57),(R (R Z5800 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z7499,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u7 Z1987 7),Z3341,Z6204⟩,⟨⟨(R u53 Z1032 53),(R Z7736 u28 28),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u76 Z2286 76),Z3729,(R Z6506 u99 99)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6770,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u126 Z1541 126),Z2610,Z5301⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z6894 u99 99),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,Z1827,(R u121 Z2964 121),Z5966⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z7549 u99 99),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,(R Z2055 u56 56),Z3415,Z6284⟩,⟨⟨Z1105,(R Z7761 u28 28),Z1105,Z1105⟩,Z2344,Z3776,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6829 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z2665 u99 99),Z5592⟩,⟨⟨Z606,(R Z6992 u28 28),Z606,Z606⟩,Z1859,Z3120,Z6052⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7596 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z2136,Z3564,Z6392⟩,⟨⟨(R u7 Z1132 7),Z7788,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2384 126),Z3861,(R Z6604 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,Z7834,Z1182,Z1182⟩,(R u80 Z2487 80),Z4983⟩,⟨⟨(R u71 Z370 71),Z6852,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1736,(R u53 Z2738 53),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨Z683,(R Z7258 u99 99),Z683,Z683⟩,(R (R Z1923 u69 69) u117 117),(R u126 Z3210 126),Z6152⟩,⟨⟨(R u20 Z971 20),(R Z7705 u99 99),(R u20 Z971 20),(R u20 Z971 20)⟩,(R (R Z2264 u12 12) u43 43),Z3647,Z6452⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6738 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2570,Z5241⟩,⟨⟨(R u26 Z459 26),Z6876,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1789 u3 3) u43 43),(R u121 Z2952 121),(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u71 Z742 71),Z7517,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1995 7),Z3355,Z6224⟩,⟨⟨Z1054,(R (R Z7741 u28 28) u99 99),Z1054,Z1054⟩,Z2295,Z3737,Z6516⟩⟩,⟨⟨⟨Z290,Z6794,Z290,Z290⟩,(R u27 Z1554 27),Z2619,Z5515⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z6898,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,Z1831,(R u121 Z3046 121),(R Z5990 u28 28)⟩,⟨⟨(R u1 Z823 1),(R Z7578 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2078 u102 102),Z3424,Z6356⟩,⟨⟨Z1114,(R Z7765 u28 28),Z1114,Z1114⟩,(R u62 Z2351 62),Z3789,(R Z6560 u28 28)⟩⟩,⟨⟨⟨Z334,Z6834,Z334,Z334⟩,(R u80 Z1646 80),(R u20 Z2670 20),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨(R Z621 u5 5),(R Z6997 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1863,(R u126 (R u121 Z3157 121) 126),(R Z6062 u28 28)⟩,⟨⟨Z897,Z7604,Z897,Z897⟩,(R Z2161 u58 58),Z3570,Z6404⟩,⟨⟨(R u7 Z1141 7),(R Z7798 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,Z3868,Z6628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6708,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1230 u84 84) u120 120),(R u80 Z2498 80),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u1 Z396 1),(R Z6856 u99 99),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1752,(R u126 Z2816 126),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨Z703,Z7311,Z703,Z703⟩,(R u38 Z1935 38),(R u126 Z3302 126),Z6168⟩,⟨⟨(R u20 Z977 20),Z7723,(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2268 u12 12),Z3689,Z6472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6752,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2584 u58 58),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u76 Z479 76),Z6885,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1819,(R u121 Z2956 121),(R (R Z5829 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z7522 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2012 71),Z3375,Z6248⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z7746 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z2316 u61 61),Z3753,Z6526⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6803,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R Z1600 u91 91),Z2632,(R (R Z5551 u43 43) u107 107)⟩,⟨⟨(R u76 Z587 76),Z6905,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1835,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6002 u99 99)⟩,⟨⟨(R u65 Z847 65),(R Z7588 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2082 u102 102) u120 120),Z3441,Z6370⟩,⟨⟨Z1121,Z7772,Z1121,Z1121⟩,(R u62 Z2360 62),Z3823,Z6572⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6838,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1659,(R u20 Z2681 20),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨Z632,(R Z7085 u28 28),Z632,Z632⟩,(R Z1867 u99 99),(R u126 Z3198 126),Z6084⟩,⟨⟨(R Z913 u84 84),(R Z7688 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2171,Z3591,(R Z6412 u28 28)⟩,⟨⟨(R u7 Z1148 7),Z7808,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2448 u107 107) u127 127),Z3876,(R Z6644 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6718,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1279 121),(R u57 (R u53 Z2512 53) 57),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z6863 u99 99),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1759 u102 102),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5794 u43 43) u107 107)⟩,⟨⟨(R u7 Z720 7),Z7369,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1977,Z3323,Z6188⟩,⟨⟨(R u20 Z986 20),Z7728,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2282,Z3708,Z6492⟩⟩,⟨⟨⟨Z141,Z6763,Z141,Z141⟩,Z1498,Z2602,(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z6890,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,Z1823,(R u121 Z2960 121),(R (R Z5860 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z7528 u28 28),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,(R u71 Z2023 71),Z3386,Z6264⟩,⟨⟨Z1082,(R (R Z7753 u28 28) u99 99),Z1082,Z1082⟩,Z2325,Z3759,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6809,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1604 u91 91) u127 127),Z2661,Z5559⟩,⟨⟨(R u76 Z592 76),Z6967,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1855,Z3116,Z6022⟩,⟨⟨Z859,(R Z7592 u28 28),Z859,Z859⟩,(R u121 Z2115 121),Z3519,Z6382⟩,⟨⟨Z1126,(R Z7780 u99 99),Z1126,Z1126⟩,(R u62 Z2367 62),Z3854,Z6592⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6843 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u1 Z1674 1),Z2695,(R (R Z5672 u43 43) u107 107)⟩,⟨⟨(R Z649 u69 69),(R Z7134 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1871,(R u126 Z3202 126),Z6124⟩,⟨⟨Z917,(R Z7693 u28 28),Z917,Z917⟩,Z2185,Z3616,(R Z6424 u99 99)⟩,⟨⟨(R u71 Z1163 71),Z7813,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2452 u107 107) u127 127),Z3880,Z6656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18601 ok18601)
