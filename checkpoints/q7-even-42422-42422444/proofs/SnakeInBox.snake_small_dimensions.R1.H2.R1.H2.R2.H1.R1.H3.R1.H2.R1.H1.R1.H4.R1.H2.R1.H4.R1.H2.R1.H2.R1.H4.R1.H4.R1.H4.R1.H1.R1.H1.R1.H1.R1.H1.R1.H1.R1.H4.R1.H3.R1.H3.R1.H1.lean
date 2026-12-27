import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s29555 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 15301640232) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1044931877552914440) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638249700) (lf 8191246178216592326704) (lf 15638249700) (lf 15638249700))) (node (node (lf 1155085) (lf 9060401192) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 16643981364) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034097870) (lf 7453232280287582666764) (lf 15034097870) (lf 15034097870)) (lf 8121147495)) (node (node (lf 14161191059) (lf 1026937269984591883) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 704588) (lf 1466531) (lf 1466531)) (node (lf 6241869909) (lf 8560181044298291658772) (lf 6241869909) (lf 6241869909)) (lf 3285391)) (node (node (lf 86322065875085) (lf 10469572636) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923834398) (lf 1103463281961631756) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15369789603) (lf 7674737335355692335136) (lf 15369789603) (lf 15369789603)) (lf 3309873))) (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 954857684640301100) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 1071965570347876360) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 936859785516154954) (lf 1941613) (lf 1941613))) (node (node (lf 385035) (lf 1026915279751708683) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 125356808634426) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 999900281742016524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775456473)) (node (node (lf 117108525670533) (lf 139646433148939) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577405079) (lf 1026937269984641108) (lf 16577405079) (lf 16577405079)) (node (lf 53332690001999) (lf 936849887629803542) (lf 53332690001999) (lf 53332690001999)) (lf 3162383)) (node (node (lf 8117414157133615890572) (lf 10469687324) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9371810785588751483038) (lf 972854491231649800) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638241445) (lf 7674638258362913259556) (lf 15638241445) (lf 15638241445)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 136350985551916) (lf 15503515811) (lf 15503515811)) (node (lf 59928820162573) (lf 7010429357724455305228) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 8560262136579375169606) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433759) (lf 102260621656075) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 8781587004781436207116) (lf 52232641372183) (lf 52232641372183)) (lf 2105565)) (node (node (lf 14564139157) (lf 15301640203) (lf 14564139157) (lf 14564139157)) (node (lf 2039993) (lf 15435874390) (lf 2039993) (lf 2039993)) (node (lf 53332690018385) (lf 6272640667264605274138) (lf 53332690018385) (lf 53332690018385)) (lf 3162395)) (node (node (lf 10671579287) (lf 4832264232) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 101165136265224) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 7305703377987562766374) (lf 131407277777063) (lf 131407277777063)) (lf 3342667))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 6040502324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 7010456379322219577356) (lf 14966989007) (lf 14966989007)) (lf 2023651)) (node (node (lf 11879456909) (lf 6040387595) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 123151745499208) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769417) (lf 7305649324896429572116) (lf 66526963769417) (lf 66526963769417)) (lf 140203773386943)) (node (node (lf 837756402579759242) (lf 774704902915325980) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 855787295844221082) (lf 126458870415456) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490593) (lf 8191264180520473935898) (lf 141302345490593) (lf 141302345490593)) (lf 3162407)) (node (node (lf 123705863954589) (lf 1116998268757737512) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 101166075904008) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7969930279830390702118) (lf 1908841) (lf 1908841)) (lf 3490135)))) (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 17046683688) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 114361557975048) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040960227) (lf 8191327243009885143088) (lf 16040960227) (lf 16040960227))) (node (node (lf 81000834017446539126980612) (lf 126453166161960) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 954865381221695546) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159329751184) (lf 828755799320117260) (lf 123159329751184) (lf 123159329751184)) (lf 7986798679)) (node (node (lf 12013756563) (lf 14228217940) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703204) (lf 1026943867054456908) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 8560262109091584475156) (lf 6510321741) (lf 6510321741)) (lf 3514795)) (node (node (lf 121506572230797) (lf 1008892084881031196) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405471) (lf 1103490770423824406) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859779) (lf 8191291205416773091360) (lf 1859779) (lf 1859779)) (lf 3473717))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 11543347244) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 1044949469739221000) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941733) (lf 1071971072872398928) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590002182) (lf 4832264203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564368595) (lf 7674701295563557027852) (lf 14564368595) (lf 14564368595)) (lf 9445854497302812360888)) (node (node (lf 10256777031044682629126) (lf 737291) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819161239) (lf 9150593983432754987092) (lf 12819161239) (lf 12819161239)) (node (lf 69825364451415) (lf 8560181045397803286550) (lf 69825364451415) (lf 69825364451415)) (lf 3293455)) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 738671705165299720) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 891813892295540772) (lf 61029942616135) (lf 61029942616135)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 105558217064500) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 7969660049559096819724) (lf 5436465227) (lf 5436465227)) (lf 1007735)) (node (node (lf 1187857) (lf 1116994971229945914) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 123151745384520) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 7674521155976508391444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1941693)) (node (node (lf 118759605059732) (lf 1117019160485757030) (lf 118759605059732) (lf 118759605059732)) (node (lf 11585104751532957909034) (lf 1144050653250650198) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944728738600517712) (lf 828755800259641370) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326235)) (node (node (lf 14966579351) (lf 123151745187880) (lf 14966579351) (lf 14966579351)) (node (lf 7121298999747529801888) (lf 999881586956746760) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 855785095410728998) (lf 131407143526567) (lf 131407143526567)) (lf 3178833))) (node (node (node (lf 79791760605864921497911300) (lf 1008892087498440732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550774955) (lf 139646433148980) (lf 12550774955) (lf 12550774955)) (node (lf 16040714443) (lf 8781343810401557757964) (lf 16040714443) (lf 16040714443)) (lf 1859763)) (node (node (lf 14027202705) (lf 1105992) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681310224) (lf 1117015860944044104) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885013) (lf 7674593213570546450452) (lf 16711885013) (lf 16711885013)) (lf 1148553160883421374)) (node (node (lf 18143888236557) (lf 954848888547082268) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 126459138850916) (lf 12953559227) (lf 12953559227)) (node (lf 123709622460577) (lf 828753601639006240) (lf 123709622460577) (lf 123709622460577)) (lf 3309863)) (node (node (lf 12953329821) (lf 116553870311464) (lf 12953329821) (lf 12953329821)) (node (lf 15369674947) (lf 1044925280483049480) (lf 15369674947) (lf 15369674947)) (node (lf 66527500754985) (lf 8560081977201117233194) (lf 66527500754985) (lf 66527500754985)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1116987273641361452) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 130854232637448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878251) (lf 972881985465417790) (lf 16040878251) (lf 16040878251))) (node (node (lf 6346382602072256233604) (lf 139647037456424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 8412670162993851039802) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107603027) (lf 8191120057635816423436) (lf 6107603027) (lf 6107603027)) (lf 17114783975)) (node (node (lf 46732801187861) (lf 123151745466379) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308723) (lf 1144039658134208588) (lf 12819308723) (lf 12819308723)) (node (lf 6241755165) (lf 7674566193072293806102) (lf 6241755165) (lf 6241755165)) (lf 3227913)) (node (node (lf 121506840682637) (lf 954848888681562140) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200686117039) (lf 134702523793446) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134604257418583777378) (lf 7305658340891777351716) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1008900880974135340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 1044957171689521246) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433745) (lf 6040223755) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 1026926274868248640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832836821) (lf 7969885229540465754124) (lf 14832836821) (lf 14832836821)) (lf 1007707)) (node (node (lf 1302679) (lf 1026943867054456839) (lf 1302679) (lf 1302679)) (node (lf 855785096216887446) (lf 136353669906516) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 140202833862815) (lf 6125039693076896153626) (lf 140202833862815) (lf 140202833862815)) (lf 3227925)) (node (node (lf 6375596059) (lf 139648446742556) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 855765297221763080) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 1044936279626416164) (lf 61029808136231) (lf 61029808136231)) (lf 3227975))) (node (node (node (lf 1351813) (lf 9060024331) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 589876) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 6272568601973985820684) (lf 5302214727) (lf 5302214727)) (lf 1007715)) (node (node (lf 5435957261) (lf 1008911878707740736) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 1008922871206674504) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 7305604288900155785236) (lf 48934106603593) (lf 48934106603593)) (lf 69826438225983)) (node (node (lf 50031738724379) (lf 17046683659) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559979) (lf 1144037459110920282) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944727638820388896) (lf 909828290133966874) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522845)) (node (node (lf 53330676293663) (lf 1008908577555300392) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933327044768) (lf 891797393312530440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 972878685722574886) (lf 131407143297191) (lf 131407143297191)) (lf 3375445))) (node (node (node (lf 106507) (lf 1116978478555529244) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 139646433181748) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 7010483400919983849484) (lf 1712209) (lf 1712209)) (lf 958565)) (node (node (lf 1812111379) (lf 6040420363) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 16643981384) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909840411) (lf 891813891221798932) (lf 52232909840411) (lf 52232909840411)) (lf 17249018081)) (node (node (lf 10478164982626875818004) (lf 837755297698627612) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953559197) (lf 139653412798566) (lf 12953559197) (lf 12953559197)) (node (lf 9445746397716005191840) (lf 7305676353091263610912) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244331)) (node (node (lf 12953329809) (lf 622632) (lf 12953329809) (lf 12953329809)) (node (lf 15302410372) (lf 936839987327189000) (lf 15302410372) (lf 15302410372)) (node (lf 57731139051561) (lf 891813893100847152) (lf 57731139051561) (lf 57731139051561)) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 29139809902627) (lf 94563100852268) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874311) (lf 936857579513495560) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857723248810) (lf 972886383511928902) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 253969) (lf 954857684640038923) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 1008908577555562554) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 7453277316283856453644) (lf 14295916691) (lf 14295916691)) (lf 13872496543863466164312)) (node (node (lf 117108525670547) (lf 1106006) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819308695) (lf 1008922871206690900) (lf 12819308695) (lf 12819308695)) (node (lf 123160135106716) (lf 7674593214670058078230) (lf 123160135106716) (lf 123160135106716)) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 116558702215196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325179) (lf 693631310173929480) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418583777316) (lf 828755800930730020) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3244351))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 123156845821996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263322349706) (lf 6124985642184786214924) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114718439) (lf 8560199086184591867974) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695883) (lf 102259413696523) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 12885606464) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 8560199054298754662412) (lf 52232775721031) (lf 52232775721031)) (lf 893021)) (node (node (lf 14563942551) (lf 15033171979) (lf 14563942551) (lf 14563942551)) (node (lf 1107989974287171734) (lf 15033172054) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1144037465621381278) (lf 7305631313796454940698) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227927)) (node (node (lf 10805829787) (lf 1026915279751708712) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 999880487445102600) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643271) (lf 7969930278730879074340) (lf 128108608643271) (lf 128108608643271)) (lf 3408201))) (node (node (node (lf 319495) (lf 1105931) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 123151745384500) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 6051225687487578062860) (lf 7449731143) (lf 7449731143)) (lf 811059)) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 123151745466440) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 828750302298767380) (lf 66526426882121) (lf 66526426882121)) (lf 14093884496544365527102)) (node (node (lf 102815008792731) (lf 85767947091996) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 16643981402) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490649) (lf 7453376403172240179226) (lf 141302345490649) (lf 141302345490649)) (lf 3277089)) (node (node (lf 10625756950164884652048) (lf 105557948629032) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663171) (lf 936836688792256520) (lf 1663171) (lf 1663171)) (node (lf 8781695141208057757862) (lf 7674737338654227218470) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133))) (node (node (node (lf 1155211) (lf 9060286504) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 15301640244) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 8560027917512914272268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007269)) (node (node (lf 5570224147) (lf 1138764) (lf 5570224147) (lf 5570224147)) (node (lf 105564995944592) (lf 1026937269984591948) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584816600607743361050) (lf 7453376399873705295892) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162371)) (node (node (lf 88521223397525) (lf 102265050841116) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244527) (lf 134700106678280) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 909828290536620064) (lf 1859683) (lf 1859683)) (lf 3506477)) (node (node (lf 8265006124671624773776) (lf 704552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 101166881308680) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 999900284157935664) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1117018059967332392) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 104465953177608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093924) (lf 8560181059691454447664) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217805837) (lf 5771689995) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 17046683700) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751184) (lf 7674593209172499939340) (lf 123159329751184) (lf 123159329751184)) (lf 8121147479)) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 125351037190220) (lf 1466515) (lf 1466515)) (node (lf 6241869901) (lf 7969930269934786052116) (lf 6241869901) (lf 6241869901)) (lf 3318163)) (node (node (lf 103914386186389) (lf 954848888547278876) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732696719070832476190) (lf 666609718919331852) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1892579) (lf 7969885240535582031904) (lf 1892579) (lf 1892579)) (lf 3375413))) (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 94563771973676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 936859778536783880) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693645) (lf 972891881070067792) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 11543085067) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 9371972912422530613306) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486623764) (lf 1044936278015803404) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 141303956185305)) (node (node (lf 954848892909928580) (lf 123151745499147) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259559) (lf 14227816532) (lf 12819259559) (lf 12819259559)) (node (lf 69825498701911) (lf 7674737329858134196246) (lf 69825498701911) (lf 69825498701911)) (lf 3211535)) (node (node (lf 1302559) (lf 1026906483659063324) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 675621309442588680) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 7969786163542802956324) (lf 15906676901) (lf 15906676901)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 102259682132020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 7305577262904345001996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773452495) (lf 8560289158177139441734) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695903) (lf 1026922976333217803) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 8560262104693537964044) (lf 65426780905495) (lf 65426780905495)) (lf 2105533)) (node (node (lf 14564139169) (lf 15301959780) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 1144040757645852758) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 828753601236353050) (lf 53332690018337) (lf 53332690018337)) (lf 3195163)) (node (node (lf 12819095707) (lf 5100699688) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 891795194289242120) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288199) (lf 7674638259462424887334) (lf 135805324288199) (lf 135805324288199)) (lf 3391821))) (node (node (node (lf 40134926016521) (lf 85770967367708) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745468587) (lf 123151745466420) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 7305604284502109274124) (lf 16040730831) (lf 16040730831)) (lf 2023635)) (node (node (lf 14026940557) (lf 123154362794056) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605737) (lf 737352) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691792317210438565960) (lf 7674584206371291693076) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1153061708850118878)) (node (node (lf 837756402512576650) (lf 774704903854850076) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844155546) (lf 136354475212896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709890961617) (lf 8560199061995336056858) (lf 123709890961617) (lf 123709890961617)) (lf 3211559)) (node (node (lf 12953329823) (lf 116553870278696) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 891802890870751240) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 8191291208715307974694) (lf 66527500755045) (lf 66527500755045)) (lf 3178841)))) (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 94562832252972) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 118759604551688) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960203) (lf 891817192172601406) (lf 16040960203) (lf 16040960203))) (node (node (lf 86321394720901) (lf 1105960) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532859376786243596) (lf 102260621803578) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15034097808) (lf 7010528436916257636364) (lf 15034097808) (lf 15034097808)) (lf 17114800375)) (node (node (lf 14161240211) (lf 1144030862041055243) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703188) (lf 15033172044) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 8560289130689348747284) (lf 6510321693) (lf 6510321693)) (lf 3383707)) (node (node (lf 88521223348365) (lf 1026906483658948636) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117051) (lf 1103490771094913056) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859747) (lf 8560226086891635212320) (lf 1859747) (lf 1859747)) (lf 3506485))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 125355869642914) (lf 1144008871808434220) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101532535098593321030) (lf 999917870841004040) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1941677) (lf 999917876880851032) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 5100699659) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 12885491776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 8191210129628363997196) (lf 119311307530389) (lf 119311307530389)) (lf 9445854497302812229816)) (node (node (lf 1252047977422446598) (lf 1138778) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 16577454247) (lf 125358553464916) (lf 16577454247) (lf 16577454247)) (node (lf 105785658228184424664121374) (lf 7969930271034297679894) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326223)) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 747678904554258440) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616103) (lf 936849888569327652) (lf 61029942616103) (lf 61029942616103)) (lf 3547567))) (node (node (node (lf 1155205) (lf 3441023) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 5100863540) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 8191020978444014092300) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 1140957193) (lf 105558217064459) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 125351037075528) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215052822) (lf 6051225691885624573972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1810621)) (node (node (lf 118759605141654) (lf 16644104312) (lf 118759605141654) (lf 118759605141654)) (node (lf 11585104751532957909018) (lf 1026943867054456922) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600517664) (lf 7453250302382673575962) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375389)) (node (node (lf 14966841503) (lf 426024) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 720660604922314760) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 891813892429758502) (lf 127008828350631) (lf 127008828350631)) (lf 3211601))) (node (node (node (lf 9740205152082650513412) (lf 1008892084880637963) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102816082649251) (lf 123151745499188) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 6051252709085342334988) (lf 14966972615) (lf 14966972615)) (lf 1728691)) (node (node (lf 936845490254913676) (lf 589835) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 106114751783085) (lf 1144037459110920264) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 7305676346494193844244) (lf 16711950553) (lf 16711950553)) (lf 17249067257)) (node (node (lf 15944730714125) (lf 85767947190300) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 136354743648356) (lf 12685107373) (lf 12685107373)) (node (lf 141302345375905) (lf 7305658338692754096160) (lf 141302345375905) (lf 141302345375905)) (lf 3326247)) (node (node (lf 15100813469) (lf 6040420392) (lf 15100813469) (lf 15100813469)) (node (lf 15369674885) (lf 792724797103849480) (lf 15369674885) (lf 15369674885)) (node (lf 57731273269289) (lf 909828291207708714) (lf 57731273269289) (lf 57731273269289)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3260783) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 837764094731173932) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 891817184522125320) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040681643) (lf 999903583229689918) (lf 16040681643) (lf 16040681643))) (node (node (lf 702640716170477700) (lf 94561490010123) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460059301) (lf 116560715481146) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 8560054939110678544396) (lf 6107619411) (lf 6107619411)) (lf 2089207)) (node (node (lf 10182836931262867980292) (lf 125351037157387) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416606375) (lf 15435874380) (lf 12416606375) (lf 12416606375)) (node (lf 15101305045) (lf 7674584207470803320854) (lf 15101305045) (lf 15101305045)) (lf 3260681)) (node (node (lf 103914386137229) (lf 954848888949997596) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117023) (lf 101166210834470) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076773038304280612) (lf 7674593222366639472676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 11543429164) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175202411205714526218) (lf 5682263784414951669772) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1648386740299874350) (lf 7674737351848366751806) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695889) (lf 125351036878859) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 12885524544) (lf 1433647) (lf 1433647)) (node (lf 14564368533) (lf 8560181039900245147660) (lf 14564368533) (lf 14564368533)) (lf 1007675)) (node (node (lf 10805764245) (lf 1026943867054456843) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974287270054) (lf 139652204838996) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 139653010940110) (lf 6272613645666841002010) (lf 139653010940110) (lf 139653010940110)) (lf 3293461)) (node (node (lf 4228112407) (lf 837764092583575592) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 891794094777597960) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 1071957877390688292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743))) (node (node (node (lf 1105927) (lf 105562176487435) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 116553870311476) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 7010438364923710062604) (lf 6375989323) (lf 6375989323)) (lf 1007699)) (node (node (lf 2214731785) (lf 1008911876090232843) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 14227767368) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 7674539170375017906196) (lf 66526426882133) (lf 66526426882133)) (lf 14093884496544902529118)) (node (node (lf 85231410240267290920763402) (lf 837755296490520604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 15301640282) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212121) (lf 936849887898239002) (lf 123710025212121) (lf 123710025212121)) (lf 3178785)) (node (node (lf 53328528777233) (lf 1026922976333217832) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602263833815416992) (lf 909811792090447880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 999900283486847014) (lf 135805189808295) (lf 135805189808295)) (lf 3391829))) (node (node (node (lf 221195) (lf 102263909990440) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1035951066443415604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412361) (lf 7305631306099873546252) (lf 53331750412361) (lf 53331750412361)) (lf 958549)) (node (node (lf 3422724115) (lf 125351037075467) (lf 3422724115) (lf 3422724115)) (node (lf 97318457409680) (lf 17046683720) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961290) (lf 936849887495585812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17249018049)) (node (node (lf 10478164982626875817996) (lf 837755298638151708) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 9372063008604333998182) (lf 12684992669) (lf 12684992669)) (node (lf 9445746397716005126304) (lf 828759099197227040) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309867)) (node (node (lf 15100813457) (lf 1008922871206674472) (lf 15100813457) (lf 15100813457)) (node (lf 125358554235012) (lf 972868784883023880) (lf 125358554235012) (lf 125358554235012)) (node (lf 66527500509225) (lf 909828291610361904) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 94563771940908) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 972886377069330440) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857723052202) (lf 999907981276201030) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 385041) (lf 94563771711499) (lf 385041) (lf 385041)) (node (lf 103915728511141) (lf 12482986042) (lf 103915728511141) (lf 103915728511141)) (node (lf 116562394103954) (lf 8560081960708442816524) (lf 116562394103954) (lf 116562394103954)) (lf 1693419988264583272)) (node (node (lf 10537312389) (lf 704523) (lf 10537312389) (lf 10537312389)) (node (lf 16577454265) (lf 1026937269984608340) (lf 16577454265) (lf 16577454265)) (node (lf 1826911) (lf 7305703369191469744150) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 8117414157133615939732) (lf 85767947468828) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200551866527) (lf 720652908340805640) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241507) (lf 8560054952304818077732) (lf 15638241507) (lf 15638241507)) (lf 3277119))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 10847144907794660253702) (lf 125355869110316) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59928820162635) (lf 6272559594774731063308) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911055) (lf 7969930297422576746566) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302663) (lf 102259682131979) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 12885639232) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 8781559983183671934988) (lf 52232775720983) (lf 52232775720983)) (lf 1711434936395595868)) (node (node (lf 14564139159) (lf 1117015861950873696) (lf 14564139159) (lf 14564139159)) (node (lf 1107989973884518550) (lf 1117015860944044118) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1144037465621381278) (lf 7453205266386399789082) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3277079)) (node (node (lf 10805829783) (lf 11543085096) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 1044916484389896200) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643239) (lf 8560226089090658467876) (lf 128108608643239) (lf 128108608643239)) (lf 3457353))) (node (node (node (lf 581639) (lf 85765396856843) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 622644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 6125012663782550487052) (lf 7449862223) (lf 7449862223)) (lf 679987)) (node (node (lf 5436088337) (lf 1144019866924613643) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 704584) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332425) (lf 7010483405318030360596) (lf 53332287332425) (lf 53332287332425)) (lf 140204310388959)) (node (node (lf 102814874558611) (lf 1008892084880736284) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 17046683738) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 7674737332057157451802) (lf 123710025179297) (lf 123710025179297)) (lf 3326241)) (node (node (lf 10625756967207516225552) (lf 105558217064488) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1728707) (lf 972865486348091400) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 7969885243834116915238) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539285))) (node (node (node (lf 1269899) (lf 9328721960) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1117018059967332404) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 6272640659568023879692) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007253)) (node (node (lf 10134659219) (lf 116557292945492) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 14227767372) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 7674737328758622568468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3187075)) (node (node (lf 88521223397517) (lf 864776895462899740) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956091) (lf 16443179016) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 936849888300892192) (lf 6913040483) (lf 6913040483)) (lf 3178801)) (node (node (lf 1335331) (lf 123151745499176) (lf 1335331) (lf 1335331)) (node (lf 47833655337027) (lf 891809487940616200) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 1044936280431722544) (lf 136904835916005) (lf 136904835916005)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 15435874344) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 108863999754248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644907238) (lf 7969930285327948841008) (lf 16644907238) (lf 16644907238))) (node (node (lf 80999653353768227677749252) (lf 123154362794024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 864793388137316410) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027440272) (lf 8560036924712169029644) (lf 14027440272) (lf 14027440272)) (lf 8523800679)) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 737356) (lf 12550824099) (lf 12550824099)) (node (lf 6241869853) (lf 8191291198819703324692) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 121506572230805) (lf 85767678951452) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575611) (lf 792710508485935116) (lf 12953575611) (lf 12953575611)) (node (lf 15504007363) (lf 8560181050895361425440) (lf 15504007363) (lf 15504007363)) (lf 3391797))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 94564040409132) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 972891874627551240) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 999913478834339920) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 105557411659787) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 126456320278586) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879316) (lf 7305766414088694906892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 136904835801273)) (node (node (lf 1237015) (lf 125351037190155) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 8412724220483030745172) (lf 12819259543) (lf 12819259543)) (node (lf 53332690001951) (lf 7969885235038023893014) (lf 53332690001951) (lf 53332690001951)) (lf 3244303)) (node (node (lf 2214846491) (lf 10469720092) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 693635708220506120) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229092) (lf 8560081973902582349860) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 102260621656116) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285802504204) (lf 7453151215494289850380) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140203773452463) (lf 8191327260602071187536) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695919) (lf 12482723851) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 5771984968) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 8781695091172493295628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007229)) (node (node (lf 101165808402580) (lf 15436144742) (lf 101165808402580) (lf 101165808402580)) (node (lf 1531963) (lf 16643981398) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 7453232287984164061210) (lf 53332689952801) (lf 53332689952801)) (lf 3244315)) (node (node (lf 14966579355) (lf 5771788328) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 936831191234035720) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 7969786164642314584102) (lf 128108608413863) (lf 128108608413863)) (lf 3457357))) (node (node (node (lf 9740061023700435124228) (lf 85767678558219) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 125351037157428) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7453178237092054122508) (lf 13893198023) (lf 13893198023)) (lf 2023603)) (node (node (lf 11879587985) (lf 126452897726536) (lf 11879587985) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 139646433181768) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930389) (lf 828753600833699860) (lf 136904298930389) (lf 136904298930389)) (lf 1153061708850118846)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 139653010145376) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890896033) (lf 7305649331493499338784) (lf 123709890896033) (lf 123709890896033)) (lf 3227943)) (node (node (lf 15100813471) (lf 5771952168) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 936838887815544840) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 8560226090190170095654) (lf 57731273498665) (lf 57731273498665)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 94563100688428) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 122058139484168) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040960171) (lf 909831590682116158) (lf 16040960171) (lf 16040960171))) (node (node (lf 95118293082253) (lf 1138728) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1008908577555447866) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 7305676342096147333132) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 7748434236364146507923) (lf 6040502283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 1117015860944044108) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241820749) (lf 6272586621870053474326) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 121506840682645) (lf 10469605404) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575583) (lf 792723702625468452) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 6494001601647080685604) (lf 1876069) (lf 1876069)) (lf 3522869))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 8412670155297269645356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877768) (lf 1044953867785797640) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676909) (lf 1044953873154637912) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 116553870114827) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 954868679756578880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832804051) (lf 7453376395475658784780) (lf 14832804051) (lf 14832804051)) (lf 9187586568371679461560)) (node (node (lf 10256777031044682629126) (lf 136348502523994) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454231) (lf 9371972926716181774420) (lf 16577454231) (lf 16577454231)) (node (lf 105785658223678075989245982) (lf 8560226081394077073430) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178773)) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 792714901499052040) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 972878685588357156) (lf 57731273252903) (lf 57731273252903)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 5771952180) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 8559955859918876213260) (lf 6376005711) (lf 6376005711)) (lf 974931)) (node (node (lf 2214731789) (lf 105558888153099) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 622664) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 6125012668180596998164) (lf 1777753) (lf 1777753)) (lf 1153055660864929980)) (node (node (lf 118759605141652) (lf 16643981323) (lf 118759605141652) (lf 118759605141652)) (node (lf 11585104751532957843482) (lf 15033172058) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600452128) (lf 7453277323980437848090) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440925)) (node (node (lf 1318945) (lf 136347495333928) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 765696601867108360) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941383) (lf 909828290939273254) (lf 135805726941383) (lf 135805726941383)) (lf 3244369))) (node (node (node (lf 9740205152083120300038) (lf 10469212171) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452195) (lf 737332) (lf 11745452195) (lf 11745452195)) (node (lf 16040714439) (lf 6125039685380314759180) (lf 16040714439) (lf 16040714439)) (lf 1108019663920054450)) (node (node (lf 1204243) (lf 1138760) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 15301640264) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 7674611227969055965204) (lf 136354476007636) (lf 136354476007636)) (lf 17249067233)) (node (node (lf 18143888187405) (lf 1008892084880834588) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 139653278580836) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191888) (lf 7674593220167616217120) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162411)) (node (node (lf 123705863938193) (lf 123151745384488) (lf 123705863938193) (lf 123705863938193)) (node (lf 15302557890) (lf 101166210138120) (lf 15302557890) (lf 15302557890)) (node (lf 66527500738633) (lf 936849888971980842) (lf 66527500738633) (lf 66527500738633)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 972881979022753800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15235375275) (lf 909835988728627270) (lf 15235375275) (lf 15235375275))) (node (node (lf 774698310208405636) (lf 94562832187403) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 9371900854828492554298) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 8781415867995595816972) (lf 5839151123) (lf 5839151123)) (lf 2023655)) (node (node (lf 10182981046450943836164) (lf 125353654517846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416606359) (lf 16643981388) (lf 12416606359) (lf 12416606359)) (node (lf 15101304989) (lf 828753600967917590) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 121506572181645) (lf 8265096193911231774748) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 134705745166440) (lf 12819325103) (lf 12819325103)) (node (lf 13134604255219359170596) (lf 7969741127546529169444) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3506491))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1008900880974168108) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 5903624713299868942348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 7969930293024530235454) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302667) (lf 425995) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8412670166292385923136) (lf 3288719403) (lf 3288719403)) (node (lf 14832803989) (lf 8781541968785162420236) (lf 14832803989) (lf 14832803989)) (lf 1007725)) (node (node (lf 14563860629) (lf 1035951068658057312) (lf 14563860629) (lf 14563860629)) (node (lf 1107989974287270038) (lf 125351037190230) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123160269275294) (lf 828750302701420570) (lf 123160269275294) (lf 123160269275294)) (lf 3162391)) (node (node (lf 6375596055) (lf 94562832187432) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 936830091722391560) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214755541699262988326) (lf 7674737337554715590692) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293511))) (node (node (node (lf 73735) (lf 9060401163) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 5771984948) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 7453160222693544607756) (lf 7449731147) (lf 7449731147)) (lf 1007667)) (node (node (lf 3288473609) (lf 1026926274868150283) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1117009263874179144) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 6051252713483388846100) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544902529086)) (node (node (lf 85232590831888008332066826) (lf 85767007567900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 1144039658134208602) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025212113) (lf 999900282681540634) (lf 123710025212113) (lf 123710025212113)) (lf 3211553)) (node (node (lf 53330676293661) (lf 12482723880) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 972862187813158920) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 1044936279760633894) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597))) (node (node (node (lf 352267) (lf 105562176487464) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 15033172020) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 7674566187574735667212) (lf 53331750395977) (lf 53331750395977)) (lf 958517)) (node (node (lf 5570207763) (lf 1105996) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 116554273030220) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961242) (lf 999900282278887444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248821441)) (node (node (lf 10478164980977407000588) (lf 8264979100320919928860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864795044787617948) (lf 139654620758136) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9445746397715736690848) (lf 7305703374689027883040) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391789)) (node (node (lf 15101075617) (lf 14227767336) (lf 15101075617) (lf 15101075617)) (node (lf 125358554235012) (lf 1044926379994693640) (lf 125358554235012) (lf 125358554235012)) (node (lf 13282128667113555558440) (lf 936849889374634032) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1008900880974020652) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 999907975236206600) (lf 57730333745223) (lf 57730333745223)) (node (lf 129757540335786) (lf 1044943977549987910) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647185) (lf 94564040146955) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 1144016568389943354) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 909828289194442764) (lf 1744981) (lf 1744981)) (lf 1693419988264583256)) (node (node (lf 14295474325) (lf 136348502523990) (lf 14295474325) (lf 14295474325)) (node (lf 12416508055) (lf 14227783764) (lf 12416508055) (lf 12416508055)) (node (lf 53332690034775) (lf 7674638250666331865110) (lf 53332690034775) (lf 53332690034775)) (lf 3244301)) (node (node (lf 8117414157133615939724) (lf 1008892084881113116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 891789696731021320) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 828759099465662500) (lf 15369789605) (lf 15369789605)) (lf 3309887))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 9150611975841031946284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 6493920523659648335884) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 8560226107782356140102) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 954865381221548043) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 8191291194421656813580) (lf 48934106488855) (lf 48934106488855)) (lf 2105589)) (node (node (lf 12416458901) (lf 1144037459715145824) (lf 12416458901) (lf 12416458901)) (node (lf 1581241) (lf 15301640278) (lf 1581241) (lf 1581241)) (node (lf 139652943691934) (lf 7453223280784909303834) (lf 139652943691934) (lf 139652943691934)) (lf 3293463)) (node (node (lf 12819112095) (lf 1116987273641295912) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 1071938082556772360) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726957799) (lf 828755801064947750) (lf 135805726957799) (lf 135805726957799)) (lf 3195211))) (node (node (node (lf 1237127) (lf 837755296490422283) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 136347495530548) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 6272586616372495335436) (lf 14027448523) (lf 14027448523)) (lf 111830139851395718072385586)) (node (node (lf 5436219409) (lf 116557292929096) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 136347495612488) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 7305631310497920057364) (lf 66526963769429) (lf 66526963769429)) (lf 140204310388927)) (node (node (lf 6862900449933387776138) (lf 1026906483658653724) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 8486529217773582450784) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490641) (lf 7674755346455666966554) (lf 141302345490641) (lf 141302345490641)) (lf 3195173)) (node (node (lf 10805829789) (lf 105558888153128) (lf 10805829789) (lf 10805829789)) (node (lf 1859779) (lf 747687700647411720) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266164902) (lf 8191246172719034187814) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063))) (node (node (node (lf 1400971) (lf 9060319272) (lf 1400971) (lf 1400971)) (node (lf 59926403964965) (lf 1144039658134208564) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644407632502292496) (lf 828753600296828940) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2023543)) (node (node (lf 10403094675) (lf 116554004594699) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 6040502348) (lf 3959857203) (lf 3959857203)) (node (lf 1810525) (lf 7969885233938512265236) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 103914654638235) (lf 864776896402423836) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823216705567) (lf 134703462531080) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023779) (lf 999900283084193824) (lf 15504023779) (lf 15504023779)) (lf 3211569)) (node (node (lf 2617548835) (lf 737320) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 936845484885409800) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093924) (lf 7674737344151785357360) (lf 136355080093924) (lf 136355080093924)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 16643981352) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 111063023042568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16644907236) (lf 8560226095687728234544) (lf 16644907236) (lf 16644907236))) (node (node (lf 81000833945388945089052676) (lf 123151745089547) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 12482838586) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329751184) (lf 8781397853597086302220) (lf 123159329751184) (lf 123159329751184)) (lf 8523800663)) (node (node (lf 14161207443) (lf 14227767307) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 136347495645260) (lf 12550824083) (lf 12550824083)) (node (lf 6510321749) (lf 8560226080294565445652) (lf 6510321749) (lf 6510321749)) (lf 3449251)) (node (node (lf 103914386186381) (lf 85767947386908) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 1103490770289606676) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 7969930276531855818784) (lf 15504007331) (lf 15504007331)) (lf 3424565))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 1008900880974053420) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 999913472794427400) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 1044949475108126800) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 9060286516) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 136351925076026) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308438262711230484) (lf 7453340366678639755276) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9445854497302812360920)) (node (node (lf 1252017190627065862) (lf 737287) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12013854871) (lf 123159530176596) (lf 12013854871) (lf 12013854871)) (node (lf 69825498701855) (lf 8191246163922941165590) (lf 69825498701855) (lf 69825498701855)) (lf 3260687)) (node (node (lf 2214846487) (lf 8412724189696705167388) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 720657306387382280) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 855785095276511268) (lf 1892455) (lf 1892455)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 12482723892) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 8560262142076933308496) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842271574581133446) (lf 12483387450) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 6040420424) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 7305586274501646270484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1941725)) (node (node (lf 118757994446996) (lf 15435874315) (lf 118757994446996) (lf 118757994446996)) (node (lf 34638576050203) (lf 17046683734) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287299617) (lf 6494019610548032061466) (lf 53332287299617) (lf 53332287299617)) (lf 3277083)) (node (node (lf 12819095703) (lf 6040223784) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 972859988789870600) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 8560081975002093977638) (lf 131407143526599) (lf 131407143526599)) (lf 3490125))) (node (node (node (lf 9740205138888510980100) (lf 85767946993675) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 704564) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 8191048000041778364428) (lf 14966972619) (lf 14966972619)) (lf 1859795)) (node (node (lf 14027071633) (lf 589831) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 15033172040) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272277) (lf 7305658332095684329492) (lf 15101272277) (lf 15101272277)) (lf 1153061708849987774)) (node (node (lf 18143888236565) (lf 85767007666204) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 9372063005305799114848) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345441489) (lf 7674584212968361459744) (lf 141302345441489) (lf 141302345441489)) (lf 3260711)) (node (node (lf 10805813393) (lf 589864) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 972867685371379720) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 8191327237512327004198) (lf 66527500755017) (lf 66527500755017)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 11543150636) (lf 15235080355) (lf 15235080355)) (node (lf 113263053914246) (lf 127555697704968) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040878283) (lf 936853188446388286) (lf 16040878283) (lf 16040878283))) (node (node (lf 95118293049477) (lf 136348502523944) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 12482871354) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 7453250294686092181516) (lf 5839167571) (lf 5839167571)) (lf 2040055)) (node (node (lf 1220629) (lf 123154362794070) (lf 1220629) (lf 1220629)) (node (lf 1387172460461588500) (lf 15301640268) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241820701) (lf 7305631311597431685142) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 103914654638221) (lf 1116978477548535836) (lf 103914654638221) (lf 103914654638221)) (node (lf 17114341567) (lf 101166210785318) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520101) (lf 828753601907441700) (lf 59930162520101) (lf 59930162520101)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 116559775957036) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098593320968) (lf 1044957166320730120) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1957999) (lf 1071975470918910040) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 5771788299) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 105559156686912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916693) (lf 7674737324360576057356) (lf 14295916693) (lf 14295916693)) (lf 1040507)) (node (node (lf 1237139) (lf 139646433181707) (lf 1237139) (lf 1237139)) (node (lf 16577257623) (lf 126458065109076) (lf 16577257623) (lf 16577257623)) (node (lf 140202833862863) (lf 6051252716781923729434) (lf 140202833862863) (lf 140202833862863)) (lf 3195157)) (node (node (lf 4228112411) (lf 136349911810076) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 101165002031112) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365639) (lf 999900283352629284) (lf 61029808365639) (lf 61029808365639)) (lf 3211591))) (node (node (node (lf 1220741) (lf 3539327) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 123151745351732) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 8781316788803793485836) (lf 7449747535) (lf 7449747535)) (lf 974899)) (node (node (lf 3288473613) (lf 105559156588555) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 116554004594760) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 7010456383720266088468) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 1269787) (lf 16644137080) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 1117015860944044122) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738332016672) (lf 891813891624452122) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490077)) (node (node (lf 35736342749213) (lf 864793387331960872) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595480224) (lf 101165404733448) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941351) (lf 936849888703545382) (lf 135805726941351) (lf 135805726941351)) (lf 3342673))) (node (node (node (lf 1138699) (lf 10470121500) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 136347495645236) (lf 12550791339) (lf 12550791339)) (node (lf 16040845519) (lf 828750301761896460) (lf 16040845519) (lf 16040845519)) (lf 991349)) (node (node (lf 1543675923) (lf 116553870311435) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 15435874376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905947) (lf 7305703368091958116372) (lf 52232909905947) (lf 52232909905947)) (lf 17249067201)) (node (node (lf 10477894764999764770828) (lf 10469408796) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 136354877866086) (lf 12953559213) (lf 12953559213)) (node (lf 8302034753247350751392) (lf 828755800662294560) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195179)) (node (node (lf 123708011454621) (lf 125351037075496) (lf 123708011454621) (lf 123708011454621)) (node (lf 14228668548) (lf 891803990382395400) (lf 14228668548) (lf 14228668548)) (node (lf 66527500738601) (lf 999900283755282474) (lf 66527500738601) (lf 66527500738601)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 909835981346619400) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857723248842) (lf 936857586492899398) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 774704907278172292) (lf 94563100622859) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739125925) (lf 12482953274) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 828759097855049740) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 14295408787) (lf 126452897726550) (lf 14295408787) (lf 14295408787)) (node (lf 12819308711) (lf 17046683724) (lf 12819308711) (lf 12819308711)) (node (lf 14832803997) (lf 7305658333195195957270) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 6936696433977169445004) (lf 8412670146501176623132) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325087) (lf 666609712007053320) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418382426148) (lf 8560036937906308562980) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 11543461932) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893198019) (lf 6051198665889813790732) (lf 13893198019) (lf 13893198019)) (node (lf 13503584176538181550126) (lf 7969903275824812474438) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 1138740) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 8191264172823892541452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1007709)) (node (node (lf 12416458903) (lf 15033491552) (lf 12416458903) (lf 12416458903)) (node (lf 1107986675349635222) (lf 737366) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 139653010940062) (lf 7010483408616565243930) (lf 139653010940062) (lf 139653010940062)) (lf 3211543)) (node (node (lf 6375858207) (lf 94563771711528) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 972858889278226440) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 7969885242734605287460) (lf 131407277777123) (lf 131407277777123)) (lf 3342663))) (node (node (node (lf 188423) (lf 123154362793995) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 6040420404) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 7674521151578461880332) (lf 6375989319) (lf 6375989319)) (lf 811091)) (node (node (lf 5435957257) (lf 12885426187) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 6040502344) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 6125039689778361270292) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902398014)) (node (node (lf 85232590957989897410068490) (lf 954848888546983964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 15435874394) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179345) (lf 7453340374375221149722) (lf 123710025179345) (lf 123710025179345)) (lf 3244321)) (node (node (lf 10625612834976808796176) (lf 1116994970222805032) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630403) (lf 891800691847462920) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 1071957877524906022) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473749))) (node (node (node (lf 614411) (lf 105557411561483) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1144037459110920244) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 7674584201973245181964) (lf 53331750363153) (lf 53331750363153)) (lf 2040053)) (node (node (lf 1812127763) (lf 622603) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 1008922871206674508) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357895706) (lf 7305766418486741418004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1157564758855778496)) (node (node (lf 10478164982626875768844) (lf 8412553052910864777244) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564735) (lf 81371712356360) (lf 1564735) (lf 1564735)) (node (lf 9445746396616225063072) (lf 891813892027105312) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3457325)) (node (node (lf 123708011454609) (lf 125351037157416) (lf 123708011454609) (lf 123708011454609)) (node (lf 15302557828) (lf 891806189405683720) (lf 15302557828) (lf 15302557828)) (node (lf 108807751456828358694338600) (lf 972878686393663536) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 11543314476) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 1044943972181000200) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857051963562) (lf 1071965575314260038) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 253963) (lf 1008900880973791243) (lf 253963) (lf 253963)) (node (lf 130304007577765) (lf 123157785346106) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262711230546) (lf 936849886958714892) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1693419988130267224)) (node (node (lf 14295408773) (lf 139647037456470) (lf 14295408773) (lf 14295408773)) (node (lf 16577405095) (lf 1117009263874195540) (lf 16577405095) (lf 16577405095)) (node (lf 69825498701915) (lf 891813891356016662) (lf 69825498701915) (lf 69825498701915)) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 1026906483659030556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 936825693675814920) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 7305703376888051138596) (lf 15906709733) (lf 15906709733)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 9371972904725949218860) (lf 11745419427) (lf 11745419427)) (node (lf 59928551710733) (lf 828743704692031500) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718415) (lf 8191327255104513048646) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695879) (lf 102260353220619) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 125357211287616) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 8560226075896518934540) (lf 47834326425623) (lf 47834326425623)) (lf 2105581)) (node (node (lf 14563942549) (lf 1144037459110920203) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 1144039658134208598) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 8560027925209495666714) (lf 1843297) (lf 1843297)) (lf 3326231)) (node (node (lf 14966595743) (lf 1144008871808172072) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 720658405899026440) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 828759099599880230) (lf 131407277777095) (lf 131407277777095)) (lf 3293515))) (node (node (node (lf 1368199) (lf 85770967253020) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833034) (lf 14227767348) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027448519) (lf 828747003226963980) (lf 14027448519) (lf 14027448519)) (lf 2007267)) (node (node (lf 10805715085) (lf 9060401224) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 139646433149000) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865737) (lf 7674566191972782178324) (lf 66526426865737) (lf 66526426865737)) (lf 140204310257855)) (node (node (lf 711654513434574986) (lf 10469310492) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 855787295844221098) (lf 125359358771296) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025113761) (lf 7969903251635556663322) (lf 123710025113761) (lf 123710025113761)) (lf 3309861)) (node (node (lf 106113677910173) (lf 12885426216) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 792723697592205320) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 8560181054193896308774) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215))) (node (node (node (lf 1663115) (lf 116553870016523) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 15435874356) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 7305658327697637818380) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8523817079)) (node (node (lf 12013707411) (lf 116554273030155) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 123151745466444) (lf 1532083) (lf 1532083)) (node (lf 6510321755) (lf 8191246162823429537812) (lf 6510321755) (lf 6510321755)) (lf 3252619)) (node (node (lf 121506840682651) (lf 1008892084880998428) (lf 121506840682651) (lf 121506840682651)) (node (lf 11732417495893935505438) (lf 666609718516678668) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1876195) (lf 7305766425083811184672) (lf 1876195) (lf 1876195)) (lf 3244337)) (node (node (lf 2885984291) (lf 15033172008) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 972874282441244680) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093924) (lf 7969885249331675054128) (lf 136355080093924) (lf 136355080093924)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p29555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a7d9c2cf05ed3ec60f483d28e03015405480550e013ebe13a82e69f5b0e940eb4fab80ea04b27d4c7ad0e191c1602a80770e0a3e42394c0a90e521fcc40b86d10c693e9e7a481da9de30af47784fa581d23e8a3dec8350f793e8e03e82c9018d1c8602a80a90e4220cc3868069000a3df2296c6d10a593e2e02a8f8a8f6301547d1472581521c84392883310461c343d88fa380ce001c2014fa180be0b2c0634f33835e01cc7994f9f816603141794f9d8aae14e27cdc46f0a793e6601d80889f2f02a439487f3102e18d27cac0b305ed3e0e06a84511f053e46224805507aa3e427c9c0551f23106c2024f8f81521c9479480689f1b15a42444f8b800e019a395c72b01513e2602a81289f0f02bc06082f29f0b3ca43e64f8384ae108478fc0551e3d3e060548727102a1e6c1bf4f7f8e4202a21c1c34707053df611982389ef7072419d4f7980aa091c01f80649eef1d1c0364f7581a6092c15b87689ee70e941744f718a8a11fa77dc1a3015e0304368838107460bda3b4c0551e2e1fcc3b482370022001477d4f1780aa1c5439e8f169edf1b441c04f6d902a1e6a7b5c27505dd1dce3f987729ed3031424447b78f3e1eda7b3c3b305ed3d9602482951ec7081411447238e4602a27b0c0e105dd3d7e79581d69ebb0154065808500ce3d6e794871c9eb303dc093425b868e096a7abc4ff0926147427a4f5583863d4e16683a09ea301d412d4f3d8cde3cf27a7c37b074d3d36424879190761e427a5c05501a6069c0eb81271e931ce43ab4f4781ca0bda38fc7cf0f3e1c7a207c06108be0f5c2074f4590521e92381c7030f9d3d0e34d8f418d76209c41d88388e131c243ec4f3f8916152a79ec67f0d353cee42487e990761fa2414c82b10513ce639480a89e6f1f843fe884c8fa720ec3e94ea18cea0bf4185476d8eda3a8417246d78d0e148c36b4f3585fa0c22422c847108a3b72799c0f702593cc623180c69e4f19d417e8f269e0709743b7c0a91e061dba797c8330ed93cb610085b104791d9641187649e571d5c794c8230e213c8e02c824b1e453c3e02b8126825b015c0548f0f02593c9e1848ec906951e3e423878e9e4b19d41848edb0d351df63b7877d05cd3c8e01e80648e3720d438d4eef9dde0b9a385c70b0dad1bfe05487250dfe1d9411d4f1b906a1dba786c1ef07a51d8602c8f1a8e0b1edc381c0a90e0a1caa37dc7610ed21bec381870d0f6a3c32790c72501513c7e05487210e4a1bec37f870d0f623c3678680689e3b208c3d84f1b840208e278cc3d50982102a78bc0650006049a3bec8350ef93c5603f845d018d3c4e78780a89e231c04054473990461ce2787c73910461c92380c7010e4d1e0638187809e1b001c202473590661cd2785c21f141d3c2602b803f01a63bb6032874781523bb4386473b902a1d1a380c7010e76049a77bcef70ec13c1e0d681269e0b20cc3b04743906a1d0a3d6c8330f593c0e41a87229e030edc1d04eff8ea607620b0c07b02c13bf639d88150ecd3bee09380651df31cd477bc8330e191d563aa872f906a1cba77ac7030ed13bce16680e105e508ce3b480a90e061ca2115c22b003e08ca0b1c07b02c53bc6100823682c7040c0b14eef81521dec776c8330e413bae03083d708253ba6010803504513b9e36a870b908a1c2c41bc8370d753b9603d81629caf19fc72b4ee381860e82764cec90f1d3b86106820f0cd91c26384882e9dbf05440b84edd8cfe3b2a75ecebd0f1d3b6e413878590761e12383c8290e0e1e941d34ed985ba0e9a76bc68908021312767c6bb0a9a3b3c41c4ed58d1e19dc379833f0d553b4e10380368ff3152c339848f0ff21f542504ed18a921f4c767c83b0fed3b360ea83a89d971abc36b47878f0e0ea438387a49d93211c3c14ec786163a3635d8e8d0f0d1a76337869c903f207c32e47d590561f523f3c7e7108e1d2a762c68b0dc93b0e3f687fd0f291f463e88ec1908e1f9a75fc7e71d7b211c4124ebb8fa21f7642387dc9d731d3475bc82b0f0d3ad61b886cc9d670b4c1394eb18a92122e414882b0ff1120624080b309153abe37586a89d5b19cc268848f093d3aae00e803307dd3aa6102829304e53a9e1c583608ad70f7c2b54ea5954a17a44ea4ea39d46309420c8c1a9d47108c614841d18313a86419877a9d3f0dac1b24e9d815e02cc29a4e9b8dde3a661b786cc8847108c20b8c1e9d2f01842074e958f663a4e40a873a882310442e1c5b90b8619b2748c0b9017e00da747c6710b32200e35d88031d1b20ac41e4207840e08243364e8b8d1614ca744c46f018d3a1e080849a9d0b1184741c1bf0a693a0634686ac9cff112423e4e7d815a02ec0fc4e7b8cee1a2c3554e7988c2122273bc3c11ceb039417a4e7381ca39c61e182f69cdf0b3c323456b80fe119421c45658ad6159436645558aba15543664e6b80fe0f64735453780c20f5c20845338a6e030c2994e6d88c214e2735c45d087139a622f840e9ccf1aec1d3883910761e8a732c4f31cc71aec3f38847106d398610582729cbf19bc34d8593104e200641d88009cbb1ac428186271cb70a1c3bbc6bb0eee206c41f4e598202042c0cd4e578d361b5472ac8251ca7211c4224e518216057a727c4d31671393624b8499006d392e27f86b10a3a124c2794e4989aa11d472446998cde1a62724c4010855) (ReplayFast.packedGroup 6 0x39c7da4e9580ae130441d8e95025141be0b68084a0db0ae41d2837ea0d7160c30b4f8185720e947c050698a2a0682833cfa900cd419665d85b11959418e012815ea0c30704081815ca0bf16a431845758aea1b042b7505d859a0bca82dc1b31e1d405e3149016a0b30bcc82bc0c509091dfe07482f28b9b162c3bf45c78b8e173433643e38a2e1b321f0c3e307c219b23b7c075057e0d1c3b750559dee08e2829c5690901414677e8f0ea09f3dcc1f74565832215941e0c3c707821b322b2c18f0aca3da417b504d85420252825c2cd01ca0edc1775049892213ca823c1fd1fbe3de27c9cf930109411607482f6a087039481850418b42181a81fc3bd0d9940f67ad8086a0771f3c23f502f87420db48175039859e0bba81bc2cf05e53f0e02e8fc2a06b0b347a3503385823c82818c3b705ed40be17f8364a05b0ecc16682f687130e24063502b859a072c7db4e8983963a22814c647204f160c30e50258a8e11e2811c62b055d408602883eea01f11bc807501f865a0c94336501d88d6105280dc2b70b5618c2744c2db1d1140662358536a02f15fc30e50158e5e0452795cf2b03b1404e1eb901188d63a5a807c6e11fd9403601d8064a0170bf41a4500983b21d5c39c8126a00f32b42d68cb8a00b00d411750039e0a3bc2800c5bf08293ffe0948efd04793ff606f84849ff7168435286069ff30f5c74b4ff787ae0fba7fac03507e13fce3fe872b0e1a1edc03480070805205e40b81129fe304a439a872c9fdf13040944eff8ffa3bfa7f6c2db0c8d3fae2ab84889fd3009c1144fe784ea02527f2c78105d13f8e370853c9fc311b429b4fdf8e1a3c1411b4fdd85b60aae23680c6854f0aac36482a68547012406f82a3031e02427edc6e10a753f662d083f28cbb1f8432e4fb99e66019a7ccc7351e0d3e4e07b81a50e3a1ce47874f89810a1c7479480649f07038c04a4f7f87ae0fca7bec62b05591db603a827703fe1db23bec2b50ef93dd635d87a907513dce1ee83db0cd93dc602482a501293d760328f339df23c1a73dc6eb1cf53cb63868f278e6a3c3a3bec1ff0efa097278cc83d0ff6152219cc6a50c090cc6198866506711db615a876c9e1301647be46ff80b21bfa385c6af0e15104603084109d4701dc7c1470588a21c1237dc05b0df5395e0d38f0884b701d412d4847889a3dc2421c2b91ee514b622d852c90830b0c799483f80b63cb241dc4531e3120e60388f5c906b1abc72b48338bc23a8a093c1a7024d20ae0308fb89047069c7c4481f834e3dd240dc44b1f2520660388f98902f1acc7934423884a108a034c05500d1019602a806480d70154035406780aa019a036c05500d913ee35884fa89ef1ac427b44f38d6213ca2cac6710b29165e338859682a701cc0a9423780b208da044c0710111097603a825c82ab01cc0aa415780e6055a203c05b080d101602d8404810b01c4042443380ee10ca201c05b0805102e02d840a8813016c204423d80b208f211cc059047108ee02c823a8253015c094412b80ae04aa043c071010d0c3633a830c861719d4185430f8cea0c3a251c6730945129e33984a6894b19cc25244a18ce61282184c6750611098603a8260886b01dc21a469b8cde1a6a369c6af0da50d26359834889f31ac427c44f58d6213d21a7c6b3069d0d36359834c86971acc1a5469f8cde1a7a24fc673093d1b5635786d48db31abc36c425f80ea097a2ccc6710b31164633885908b2719c42c948159056207a407c83b10711f0e41d87c28eeb20ec3ba480b9046202a398c8230e611ff64198f7e8df320cc37c47ab9066203a3d4c7ab0f511e5e3d587968f1b1eac3c647518f561d423fdc7fd0ff51fb63fe87ec8fc31ff43f047d98ffa1f623e3c7fd0f8d1d3e3fe874e9013206c40447c590361f123ddc81b0f75201640d88048dfb211c37e479f8f3e20623e7c79f0f9d1fce3f98816901b1fcc406475f8fe61d7a3f8c8150fe11f9640a87e48eb320543ac4017906a005a3aec8350eb91aee42186ba907b210435d483990721aea410c83f0d75207641e86ba8cbb208432e46fd903a197200bc6fd002d1be637c80169ebf034c02a8f5e9de301647784f0781ee015c7834f358cea3cd27abc6b11ead1b5e35786d69d6701f47594eaf8cee3aba740c6771d013aa603e8ea89cd30184734443980fe10e204bc079012d025603c80948b4b19e42d2424380be090a139c07d04e5398603e8e608d4f19dc35344b78cf612da049c0790125024603c80908d5319dc35446ad8cee1ab2355c6770d55394603d8e5082bf01ec0af415d80f60572209c06108253f5e37686cc8edb1db412e4f5f9ebe0192791c27504511dfe2c480368e231c44411877f1ee5066606a8f22832f066436581969eb30ae406c83a505c93d260d78f591e92075a7acc1af00b23d62742c55f1d093f562d083f0882b018420a4fd38ab63f460df853a9f9f3c5c3cec7f30f390f4636086cb07950f261e886c307911f063cf87c08e8320cc3a0404380e2033c13f80430109049e07781269f9b0abc7e5c0e105ed3f2619e82f69f8f01ec0e28fb69f8b087c72f4fc38376031a1fac03507e93f06101822e9f7f02bc059853c8edf1dbc130479b867a0f32393c46b0bbd02a60548727102a1e6c1c04fbd8a7e076a7ddc72701513ee6074845f018d3ede0748fb588c2)) (q (ReplayFast.packedGroup 6 0x30bc47291a900be38c46e947f991d2237c2fd87f9021e24141ab84cd11b9237e014801907e5217e312914c8ff3217c1ab84cd005200643fc83f30bf6241446ec937128a2464283848f1dae3aec86647f990be0d5c266805d11c623740a2850711be07343fc485fa37601740a281e9231a01848c4885f1c35462605f80bb2311217e20d885f11b946ee05f80bb181a46268c4853aa37300a400c859f07e53a6e3168e9a9c6316b471851558d1e0cfc8aa4c2f80c230bc7218427183930be20d8419185d46de31686cca1ab0184615841b1c7d3706247849e86af3b5434780bd0176017c02e83410d56052c19883370dd639f41d0835721a93646030805f17de36441288dc09b87018402f8417084a2fba6c9c05f17e2364c1288dc2a36b23a426d8936a36709141238bfea363451418451af85ee3812453c0bf0176229a704d0451c1146b68228e009793018402e8c2b179212f460e51ab897a2462453c68b0a75217e42f8111114d46a60308e1aa34f02f405d805f00ba0cc4347833722aa0bfc1d051a5874e468e3d4884e9803091460051a18a2e0fba8cfc0bd015a0bda8cec05f00ba0e6417f833aa337131c75d849ea333017c8cc919b1b26093c5f2519b80be092412a8bf0a333017c6148de5048e36ea8cbcbe1048a2fe28cac24b048e36728c6c341231a464e05f80bb0a6946460308c05049637c28c7c019004e08ba8c6ce25231702fc0568488a313017c02e838f06611ec638987b308361ec2836c1a920d91bee37d8238a30f0dac1b0518583fa460e1628238a30311b420a517f8b06187a8bec3d9087145ee34986e48f7f10cc31887f30f7d055e2788156a2f306b407b8128a2ef015c0da8f3887cf0f9c3365175815a02ac1ec804f006d45c615e823ca2df06cc094516d86e6067483480fd1dc919f63418b370d021a0c5a0864f0c9a1924337916d06ee0e6454b867d0a361b842c1916f22e2188435d88370f2e3b041a484f304b210c430f51718b06193c326906b0c3210c412c84f31d860d2233ec6ed0cfa45c28b9c1e10ae545c631c86e2a2df140c580516d8d0619f43408b410dda18e437250d186d243428b5c05d03ea051a3f3c05f048600b406341738fce05ca8b4c3690d99459e34886e29d331bd474c5165896e458e24b83f0a273193432791388ae714542b950738d260e3c83951618cfe1a62863c507218d3aa62bf90171d52185a8afc7c7100d45762bf82630c31456e41087c5088945660258096a04f01fc03e9026a28319d48a051578d1a455637986a8a2a71bcc27486aaa0ab415403451518d16453e27586aaa29b08742cc50f3a1e6152a8a5c1f5079945263ec849ea28f18bc36a4ccf80f201f415682a70c5a333a8a2c8050f11450e66a8169186d45067468f34a27f209c89ec7851e6944ee24884a0a273128489bc30b226b1e343ed512b803600b411450738dde1b9a2dbc5b70cd934de41088050b21336e2289072999f006c016822e98e3333c8958cdb02d631c2667cccf1a6d44ce17e8ec69eb7147c27a48198076019c7ad8818a26307a41e6512f80f201ec28a81eb03394286850881ca25b42f424f4ccf999e05b4630512b82ce05a4620512985a2082c121512785964472892c04b0129448e325865709890a0e33a8785101e0a0c18751218422084c336511f80ea0ad479c511d8406090a88dcf8306e6024a88cc05903fa1be288bc0e507860bba88ac45507aa16c4205511380ee114c3fe511184ae3752887c2c3036e3c82613c5430a8e309a886c0e1051e0252885c1c306b60572884c0e5220f06f4063510587860bc2881c0e5220306fc06350ff85920bca87ec2c9051a43ee1028272908b21144125067a0ce100a79dcf3b09e943e607380df188d43de01d90f5887a021a0a9c1ad01ee054a7c2cf8508f543ce3fd883ca1e3157c24150ef80fa0b4c06350ed9cd63112875c0ef01ee30ca874c1091dc9439e00b870ea1cb09e41008f50a1c70144870c5a1045d437e02880368b0b161434a866ca1bb0ad40ff827704b9436e22c85a908090fde23283f69e27069c789812aa1b30d6c75950d786ee09641af50d587420d6481750d385420be6070809485e30be405882f08f4b3adc3d2418d879a063436650d1870a0bfc1af50cf9502272c2f78a78a10f0ddc84350cd891e133c25050c7891e431a865c54b21931fec42650c7899e1b5c25087d51095431637986cca18703f40ae4ea985aa3aa21fbc3df08290fb61f6802107ed430602590bf87b20fba85ec7d9107942ee28f84ff0a9542e63e988010b22195c24f50b78a1a110a85ac37b069942ce33385a500a20f6c1f750b184d23a7a852c4d3214a1282857c57f0c2d42b61bb8360a1571f4c29190a98fee1522853c51f09ed42963ec90a3905e1a72850c7d50941427e33f869ca13b0b4c1d050898a16422284dc4dd093d420e1b586cc83db140484141e183da07840635099823a12da0bac11102e9425e269908aa12b09a430c5093906e0bf43c7834ea1233d0434c508f84d20d7a846c2fd069d422e7a0869ca11301cc03881d502e542167ab90850fd5421e0e683cca10b20a434e5083892213e2840c0590f6a3c7477a907f9e42003411c507d80ee11543fe507b80f2037c0635079803a08a283bc04b012541d6026822ea0e70f542109071880a3ea40344fb5837e) (ReplayFast.packedGroup 6 0x130442a8ed69293462c030885306ea0d0c8c648538a36018402e8bd71836309c5e184bb121d107620e841f1851177603088331859157620d84211c8d0d561aa8b8706aa17744a488530aba2e9a5d8c2230b1a0fc25d5d1450b3115762ae84c3083e106c5d88e22974f0d542ee894910a6157403084c3174e10945da8e16974f01845da8e188ec30af43b04891848e411a42cc2dd049636422aec0bd00c21bd442c8891174e15748d64ba780c2467c6fe84251bfd224637a80bd0836107c448855d233e3812448ce091c89216605f80ad00be216420d841f11222e9c2428e44974f01742b0855d237e361a448cde70aba378242cc06100be21646ee855d0aa5216615b824b174e03540308891103e2162448c429112206cc3b448918de21bb44488845111d2e9e030805d1a4a349c212855d1a45216671f85611b05214e4a485dd06aa018401384c310662eb44298553183e41d45f18bb50dea467c5d58bfa90a72eb40308833174e009c4298c25185a112c5c3907517ce2ec402f8bf303fa01745e380530dea15848cf8bdb17fe069c06d82b7048a08dc3b288591e41214e5d6806110662e9c02f805d004e105c5f88bc5185212f483a8be5176a1bd437686f10ac2467c5ec8bfd048a224444780d900a619fc79e88251ca61b4c7658459074a214c76b4845908a3cf25dacb87176304f42bb4bad80c23014605841718112eae122888a97531a2c3534ba7979224625c3c029003212d41f74b79817a02b41794b778a0244ea4a4c9050bb9247e6bd841b1aed24162738903805200641f74875848e36aa2eec5dd126d1c26327830a8ab341d448184a28aa7018402f8ddb1b863762251cdb7084a36d21bac375084a109c72043759c7610a471e43558bba018402f80290032128c6738bb30e1233ec2138d0106aa0fc42d0890319c10d56251806117661c2467d84271a02109467e80d7170e33fc02e8cc700be339c2ee80ad005200642ad85530ab233740d384e71fb246e41f98ce10d9a163401f81fd048e3de438787130eba1d6411181d903b609d40b283a306ea0244621816904f633441aa8cea8e1301842518cff00ba21d48c544a3817e02b4251841b0842107c3848d091a0e3fac685470989461774384918b1209245e1258884920b106c4828d3919c5241602f8ce91207091c44247098946463c20f841b0bba02b402f805d005200643848903199233a4681855b0aa6156466f80d3034e139c7ec91b907e6338c366858d007e07f41238f790e1e1c4c3ae8759044607640ed827502ca0e8c0488375188e05a413d8cd306aa33b2481c05d10eb155c2af81468e133414261c0bf015a121225fcbb7082e2ed2251cbb900ba2e8c5d785dd09462e9c0a18bb7082e12f45da855f121d128e02f8bab177201745d18061005200640e68147099a30042ab84eb09ce2ed4482841907e6166c25f8bbd0b62128c34a85de897f01740e681470aae2ed427389051fb22ea4014801907e6166c06d8419089613ac2668ba3175e009425f84010946126c43a44bf8c5e017c5d5805d17462ddc0298855123a3b5c5d888350dc2247a251c9491206245c25f84c309461c2434c487580be2eac5bc80bd015a16f4336833d06220bdc5d88bad074a091443a4c01a3262ee22eec0bf015a14fc47a85dd180212245da4ebb8f663c747498f21001604a2600c53f06ae3aec47a85dd017e02b46008489181130060a085dd017e02b447a848918492fd66008bf4a31b02f405686070c5a0bca2eec5dd234e05048c651a7a34e17842ee88f5004e46ec20f91bd0d3e20bc3fd854f0a92142c83a91aea3830b0c3b451af817e02f4056805f00ba12246958de11b72069c01f82471ebe0e8c8d7805f1bc201748dfc81f1a5546f68dd841f234e177447a8357017e02b402f80270912378483a8db9048e223a83ac5a120e946ee1ab8ebb11ea02fc05680612379469e2ee918d11ea02fc0568061234e46ec2148141237b122471d51bb86ae3aec03081411c81469e20f84210bba463447a80bf015a05042448e468bbb23d405f80ad234e177421084891a0d46a63c2830e8bbb23d405f80ad00c246a22ecc5dd0cc217628d3c8f5017e02b403091a72353122467d51a791ea107c8c591a706ae181a8d3c05f19d217841ab85a119c6091c447887d0d3e1424758518f8052006433d867907e5463647a80bf015a46342448cf2a31b463409f88f5017e02b48c783571d75465e8cb8429083e38728cbce19084238b28c6c05d231a052a8c7c4891c4546361ab918c9fb300a400c8fd8a31b12cc2765189822a12742764d398b42463a631cc631a7205ac6394c6382da059c631514d90a21ff2838c67f0da53b5e1618f129d77138426a891c9d5f017c0308bef058a0b0c61086e1182523d623a88f49c630d5c2764c2f86f63b725e5c4a909d92e963c283089737087c79a4b9997322e9c5cb816917492e665cc8b9b02d62f2a5ccc16d02ce2e625ddc80111bf088431285988ff321540964357a31a0d5c3fc88df0d4a23a427480bd015a018402f8bbb1b96222c17b9190977702f4056805f0052006420d8bed07e6222c2d082f7232d25160308c050832303a482c061177610645d948e58a0e152a471c015000a41c246fc341234e23763458eae914f07340a247f986860d5c27486f3231a1fe4354868d114e))) (q (q (ReplayFast.packedGroup 6 0x1cc4032842310d2066468b88611bbd21a6030805d1c06346c430cfd901de215624e81148ac3018402f91911b95132625a813d02a6096c42a8427099210942b0806100ba00a400c8b891a4a34a435291a11101215612d84c302a604f4030805d1a461586077919f07463d2a264c25b0986054c09e80d3021e018402f805d028a051c42a84c91bb2348c6ad856107460ecc7a48e328ac301740308d23007a014c2b088598e1a1d1639a81268ac301740308d2300be376406980bd015a3de46da82ef053a09d47c98cae899313340a9813d01a6014c21385610a7e139c275874510c2218c43881ab091e1a0c0ec86990eae209439c87dd024e132242ac0bb20c520b60d380ef01a600f4029870d0e1e1c4c39a87fd0e5e1d64411811503b2127429f85211c611d1626684e709d621844318871091e1a0c26287e12145158647a8868896b04f4087805d028910b62ab8146884721640308d91048e367a1a9c0191fd10a8e05e80ad078a0bba12dc0bb02ca0094030813d04b6057c631425b82ca02b400c809282a7018409e8c0502a6096c5eb89190546130c60c42a38a7e018402e8bc3034e03bc09487390eae02ec01280db03b205940b3815f17a1021e0b680cd010d096e030825b0286306a12dc0290032096c14cc49d07dd096e030805d099a043c05d802504b62e7414c8bd102be05ec0a3429980c2096c5ce80ad0032024c030805d178603bc0d681290e6e1cbc3a1825b173a133408780bf02ca04540aa804517c645f460b84f1183a051c0568f7100c22df405f80bb0322063c36685610a69096e030805d178603bc12d8bd1035a3fc41df425b8082018402e8bc301de02f405d802502be3b940b281150e5a1cc439a871d20b604a46098099034e0d6c0428bd717ee09d413c911717f5054e09e806100ba2f0c602810f123210b460c882d1836108c25d84d909a2307425a888b0aee24dc0a98c1304b621545e8425b80c201745e180ef00be2fbc82d87370e5e0d4c78d82c3015a00641df8b9d0546024414c8be304ea2fdc0fe825a877f01040b5811486a7018402e8bc301de05940c7811500822e720a9c94b077e018402e8bc301de02f405d805306a62f44039815307423abc3708c210e8a113c0c78f1101a22e723a2c341125a21c40a888c882a7018402e8bc301de02b400c834506d602545ce804102d6054c08a87310e890d4e05d802506a5252e030805d178602ec01281b3035a304c5e8835382fa0d4c0ae4937896a01845be810f00321b34481859f22c9222e02e8561028d12d60148019096920b609e8061180a2464216814318322f5c06d805d1786069c29f80532012018409e80ad003205940b68093173910b648c813d021e10b441684eb00c2307c4a585f3111520b649b805d028d10b609e805d123224dc08781470bc201842388c05099a1a9421687bb105a1a7c4a5493780c201745e1855f0ad2307425d8c1a923302fc056848900c2306447dc8f5126d1ef625d84d509b20d5c49d44bf9d2604aa1aacf2b00c905062b4918a827b04f4014801907de12cc1aa8141017e02b402e84bf0836121448c8cc8897f04f400c802907de12cc0a0835500ba12fa219c7bd086522068c68703a33e0f161e2903e8ab31c0c23e41418ab204f41aa80611102050467d80611766109c6808bad0d4a017466381b5089a035c02f8ce700a623ec7908f290c0e16847bc8ce0976b07f411b4bad80be018467382b7058633bc67b83b3233d23ee05f806100ee45f467c41418ab2050409e4881827a215e482918a90ab02ec0128ee510a70db40af4559805200642ac83ee8adf1e3418745598ab204f405f80ad096615bc7c68cd88adf01744534559827a018448184b3175e33c420d8cf2877b00a400c84b107dd04f61de8029003204f425ac51307dd1076341869c827b462c1de83550a3601840138833083a15bc09e885510a6154c1ba84b51c76360c2a28558896b018402e91b5084a348c25a84bb11f5215628d856f027a21548da84b9096a23ea42ac55d00be01740138bb5083637846959075098236e412388808adf04f42ba43bd86aa017c02e8027077a130c419841d10ae2eb422b855d0ade2ffc6128bc717e6037415b84c110aa41d48bb8be71dea07f412282368adf2eb428d8417097215bc487813d176d2eb6030851b00ba306460d8bc30a8212ec2b7890e90af20cc030805d1772154c42b84251a4637f425d8bac90af01841ba85530a3601740138e3b1bfe3494226824b056e41d4251856f027a360c2a288571cad15be09e856e9773017c02e841f083637846958bb91c092f2634d8edb06152ef606a824b056e1ff4096870d000601925dcc4c1175b092c4404ba38976220225fc91917450ef61de84c3083b018420e84bf19fa109467d44bf883e106c681441d80c212fc5d943bd86aa10745d683bd10652ede2a18bd8877b0ef48cf4bad8d8a1b0c364851b017e02f405684890ae20f04822441d883a2e1e261883380c22eb4419841f1293106c71148339c3217762128e168abb01842ae88330bba105c614441d86aa10741e2919e9233130448c441da31e146c366813d0ae210748cf455d883e157220ed18b076625245c38bb5082e0d0c8c6841c976b01745ed8c25178e15145d3c4c1121d2e1e22b805f00ba014c20d841f1b0e37846958e3501a6) (ReplayFast.packedGroup 6 0xefe4408da08777014c42c435780e20d5a1d5c41b084200f4077805f00a635b46c583ab18ea01c40658d391ace0d5e0fe83571ef20fec87343ab875634e46b343ab80be35b401e824706eb07f41ba435783fa091c03880cb1ef21c3439a8f05223204a41fe80a304710d561de825a86a71f4c24f429b893619b212dc13d0122043c02f825b083e106c14d84c30aba37848b5919f1c0a035412582b71a72411c6dc429b8122011414d835309820d0448e435381220a6c1a9825b083e463c09e841b01de0114087805f00ba0d5c0a381cd0a9e1ffc3d4918b0aba37841d588d906aa220470281990e1a1cd482d83a88757017c6f083c31c0a092c4474355817602b40148019234207e21a9c93b174e0d5a14dc0bf015a1224048825b0836107c05f80bb0536130429a8e44853704f412d80910842106c01e841f01de043c02e890f0d3e051c41781cd0ff6153c2a881530a0e142c80a873684b7096c8d5809084b704f4087805d028e0114048813d04b63094225835305360eac0d9835518290eae07780531e1e3c4439b807100021cbc1bf8ba0853702f406e829a86ab011418d80bb004a06b41aa8bd5233a3b921aac25b184a02fc05d81b50a7a43521a9c05f17e602f415b829b9ce62ffa12dc091027a02fc0568489017602b401280190abe30ac26081eb10c6057c5ea816b01262e82022c29b027a01745e080ef04b620cc604809108960d4c0da84c107562fe41aa87370e5e12d44a28b7b005200641f783f1093a12c42cf85a107822f84022811502ca139c73e43ab80ba2f0402f8bed056e03743fc4353896a0a6c048825b18121064419805f17da018402e8c0d0ab623d41ab893b06620ddc1a94355896a0a6c048825b18121064419813d00ba2f04077805f17da018482d8c0302a630342ad88f506ae24ec1a9c845127a1b8436f8c110b6224d42ef8669066d0a6e14d80d301aa032c048841b06a637d464b83551ae50d4e05f80ad090a0184048841b0536032c64f80d306a6247a1bac0ad005200641f8809506fe163413a87330ebe088a1a9c0bd015a006417b81e901250a6e04884210836017c14d84c31b9e389c7bc8d391b550a6e0488421083602fc05680610536465c7138f8d09690a6e38687350e1e024420d813d00ba12d412d88331a4203bc82d8e0f0536156c0a98e24853704f4048841b00ba34840778833231e1cbc01e80bb0052009400c83ef07e20dfc24e84b10b3e327c08a83bf02ca39f46a983bb06e9096e25a80bf015a3e345c34153836a3fba048c29b02a6018412d8091017e02b41a98e1d084e3e3470b4375a2d205721a9c29b00c2096c0a9805f1b96024400c80270282385c06b83530e1a3de48708da886a7096c09e805d00c2347c077809105360d4c2ad8e1b036a3c9a1a9c15304b6018409e809100ba347c14d81411c2e035c02f8dcb00a60d4c70d81b5089a0dd46f88561056e06648a6870c86eb096c0488375017a02b4818437580ba017c198435384b60184048805d0536050470b85e1099a017c28d835711ea24ec1a9837506ee0cc21bac0611be2073470583b711a20eac7a2869e86a7054c030825b01220a6c0a08e1711ea017c48b8dca853704f402e825b021e052212dc09102a602fc056806100ba00a400c825b06a60a6c6ff8d1b084a10a46fe8e0309060fc42af85a11c02108c5d1429b86a6024409e815300c203541ba829b06aa154c12582b71a72411c251437f815a00a400c809307de059442a437586fe035405f80ad00c2017c029877106ea39ac3de84291bbe38e415b81990e1a43c42648e428f7b035405f80ad00c2017c0298ddb1c6e0adc0cc870d21e2132471f4771807a0184261855304960664387875d1a72128c3b88caf084a32c23b8c1fd0052006413f8bb0899306d4889437f80c2017469284250986348a1aac0bf1ff90d4e0a1809085df09fc042429b80c2130c1ba429985360d4a12dc3c3233d063e0c786cc8123054c09e806100be096c6bb8d6b012235d414c8b7905420a746b28247015a00640498061171602fc381887d0a2a120c44284751b010a66030805d1a1e03bc02f8d6b007a00a400c8c7301960bbc1aa871d010a09d41a98d651ef21c3c397829902290d56177806118e6032c02e8d0f01de017c6b5803d1e521cc40328f79022a093c6b2849d1fb23612177c06118e6032c02e8d0f01de017c6b5803d017a02ec056802502ca318c0ae8345099235fc0d982c320b61da439e82470f3a35941bf83a305de09d414683551ae1132601280bb02ba0d1405e80ad00c20ecc8858d711ed60d5602f80611ad6080415e80cb005200647a887711e5201947bc824f1aca3f546c24091827a018402e825b1a1e03bc02f8d6b02a602ec0128199056e1c34797873520b635fc1aa8165012231cc631910b02ba35c41a290e4812304f40a9825b00c20d540b2805f1ad6066438a8781056e092c06a80ad00323ebc048435580c2017468780ef00be35ac0cc870f0e5e00f408a849d1205096e09e8153007a018402f805d0986096c26483550146069c68b8d1b0332092c386870f1e0a1cbc481849d022a004411b435582a604f4069803d00c2017c02e88611bb2348c6fe80ef0332092c15b870d06aa1cd429f88230f7a38ec428882c90c3054c09e80d3007a018402f805d084e23d40ec87571e52)) (q (ReplayFast.packedGroup 6 0x334e0f481a099831e346604cd18c4631da664c4db093d331e2488c769983193c1844cbf85fe0d94610815e997b130462544a7a26e129a658c5230da532be347833f06652efe2478bbe99530ddc76c4c978d5e19fc6134c838fb23702472c52311c931de339912c8b2f1a2c37144438886457c2cb4c2d8d0230b204bc049012d31d60fa857087cf0f941f3456f8ade1aea57bc36905fe0e141b0499582222f024c4c98915ee260c284899495ef142c2888af693131434283850f131131ce024809298c707547ba4c5789ba2f0689c8bc09837044489c8c1a90c719944314c2d8bc61a6a615c78b0f1a1f6435d8653094930a61cc86930dcd2476088891d0949309e33a908a984b0bfc2c24c238a4643ca610c2ff072e0d7a60fce9f06be30760e1815e9007200c2c94c1b97621a7260cc6870a521c2a245c54b09161a625cec36f1739305e3758936921f1a0c4874c1585a6304e0e183a098031fa48544bf189ba2fc434f4bff80623b925fec6770de21b325fdc2dd07592fde0ee80c697c70e645f14bf1904e1f4c84d4bef8dda459a5f2c11117a12f8e34986e897b73b248054bd98d662f5e33a913297ab0dec79e8ebd20152f467508edb1e792df634885de90972df44254bc789a6137c56d4bc5866a2f0e0e0810302bd2f0634e891f904e1e143e9891e977f44d42504b798d5e2de2384c80f103a209c75b87090d352ee608889ac976f42f42524bb3872e0cd2567c4d709c22b3a5d8d1a9104d2eb624881ed0fa2127a5d4c51f10892e9e028822e974717bc7e24b87891e2e1a3facec10fe92e86010822e973f0bb41584b9d8cee43125c5d08d1d923cd25c4c37b152d239636b90c911c92e1e088868321492df64148f3c96f726bc0888b3096f3203c4138f3c96e7015c7894add8d5e203c4139160930f0b2417b494b904e1a624a2ceb9061d24f60ea8170927704440ea8cd8926f1a2c373493583aa2b0a496c4db09ba133c56e491f8942247632d830a92331acc84949179e821a7a487c4d721151efe22a87be920b14548b6476f835e1dba3d8c0d70f610ba606e82e89207016488748fb81a6076247ac1b51d290e0e15f838291c7116482f470581ae1c1209ec62b027923663648ea882af06c40ab48d1859a4422464c04120dd223e27f90a6908f036c423484381b2210a296c1b70a5920fe160883e9077016c41d4839807620e241ac66f10690ffe02883fe85df0714177488b838a057a043c041010d2216315915c91030d0c8a9487d8a0e4332438c0e3223521a6071904c824f015c093486386d23a9a381c6ef0e05218631490ae90b307141d540918b76024242bc6eb175121563758ec490670b44730482d89fe142447847c78c52250445a88f700e201dc31080750c56228c11082890ef21f1c22147f98b62154a3dec07300ea42323b8c46f05aa031a3aec22105111d162fd86a9062e175a399c2ff06651cb634386d28e4b0e2c3724703871e45ea37dc031003a08ba36fc7250002003c83345638afe18a42d2456181aa154a2aec2771eb1154e47186fa8a9f08048b844c98dda1b9a261c5010a1e14344c344b58a2612da258c6890d061a1c5b944a381d203942ba44238d2a15f42ea43bb80760eea1ffc28d0b420ff6102822c87f7141476f43bf8cda3dcc2c38036877b16fc8c042978b4201441168293052e0a8c24043bb81963e221d5c10b1dc90bbe2338538827b09a415440bf83d20dc437783cc8123198432f86671dc2014e1658242808b188c2c840298b62460a00cc01900a6024402e8029083e106c2618d2a805301745e3841709862f1200cc05d00a601140488905003200a40a18bbe805302fc0568489083601740a18d10803324140298045012204f41d5918f01a6108420d803d00ba02fc056805f005200642418d191a5a0fbc1f886a5096216342d088811a26347412381fd1ef21c3c38d875d05de088c7f38c568757014c02e8905231623ec5e242ef82da0bba1bac70d00c90d5e0bd809286a71404248849e84b71404248835283331b4c72a869c80a7096c4828091027a011412d819906ea23ec0a180ef00a600a400c83570082215c5ec816d07de127408a87450e590d5e261835686ff155c29a435782862f645cf835717fa0ef48c7801921a61c0a1abc1a71846114403b805f17e203bc02980d906ad0dd605f802908710a8e2b182a286af0adc7884355834e036409642a38ace1b320ccc19910ae096a0ccc0910842106c09e803d04b601140a1805f231e24141aa83ab01a60d5c0cc8de50d4a0a8c03288811a72364a151c41b00be03bc05f80bb0e1a1cd40a985351bc50666069841b231e014c0cc82a306ea1a941bf8f79077d0dfe01e80ef0e1e1cbc1bf43758842106c01e80ef23320dd46dd42a380a6066420d918f084202b469c8f711c0e0a741514199834e034c077819904960adc3868f290e6a3c14411840107fe41fa1abc41b08420d5c1dd8d39197d0eee0b680d3007a014c00c8027024e1cdc38d8f2301090d5e0698421083600f4077805f00a60fec1dd8de506ae36ea1fdc0d3083602fc05d805f190631dc1238f790e1a1cd478281531046416c65e8401195214ec8c286e119810eee35280d30836463c01e80ef02da0eec1fd80650e1e1cbc8c443fb9102364a1ddc6a501a6106c8c7803d01de014c1ab83bb0332) (ReplayFast.packedGroup 6 0x43260738f3087f70fec75cceb91d41431627384b4a17b0f2c857c2cf220542b61c98391018d31d62738c749aef0da46bb50ab83aa142c2a54b9f811a2e7a854c6191066177a853d05b05e5379e2838de6a05f04bc19b4d8b8cc61994086402386da01ec03e80b5016e40bc0114a599b162962663c501198d42963a1870ea147173c336509b86e207bc8344119860a0462487c509121d425e24c8ee48233145c7268119006d16062c082250b49424e0de8196980737241238c02968700dc0ad8d86896312c45a150918a463c62845c11d03d6139c2b8819710b212da842c2fd20bd2a7635886b315392a668428a990a062a32842c4ff0a122a2a83fc64f1d9541e63688da6a0eb01ec03e8364a0df1b0c0d0503f86f62b3a5ffcbff04e514e603f903e85df14e417781cb06c1418e12c90b4a0bf0dec1a5505b85920b3c30c4fc58afe16940288fc4a09b070c7725047806241e281fc3d9006d2b763378adca06303bc09443e587ca10e276dc57f1db51e1e1bb8787061140566058df704963742804c2d704853ff61bd83a89c23384471586d11c5d04667ad811906da3fc60ad810d0272066a7f7c6951f2619b27f5c03d00cd2fe65fc8be1232a363a7f4c2e305093f9e10d8f349fb30cdc083866c9fab02c405783a09f8b15fc30e8f630b493e4e1808f929eeb012c7c14bf99eea2fe276dcedb0c313e4e181803690f3006443c4f8985b2090a0ccc67f03312ef602c8bbc9e9b142423a8550869b0dec7658f4d06993dd6128824517d93dae6078dfb049637527adc5171c9a00dc08c84b69ea306840cf81dd1dc93d2e09881469e9319ac19949198cea246279dc1eb0ae93cde1bd834897f336fc8ca8bf88dbf016c36f46d986f60d247a686d89e572bcc23a8b169e4714545fe4f1381fe04043364bf783ce2fda76fc1bd07413b1e7638dbf049e2fe276ed13f1e793b6e315857f1db318741ec8ed788d210e2768c2010edd30662818c18920b0784063808d1209341e34d8f3d1a0d2d0e3408b429d932a5c554852910953b1e126825717d93b1652d847514a13af633c857f0c5609a430c861d08d210e41f28ebc9097212c8384ebd84d20dcc17f8d2d0b0a3fb41af438984d243421c3c38707113ac631585151d313abe53384d914a13aa65a384d915e53a9e24885011be12eae5d583089d2b19fc747c683168d34861108d209cfb09fc1dd4e618a0638ea2f6c5ed0bde279a72acb230a062bea6f8cdf1106d1b4e343852909263cec369439b86da0e6c0ac83609c9f145c25b490f8cde243a68ecd1d0b2533de2948cf69c8f3cdc2634e43892233de41388250fd2394c67b84f49c8338cc7ab4dff89ae37fa23dc0dd08f50a1e12c82869c7f44d42524e3d9be21e0a71dc687092614a479d8eca9c732d342808b2693f727b428189fa9c6f1bac49b8e050a69383e28b8e0e9c6b14745a34e33829e066a718d0cb1d95383e44086631c17047427484b69c130d043554dc38a0e370a703c4db06a53816375885508de24da701c4670a690aae03082aa9c030f8420a4dff8d0642123a2c57d0e8937f634886e49be33b0427a4de789b642ac7564de588ea136c6f1ced106a5378628d8ddf86ee305a6eec3410d51376e1a086ac9bb306f40a54dc389fe2c8a6ddc031006a126a6dcc0b30a7536de40788490da536d640788490db136865948c018096067a59dc683212d218e279886309f12ca60cd819f01be025258cc01f006a0fba56ac64d18ed2b462488f5a959f0b8c1d3402380f6008c6c3492d95a224b45678ad495d30c141af4ad195a2393c5744ad196322ca426c8ad0963f13fc6004ae995d2134459d4ad5963e135456a4d9f8a46147c59b4d938cde203a526c4d7149930067ab851d180129c623384690b2d218e0a7886294d3364c538851d14d1364e291851f14c136464e585f314a1245e33789169b17142427f8a569b0f0d841b1807d0609218e28d886291d301ec03e8362860f00644744305860a0c1c01b4d8580f601e40cf4d838b0208526c0c2c3112135fe33a8ec690c7218c6b84d7787160f326bac35f1ae718443364755822a1d540ec4d718dde0e2c3734d6d88ea2b8a6b5c5fb0d59334e08e8cd28dab469436a4ceb870a33aa6b3c21b06111cb6294872c9acb14a483845db8bb6175c6adc46d1d2d34e617f839906c134b617f839906bd331e3588cc69a571e8c1d64d298a461522693c2211d1d349613f830e8b2f1bac2cb4d23829e2bda690cf3d1a3f397c41386591749347632791b09a371fb468cc62310791d3633a874d0ea23adc35d8655061524f6285893c969f124c2794b0d8a1213fc5814b07960e140c27f8b0c960f2d3c2848b069a2f1a542c3866c9a27088410f89bc9a2314a428f8b3a94b329642818a6a9a0b199c3318d04997f0bfc65f80fd06c9343e337908a9a1711d42a44b4b9612140c5a54d078d021a0c5a14d058482177a680c66f212133fe334835e99fb1a7410b8bb09463287426c8a3099f70bfc1ca835e99f333e4284850b1315256e288895a99f32c2428889a6877f1a541df496d99f22964288896c99f31424285896699ef3b740a790ac99df19dc17f8ced8d1e19b2675c33d0e6533a633a880e8e0f1c1c34d4ce79d624582671c2ff06cd2eb62808bac99c345244034cdf83120aba66ec5010a1a2c0a66cc4cd18ed)))) (q (q (q (ReplayFast.packedGroup 6 0x92c90bc41b0ff14156000800d20a91c8603b84490e41238e2b58c448ef71da4618463398820ca461842e987aa3114003800f05760374225805b0e561e7c31886330b4e16c461c82e90bf346ec625447ba25230ea174c0dd05761b4462082d7172e44747c78251186d07463bd81d108f60ba20e8c1d108f7095c5cb41d18b52106415d844b03a210143da87f311c5074615d85a90832112c0e884090f6a1fcc31841d1857616a422581d1102218c20e8c00f057603743bd82e70b521064225805b16fe2e0c40585f50bf21894471879f0f561cac3e4847b08fe14240e8852509ae43ca3bdc2bb0ef61eac4715215987e484e09d8b97083e3122908cf73006d0d461a883731d6516f614e8f748b6f16f42db520f86e602340d04d6f959e1e946b34ab58a8a35ba515c6250c4628aa548cab506f62a42906c0d303ad3e2e2368f110ba200d420a4f6b81de34aa763cf8b1035206606588189b1b013c0914beb81ae10948024be9a252449c1574be18026100a124c2491b6237541238c0e84932fa4127824917c12fa66c7825517d92f7e0f2857097bb3b1c7b5425397d2094c6c68bdd17d2094c6c68bde84a72fa4129825504922faa5eec24d17b9482e31382889bbb1a3c6ee520986820cc28cbc035232d45fe28a8fd69dcf19fc773514380f201f435f86c3055d41d61b49074a04f18ac813502980fe01f48bf4d2f8cca19a42ea4c638a16318a66ad0290c35333e17b8cce9997450c6654c6b98d634bc0b58cd49b1b093c12b82551b19481e24984f4a40b0bfc83a520380fa01ec17f8e9e98db05ac6365201a3e600bc00d83f0a3ff05a40ec51fd86d20d8a8eec6910b0647728fdc2f7054d2ec62f7821f17623cf28fcc6b923b717bc8ed51f78a16141c4cb49758a1214444ba51f58afe00cc1348f811dae405a8f9c07d00fe405a8f8c26906d604f48f7c2af01c2024a88bc37b222e3ff27f6c4691fd947b609c8334a07720045d2cba50cb2165268ec6231a394016033903b0e2d0fce028900507e547ae32c83089e833ea48b24c2d9e8230b285cc625217147a607282b0a3cf03840d050bd8c56160c30c4e05843e3b726bbc38b1c0a305c42a83690dde42f46bb51e58b0618e430c51e38cf60dcc1f150b9844234724a5d0b91295478633683230bbd477e1328e9ea3bb18e42ea4ff5803e3fd28edc21f1a39476631c8702a3af18b42d247458dd61d1442a50af88de42ba6e3c6390b2d365e237846720d50efe7c983be97eb19e40c7862d22492fa66cb8bf517d1365e6cb824b048e36926cbcd9704a2371a8eac05501aa0ad47dd51d38d8e1b240ce4d218cfe18946904ecb8a3e41c2723c6871c8e3b2a8e8c16d008203340428627010d1d5607781a70ea9473e0248f829e930a441784b6f8fba13124e6cf49139a2dba8e6c07d05aa43227a4c16d16dd316e0b6816718b537ee161823a9a6b198c7a447f988b21fe266bccd71b6237ec1228dd499af335c12982491b7d335e6ce824d1b1d33362b680e70ae12e2655c8b89168d31be61c8ccd02d2335a5b7cc6f02ce317a4e6c16b1a6917965b785e5140d26f650189cd044226f253dc21b043a29ea5b7cb6f1402178c5024b6f8bd217bc5b445e596d617945b751cb8be22daa8dac03f2369472612b806ca38f00fc03351c584860c7c77051c3807602128dfc0f702a909b631e826d0c3146f61b8819ca243448413951bb88ce45f2684c41f084234228dcd1211d6546d61288064a36312f427151af8076019a8d6c0af018612128d5c4e7067a05328d1c01d2345469e03a807318b946962ce91968edb30f461b876d1875468e01983f09f4f069c7d38f0ea34315f42fd85a4a33b003c00a8f08a3330b3c7ca8e6ea04b105c812454988b6113c2a4515f8c52457a68fc45b0c6d347668f864b1a39347e68f869a978304442878bc087eb0144118c3f50461465e0288230a32b142c8795193886218bc12c861aa323119c21c518f871a0f228c6c33d03d20f228c5c0510a71377e28d8ddf075143c626990f1213d46262788d428ac30adc2b04191837205720c7c191031d3c060de8f00a30706040af4f8f80aa3e3a8b8c5c50a6d45b6189831f1c0145ae03e82d1018d459622883d50805458607881a502a923ee2a181ab11f5457e2bf8618a22f445c3d1515d89d239ea3dcc7d30f71454e7509135a26a21f28a8c0d500d1453e2838dc0a29b160c7c05149889634aa62bc50718ad44de8d18ffca267123c26290950fbd44b6284880e892b03bc24a84c6a237186412c908ca2330db41b050998a2e426288bc7910695443e0a88f5686970bf41a546fd8d660bf437e510997da16c4602510389820a0a878c827212b1f4c6e0508f86d6423a833cf8104d233fa7c0c62b21293c462e88f8885d30aec1744383835e0e0a6bbc6ef1aed382e28b8e0a827b0dac09e48c9819a232249bc6eb126d16063168580953b1abc54e4efb8d1e1bc41a0914e9d770b1c77d4d2b80ae3c420c6c371031934960d48f808acb038c2b2482380ae3aea3a2c68d0e891ec60d3903085071ec420d8e931046004c00190668503349435a8281050634aa692c80f103a1e8c75b8d250759439617682eb018d4386281881c926f1a2c37182db126d191634886450dc93afe34d8ebf09e943560888ea0a1a7143475650cd8dda4542865c04f07dd) (ReplayFast.packedGroup 6 0x68c095873f0f6e10242058063001e004c69582c724e539c65cb80af0182095c61f8c3d063a0c5c61886df1ce230d2203c0c1048617047888c43189a04c461884070982312c0e581bf0dbe30d2203c0c1026230c462682430b4e068c095873f1d261edc3898b97084201ac0038406a44b30dc12a825121c731348718c3ca2db1fc43d949dd88b211544ee4ebb9d7630f2204c4c10811208e36f8c4d172e034c62080c31702395c61b8251187a30fc8718c4f1046310c2e2916ca1c702bc06085c1206e0bdc894902386de408a411c1a3058e116441184c11896071461990eb16e701cc695482390462dcc03a8f59801e30ec20585a72251395e36f8c4d0edb080c87146df972e034c6208e57189e1db47ac8255186e449c93c85a71886108436f8c4b038a30cc783873f1d261edc3898067000e206c2028c4708a243b27accb9701a6068c0618f59186e00fc7ae806518661c340e28735189604ac260901b9ff2310a7acce57189e2e5c0698c4124f2310c21086df00da312c38681c50e6a48923b6ce57189e2e5c0698c410346030c0608c3d05720e9412b8fcf1e2e1b3c3ce878120da3d641a282751066191c61d85d1068e310c3b68c330dbe07146254e57972e034c62081a31cae406c61981c518961b4493d8fcf187949f68da8c36a4f72e5c069901b186607146258c41017602d45c0927b04aa30dc61f82030dbe449c18f83131886172c336810b21bd49ee6208c4b01a6068c78b879d1d753f3e06983a504ae3f3c1c052798182174488e46df81a6068c05780c10842130422b86df05720afc61e8c3b24ab0a34179501b9cae2e5c80d8c4308b23f7280dce57172e3f7422a8c4507be030c74b4fdd81ee01cc0d187009caf2e5c04d82c1058e0aec61d8c41187a071c0e18c31186632f461b803f04aa3d7265ec39721f918d60309201018e43bc15982d7059a30ec61c8c3d04023f7411c876b0f3e406a293c2c5049e111c235845f08ca18d46258c47188a109c06b87210a4e11fa013c20b1876080c61b802d004e49542e88e57197a310a92ac20b1876080c61b8035005a009c8c08c43098212f46258c4908de3a2437081cb24aa3f4c4f080eaa4ef17448c05275a40249bc939d227188149be15c82c724dd49c615a82c124df30f462780e908c63e82936c4bd1e1e31240d3814318693f267e48c3ea4d7449c91b8c36a4d3002c7874fdda40216b42d58c431fba313a933c3a503b549960d980571ffe3c840968765002208f27ffc00b001a3ffa931c2d7243630e2930c2b3059630e4100925f847a3bf48bc525d834e497272bcb970ba2310c2e08c4d019200fc210825500d21c3438a8e570f0230f4173c2b504ee0b9a72bc0e9188e395c225844f188617446274e5781ca30d40748c4701921cd43d685a700ea496c621881b0026395c05182bf18820ca47878c309caf015472b87fd24bb30c40d483291881496e0598ff8a4ab03a4623925901922e5c92a8c3901624974621925b048549760728c35172e069c03a805501d2311c064841b050613048e38c4b0e1a3ca43fe923d058231048078c4ea4b700d40598414a4b311242259257988a0fdc6215255857a224206ec1ab186a03745cb4fe383963f8a929c35b10b22e0489486950646172c3364015802600540948efd047149463d987b51d263bd40948011047112fe25f87b2a49f0ca47838c30a49b30d44ec80550192053418e833d063230e462082c303521ff44488075186e492e61d9249851a0bc2923c41b083e311c2ab8c48a483312c92084b91dee3122922c345248705940ae5241989648543d689d90192100c0078007187e019c18e83191e5230e44818c40a47f06a415c87fca47b01d415f8f2093b33bdc4ec8fa5826e30fa77bc13b187d08ee77b823a9f3b0adc15e8c3d1f4a30ea4f0c4630dc23e724eec8e3188527662238b81172e053418e8321062a0c6461c8c4113ba27641278c47189a112c2278c43189e16fc70049dd972e02742238c49170205341908315063231044ec8c4708961094621806d1c021c342d3923e93b330d4624923d01d230f45cb814d074a0c7419e83411872092c4f089dd09b2276291ec13100ba31245c08b97029a0c741908315187248f462183e11cd148fe7828dfaa47b02740538447083e114422c8c45189e01fc06382d5059e30ec61e8201049648ee11b92399dee01b291bc247246b30fc18e8c38a1bf3dcc86f521180be2e048da8065186e00e41019210a45f0c746184bb5865230e206ec811187a0374128803f00d21c34782922f18720adc5da522f902230f406e8251007e01a438b87cf0e2a1e0438687ad245e169c9188c4f08de11a46258c4522ca130425c8c31246704e46245231987a094406e82bb22520b9c13b8c3aa45f111c06e8f91188a11a462782e985d211fa916d0f9172e2044128803f223d48ae1d98c3e997b3a2465e511f81ae01a2408c41b172d1f2690d8c3901ba1eac3e488111e3a1fcc22c805b083611fc17485a72252447461d82d7223e31040d99229986217e618e8c3e85d3106c22c881b1f2210241748c450a4a17e2913c317187d48967838c32a44701643958f090f82005421a5221834606ac625921f88c20dfa1bac23b0dfe3c140008374a43b092c5cb521ba4322e5a014c5b108b23c743b28405002a00a290cc0dd058a)) (q (ReplayFast.packedGroup 6 0x5560dc8c4708c2312c22e8c4509e2027439d87f102aa14ac0e98139186914b688a916d0a59174e62785d3020630cc0398157035e17e461c80590c6e3ce43f980331ae6312c6c385b10826310a6c3c6d102ae347a6b9c637006640746218c3f0bf230e42d88059020630cc0398157035e3c847948f1d2426068c5cb463788b2115492b45d3989e17e461c8059020600cc2e986610d2218dc2278459188e39a462146378b4e313c61981af06ee01cc0ab8033003a00940188f390fe618dc3688c4b1ae6119c6cb861f0d9218ac6c382729ae7003c29e45d3820e04145c085830cd9172e2e585d30cd9172662380e9187a2e5c21091c882af3b1c6278f011886055c05380ed0056003c5c083031e92169c2e086390c7617246268107186214f4625815311ea1cfc62287b70c26102461d84191ae6311a7a4c157056600c41214f31a0d618ac7a4838504e53b1e1638ec718813c060ab927302ae00cc1639277189d3b1e91381568e9323d461845c98b92428a0abcc390586310478082c5189e055c7f18c4a82af30e415e8c3b058a313c3098c4505863104763835b18660d1405380ed006613c40ab87490f8210d41ea8d5b18853b1e61c82b7187a003c01582b31e022e5c1618c41004a234461a80c71d8e311c15e8c3b058a313c053809b006600c45c08eb305da427418186e10dba18e46258107230230c48818c429e03009461c8ec7188e0af461d82b7187a0b0c62082c5189e026c15980ed001e2e042378c4b1e623d7c78083a1060630d41d183b30c2215147ec832d1f4e30c27afc2c5189e11a4622846d18860f542378c4b057a30ec1618c41014e03b41a2835b186613c40ab87490f8210d2798c2c50c7e313a763c2c5189e003c2318f9c9ae749c415e8c388dbb1b746b94ebb836e0c646204e73836a06ac6188e719f4a30d23cfc035082518ce0da81b70c65149e2d582c5049e08e43b587cf0f3e149a72bc62f03f600d42d385870d2a09042eb8c39058a08f45cb8f050e1a39a462381b91ef230dc2d08ff49a0b0c046828d16997b0b1426085b124bd2ed602b8059176a30c21c0c6cf186a069c06480ab187a0b6400780eb187e0c5c620926f074a3f3c1c08c4d0f3217047948bfba23a49f25f0c1a701da000c87592431ebd2e0e0d98f2900ae06e491e8c3b0e1a1eb400580130ffa0b0c61c8b972252169c2e8881b188511ee0d9805703722dfc5c1870d1e521eb439a8f0f0016004c5b98c4f1f16310c225881b247a169c23d4b8383722e047b980670836109c6218c4d0b8a104a5bfc1b300ae06e40008007000600fc7878c370e7e1ce489387b70b4e206c62185d1189e2dce22782c71e41274602c8c3b00ea1c343fe8c3f139f31040d98c31035226ce09b8c3492a7092c8a84841859e3cc2411c0d300cd1dbe3178c3f1ce6441416490bc8dbf1dac78287b70e1a1014003806a8abb15740db81ab188230d491590348abb106c0dc845900b60b0403a8fbb0ffa1cac749870d0f6e157436f85b11872449c61b803f00d249ac61884c10ea32f840a946df80ea0b0422c805b03721cac3db87fd0e1a106c763455d80b606e439587b70ffa1c3420d85a71d8d0976160825c880f169c2038c3905960bdc179836f17d218b42ff833f187d101e2d3844b0372016c00785b1189e11bc1678e6f201e1b3c62084071f46031c61d807b04021dbc61944078586017461881b3233e0e8c1c087991eda1ce49348fba850701d413b8eee84fb3bd42a741e58b7e14da007c00f03ca310a0dcc0d7172d068e03380070809003e0078c39034630c40e38c41058646b462381bb186a036c5cb841b089606e414185b104fa313a141c553048e093c61b8c3f1ff6313213ec1a31862003c61c81c70392030c06085a70b5a191c6268c170c0906e68d68c47034630c40dd8c350392312c2a28c490aea105c25c8ad8834746b4623844b001e30e40d181b9186a036c13e84c11896072c0e28c41186643ac1618b7284fb46b462381b9186a112c06d81bd85062e5a0dcd1ad188e112c0078c39037206fc0de8b971866312c62080d709822102106c4571886116c2298c4f188a0f7c1de41e581863fe2095c70d00d902ee06a8b9680c703548da400f8bf2003a013c5c50485003e6188b97004e30d40de8c41037e312c0dc8c33001e018c2038c4f1e0e116c163873d1fba1e7406a8eba80c730d40de8c41037230cc00780c3018202ec05a8b7f17060834101820b186e30ec1b3834703ca2fdc0f189d112a6273c28581770ea21d3c35d87a704fa26cc5fd82a6804f2e5c00780d300c6313c2038203041630dc61d803f00ca1c3438a87350f02009c62086df0aba438a013c1a30386009c875812880c72e5c06981a313ba018c0008003007e34ac61b82bb0582395c61e8cbd1875018e00780d30346018c032800b1e59018e02a800f0346034c7ae8eed18660b1c0e18c40801f068c0608b97001e44748948c37244a30ec1289237189e01d41608c3d186230fc0958317208a208c6238c3524b2035c0dc90eb1a55003e7388c4d172e01540d185a70b8217146278c4308b2003c61881c7038207240dd8c411866312c61a82c70da201cc0698f96801f39c462685c1189e17146218459172e003c62581cb037e018a095cb97187e094461e83c30766018e4118c34801f310c2608c4f0b4e) (ReplayFast.packedGroup 6 0x30ec6228467018e3efc30a8b7c8707074c61c8059189616dc621800f018a0e0c03a80771876311416a8c4f0a7a18542d88b7d128d0e0e0148383186108ce119854e83a7016462581d305a230ec03a8157059630f405d80291862015c16b8c4103661ff43a980c5001e172461a83a503663ef429a45c983a600a461880c500b2312c2db8c430b9212f4624855b1d0517260e982cb187a02ec0148c3105ae31040d982d1187601d40ab85c883a7074c5cb4701989e183c69541d3805230c402c8c4b021a055c07681d30e0206cc93946ff88de1b847e9432b88ce3a0a0e9c059189600cc03b919118890436012802b001e03240dc80c708c2311a02cc0591872074c16b8029186206d42db8c430982014c619810b0212055c0768b81021a04b403a80771876311430a832b0cd90436018810c83a7016461c803103a602ec61e82cb021b04342d3824283a731040e985b7188603b40148c31036a13040298c330212055c096860f189e0cd434986d11241074e2db8c4301da00a461881530e7e1edc39c8059187206d4260805702ae074c096923d1eb1074e0298c3302162e0405d8c3d059647142d3810c80b31bfc61e85b71886074c62785b100b200a461881b50982055c076810d1ffe04b202cc5b7188600a461880ed059230ec02c81528e2349946208c3f07663d1a0e9c6ff187a00a461881b50b6e310c260815701da0b3c0e987108dff00a461881b50b6e310c260815701da02ec37f8c4f0e23183c09646ff817600a461881b50b6e310c26081570c6f16c490e840a8c1f01d403b8c3b0ba7184c62245c981da04b2205d081233a102a029c0530b92313c0148c31035a01cc2db8c4302ae03b4012802b001e0b3c0e985d3018e03a48a48c468ba717246278029186206b403985b71886015c0ab844708d211bc231872b188a312c62387b707aa1304408840280a7014c61e45c7a01e312a029c5d30176014c61c85c70b6e310c0148c31004a00ac00784470896031c87c8b97103e30d22e9c0bb0b92313c2db8c43001e03142e384571896190429e45c98ba630f405d85c88ba7174c06285b71886014c61c85b1005230c400782c9187608049308cbd097a17246258c4903720dfc62345d5800a3bb22e4c5b70b92310a2e9c5b7188611640298c390b6200a461881ad00e6055c0768d2b021b16dc6218029186203b4012802b001e03240dc80c7188e118422e8c4b11ea3112029c031021a174c05d80531879174e2e385b7188600a461880250056003c223845908ae112c6278c4b188e0b648648fb7018e2e5c1c08fbe821b489c014814f1b1604340dc80bb188e30f4165904506060cd45cb83c301a630d2086c10d189a17042db8c43189e172622c85c7805230c403981ad070703b40ab8d2a821b31040a785b7188600a461880250056003c2f0810d05b2074c1c184470896031c79985c8870700a42db814f0bc2043416c81d30b4e30c40d680731886015c0ab80ed004a00ac0078f390e561ff47dd879d0f6e1c347498153189611bc06385c9083210141ea8c4507061b3c29e4383870614b2086cd8b1a5e1754333810c8b870d6c61d45b78b6e11ac62580291862111c0da845f188e06e4076815708ca311403b8d2a8b6f00cc74b424da2e231320aac069000a08da082c24f20aa1bfa02ccefd0a9d00a60198029189e01642e981550052313c1678c3d05b230e490e82db188202ec0ab8c3f172e484c09b806d0e2230d202cc1550052313c16c8c3905aa30ec1678c3d05b631040818c33020e04145c085a70b6e313412687f28053171c0aa8103186601cc083810502ae2e040148c3d05920b2c61d8c390c1e1d8c31b85a70ec22e5c1278c4d00b2170c62140599872016422c872301a61dbc61a46378c1e05540148c3d059630e402c81031866171c03981570c6e1c8c61f8b9701a626ca307c103186605540148c3d059a31041648c3b068e0b2c61c820102ae1fc2014d235243a02ec3078c4b08b600a2307c60f08b218d68098c428c1f02ec014c5c700b2040c619807302ae3c840aa80c500663a5c62192150051171e0aa80c50162040c6198107020a055c01980250056026405281b1034a06bc6258c3518823a2446882d7189e2e5c61e8c390496171c62187f92432491c2448c468b8f003c5c08635082231320aac1550a57310418c8c3e886b093c03641558bf230e402c8103186601cc0ab81af02aa074c295844708da11bc234872b1886312c62287c109e20f5421a452b82aa074c0818c33035e17e461c8073020e04140ab800f170214ac2d385c70b6e310c62686db0fe630ec30786131896311422b84f124451fce0ab8201068e1d843b187f19e36098236dc24f172d183e30886db0cd914ae01981550fe2074c0818c330bf230e408281070a5601640078b810db619b4308860e8db71b6c29e47f182aa074c0818c3300e6055c0d785f9187201640198105020e14ac39587c118961fc462284f1086a0f542e947f198660164309860f9da230ea295c52b1896115c2e9d181188514ae5c09181188614ac2288c448a5b184c61d452b8c8e183c36d866c83a70094015800f019206e40638463188d05560818c33035e17e461c815701da0094015800f189e174c06481b9018e311c22f846108ba310c6258c450b621b44278852d097231240aa88131a3d))) (q (q (ReplayFast.packedGroup 6 0x3c1628383018e055c29b8c4308b20dfa1c1c2c524022e5c00780c5088e06f41bf8c43105611ac2328c471896311421387210a4e06c40db82011866310461d835b21fa07f461b437f8842154a0decb97037a00521aad201172e003c01582cf188e031c0dc842708da11a46218c451f221edc38b837f0702336c01f8c37224e0d5461c4381972e093c12a8c39224e30da1bfc00f240200ac6238b9708d231142368c431f221edc38b846f1896109c0dc83551872173c0338b97004a2e04001803f186e080c86f83270e910d5621a8b9686a30edc61a43478626437a197cfdb18810b2661e8c37053f0b2492a428385763c820aec2f304ea09720aac15d186504366218c39056e016c0dc84472436313c234846f188a312c03b8811021a3ce43fe8ef50e1a05545cb410d835606d461a8c31021a2e5c8b287b70e2e01b206ec2dd189e11bc625805b0372111c101820b186e30ec15a80dd0505009e3cf802684fb003c13e8fa08533497461e80bb004a003c9138c41074a0a7c14c8c3f063a0c7c1898c3124222f84796429f988230ec03d8c3319c60d1c4394299a4ba02ec012834505fe41b43cc879d1e523c5c908832f186109f6074823b988e083661f81db863a0c5c18f8313186211ec6204141849602ec794806c827730c40d9877a803304ec5cb81db187a31342318c3f0032083461c824b056e02ec13e85a70282312435286070b4230dc0fe82391e0a1c348da4141989a169c09d8b9703b630f42318c3f0032083461c824b056e02ec0a0823b00d909f66268c3f06821812106c0b10b82191c18e8381186104ee2318c4d001e09f40ed8c3d056e313414c8c3f003230d405d8463053e312435284890c0a155c2d385bf1896310c10681ab0816130409d8c30853f31340ed8c3d05322e5c00c8c350176118c0a0806d0e261d6405d8463001e122443d88790a7e031c16d8c410352499a14cc463001e079490e8c388033118c00780e7172e0064125827d9872079616c85c10fcd006614c8c4901ce02ec231801903ca30ec3868f2f200630e416c827c8533039c2318f8c83cb2e5c231806d0283107c0f28c4280332e5c0738463001e01f416a91cd1f86018400c8c311886050462484bd00da3ea48b285d284fb003c02f85c122d6447461d90dd186d09861eb83bc83b7118c074848483a731041d18f6e837b034c738410d897248ca00ad201017630f40dc8c47001e055c4158c4301a630d46188015097a31240a18c3e802b30c490080bb187a06e4623800f02ae20ac6218421013a026404d810d18963edc02f8c390db616b400a9251080904366189201017630f40dc8c47001e055c4158c430842027404c84bf021a102402f85ad1871055e5cb80bb187a027416782cb0592313c61c8c3b0b56093c3b081571886108436f41578372103c623410d801e03240dc8c47240202ec61e8841189e20ac0638c4308ba015c1ea8c4480b3043402c8c3a821b0b5c22a862f0862082c0868c3d1e6244a2086c20b00fa0b5c03b802505ba02ec086911d06522ed461887fd035a30cc88590d906a204b631582b0821b0b5c02f87ad00ee169c2e28c4300b60f543fe8405065230c441d81a7189630d44088fb5188d016622a87ab00b2169c318405985ae1cd47978025001e090c0fd8261068a3b949278c3280af108486d40538356444a015c0e9108100a661a8b97005600a461e809d014e017c61c80bd015a111c5c08891186e0bcc14c829f0aaa121a015d201001e00ac1678fb68053017c014402b986a2e5c61e802b013a0294223800f018e207c61c805318820e941c080570a7e155c7d381db0c8e000c3ab85d10b823ca46218d091045015e223800f0a75014e223800f0dc214ec092842c80570b64014c81f1871009601985b718860094223845108723112012c053186600a4618815701da0094015800f00b2312c1bf827d037a313c307846f018e015c62390f91f8e30d41aa8c3c80af015c0968c3480af16dc62181d3187220440158025037a313c02c8c4b215e30f41c18b970ac2169c0148c3102ae015c1bf827d021a183c7f981b3201e31021c1c1bd189e074c61c805918960094015812d186a42bc5cb824b187904b613e81bd189e183c02c8c4b021a0dfc0148c3102ae03b40d3812c837b0164625827d021a0dfc0298c330b6e310c0148c31004a0e0c61e8fc7188e17240de8c348b9309f402c8c4b070630f41bf80291862074c61c810d02ae16dc62185b10e210e0e2db8c4303a630e42d88059189609f4086837f005230c40ab80250056487420581a7186a3ed45cb9219188d09f61bf81d3187216dc62180291862055c13e8383189e16c49328c41059a0b4c61e8c3b243a498c3b08c470ed61edc88a90ec84fb0dfc0e98c390b6e310c0148c3101da026405d8c3d059e0b240948c4f18761cf42d8827c87070dfc0148c3102ae03b416d82d5188230ec0d98faa86ff016462585b7188600a4618800f097a31241c181b9021a311c062837e870716dc6218029186212f462481d31872016462580ed004a00ac1c181a7036630d4620855b0dfe2e5c1958c4f188a16c41ea85c91f6a311c40d87b31d2649b461f45c98ab603147414383805230c40ab80ed0e020e0c0148c3102ae03b469585b71886074c61c85b10c5e016462580250056003c03a8077128e) (ReplayFast.packedGroup 6 0xadc12580bb0ff2116431b841f09823124625805d8aae39e202bc015000e30e415b8b97049602ec02a8057189e16c422c894700b317547844057804e311c00a800718720adc5cb824b017600642d684211d4631143098c3b24721d82013c3f9002a001c61c82b7172e092c05d800f2432043420d844b189e154c2d38027187601f416a80c700ba30c402c885100ad01660d98c41036a171a02bc0551eed009e0038c3904022e5c20d8015000e30e415b824b017648ea003c01501762e5c00382d905a2313c61d8027188e01a4621841b03a2016402b8c4c80d3001c0629171002a009c6238b97189a095c21389e680b300fc12880690e2a1e0417340578eda30da013d057000f017c00a80bb172e01540078b81000e311c78a8c4500ee015c621802708a20f5412b8251189a006461b8c3f189e447418b831d06260c7c15d85a70b763104618866d03663c8478e84051076107c6258c49248e1a945e54057800e311c02f800f08be48040634027800e311c02f800f004e312c23080c708c22e5c244924710f5009e0038c47002a2e5c0138421083e00646248c4f00ae06ac0da8c35027230c202bc2bb08a201dc05d8b9700aa3c8478e8057107648a202bc2bb01762e5c02a907d0e1a169c5fd402788a201dc0038c4700be005405d8b97004e313400c8c4f0576015c78f8f8f0b4e00fc88e8c3680af2e5c0db8c4100b204aa013c015172e003c90080c708c6313c2d482bb1ce63a8a003c007172e3134213801504ae279a003c015172e009c621844b00ae169c2e08c4f057602440038251186e1f24318400781762e5c0de8039000e00fc40d8c370f6a168410187811f5e08b2048c44b172e106c05d870d0e2e1eb43e782e880af009c621801505ba2e5c007911d186e00fc12881bd0e2a1e04918824301ba1f9a013c5c5004d005661e8015189a024402b8c390b8a3baa02bc0a9188e30f40488061001e057402b844f0892313c62282cf00fe031a02bc1e5034630ec15e8075172e02a462381b9187a015c02a823283cb30fc61e902d139d05760d18c3b04020af45cb8c3f0152311c0dc8c3d01220154062844708d611b46258c4f02ba3aec0da8c3082bb01d479c877302b9068e5cb81a3048e0b220d1c0a9188e06e461e809100c2015c0078c3f03ca3e8c0d1844708d611942368c371896311462781fd00ee46141628ef504aa3c220f2cc3f0152311c0dc8c3d0122018402b8015189a2e5c02a800f187601d415e87610eca3bd411181e5018e111c2358f391896095675d91771861079603f81e51111088e61d807503722e5c02a82cf059a313c62089cf16e507962dc85bf0c3d068e14f8c3c815302a461e4091812202a612a8484812309546218057001e311c0d18c45012230ec03e8fa31f4230e413e805d18622e5c05487050586088a054c1a7036602a2048cc4300ae2e5c62381a3188a3e443da8ef50122153c61c409184b2068c12a8015189a003c04881e50c3d068e6218c4708962e5c0dc825500aa003c03f8fa11872068c13e8c3b05ee3ecc61f82cd189e31044e7923d0eca20fa13ec00f233e3e8a0d1c255001e01fc7d08c391886015c0d18c4f0a5a112c5cb81b900aa30fc1d98c41139e083691e87650a9d068e2258b97083606e402b8055058a08341238c37187e0f0c1d98c35188206a414f8c3b13a248f478e81a284ab03147e44223a4563102106cb970372485a0e9c20d172d06f620d911e81530d44620405781523ecc6278057187216c462185a71dd502a602b8c390b4e02a481b82f3189e03142d881578a6e310a054c01500ae30e41758157188e09d42d38c4d172e1814300858d0152310c2d8841b080e313c05e8c37051a48ac60b8e6f08d2405a05ec24703fa00fc88f82230ebe1c52054c0150b4e015c61c8157188e003c1fb80bd08d602a42368c4e8153312c622844900ee06e41d18b9700aa0b149158c410da206dc05440bd80c202f406341578b4e003c00c8c4f0b62310c22f882b017b00bc20a40578b4e005462682cb224e44a402b8c47208a0bcc1b782af0c5a180202bc5a7002a31348948c3b00ae313c7758c43172e15742038c4a80af0b2c81b82f706de18ac5f44015972e480400a85a70702015c61c827d224e06f461b803f1dd6310c2d48421189e01a4234846f0e1a311462587ad22ca30fc260922e80af0054900800f0b5616b46278c43059e0aaa00acc3f00ae005405e8f66802b2e5c02f8c39049e017400a8c41058604ea02bd201172e00945c08057049e095461c8c37187e080c18f834680af0d5462792010bc2003c1de8057187217641c18fa3018e30ec0ab82cd00ea1d846208765202627744818c4a80af0ef41aa8c4f240217840078fa1088e10346218d2f0812311c22e846124ea31146258b9707aa015c3d98f6d00ee108416586331e3e034c00a8c350652074c7a34409a40200945c081b9081230dc101869521bd1036223802508d611942068c4b188a10b401c82411d2110b603b8b9705964804007882b188e109c0dc80551702447c38a87171e5220343e785f5108e11fc2c68c350a820fb462484a90b9604e461881b516e60c8c62043bda4022e5c1de8c3904fa449c61b81bd08123bac621440b9dc2090a204cb97084200fc2238cdb00d2311438684670f5a312c2049228877b0d546279201172e)) (q (ReplayFast.packedGroup 6 0x2c1209dc21f02760c3a0dcc4dd1a0106ce1ad8858835f00c400e822c834718ac134836b055d057657b90d1070a040c894833a82af04c417f8bb282ab194472f414186e6066a09dd1450b2904de28985768257214c1af410d80fe119c8804015802a326c63c82771925041635f86c9079503ae582862316a503765a68d9f16b502ee1b483cc815b071470140a785fe43a2052c6630cd60cd2030cf890c31017e02f806081470f543df4091892633da034c4cd2131016631582690c39015e1b6867b07c500fe35886731d4d00a633486610665009e16d9106804b03f48c1401981b20a0a00ac0151bd209ec6d2401584fe09e46cd400f8d8241ba003c1c32125001632384690c39000e070828f21fd0006001800f187249cc00380e9188e003c61c8005002a30c45cb8001014e028c06482c716fe313c032870d17063c9a007cc3f002a30c45cb80070192006461b803f00020b0c62082bd18760014012800f1eba30cc1ad8ee4803300041618c41056e30f41d982bd249500160008b97000a30e415b82c3057a091c61e8c41187630dc61f83b324910016000800701562e5c007922718820ae4937823b1879000e61e80010572310415b8002800300040028c43014a00546188007019202cc5cb80191872009c2278449189e31141ef87690db640046264027802a30c40038b97188e43e40748c35103e30f200cc0051886029400a8c31000e03245cb8019186e009c62390f901d230d461e825101223c5c14c90eb0f02082c0148f11189d00a60038027188e03a461e90f9186a0014621845b1086312c9298c40804f0014621844d089e312c62785d12031006600380b1000a310c10182430ba227746274005802a30c4003844b08b2115c62390f9189e00a4625400180b20004001d227187100060018005186e07f47ef8000800b000c00380c9003230f402b83a300023f9438a40018006001c0648b9700ca009c000800480af006461e800300b20054618800701622e5c0078069000a06b40da81a71866312c61a90f9004e1c3478280571886486462786e107423bc42e14057800e000c05980ad0156009402883d7006e07ec02b8238804f001c00a8c31034e30d487c81b5189603245cb806d102218d2002c019187a000c00a8c31000e03240598b9700aa1ff47908eed177a1c343b2800500da08e4200802680d30054618800701922e5c04f87688033000c00a8c31000e03245cb80e5186a069c3b44003802a30c400380c9172e015412586db048e30f46268c3701d203946238c35034e00643fe870d00d2000c6954069800e03240598b9700ce106c80d4059802a30c462081b3000e03240568b97004a016461c806900ea01dc0058c3b188a082c8c58c3701ba311c07480ba81bb009403a8c3b041601dc6228007015a462c61b800b002a30c40d980c9172e074c05dc091187902a62ad832a81233c3c77c91b480d3005461881b3000e03245cb80550ffa3c843a9873900d2005461881b3000e03245cb8055004a003c62390f901d230d461e8f07074a34946199245241901a600a8c3103662e5c02a800701921ff438680b3015a02ac0128b8108e2074c61e80eb187e0c4c18f8061186e00fc128922d1f1e310c213824c80c3080c86f4059802a30c462081b3000e03240598b9700aa4704448824f049630dc6268c3d01d2311c00c87fd1e4234ac386876500060044033823d0836009e2d38156803301d41ff8c3a802b48d40138c3d002a310c012800f13b2001c06480b3172e015411a824b056e01642d88019189e311c075841b03e6079c09b806d02821c347829241046e14ec00686e10d263c846208733035e055202cc027187a0adc5cb824b002a310c4ec8007019248542a940278a56001c00a8c4313b203245cb85f918720b0c4488c37004e169c2d68c4d007316843004027800e03245cb82c3112230dc0728c35035203a4623841b00aa041462683ff041a30ea00acef713b2001c06480b3172e2e0400a8c4721f203a461a814d187a0c7418c8321062a30e46208e0104960adc0d485a706e9005662489d9000e03240598b97170210940138c4f002a30f40728c35029a076c18c8321062a30e46208e01058606a42d385bf020a3132013c027002a30f2013cb97189210940128007019202cc05680ab170203940a68321062a493470083e10e1a395c01b803900cd0056238800705ba3e940754007804e310c003801508d639cc62540578b4e14da00ac0272035001e0138c4307ae009c6218e97004e310c2328c4500ee104c2d38057002a001c61c82b7172e092c05d805500b1015e0138c4300ae313c22a88e280af015c6258015000e30e415b80bb172e092c4ec813b1882009c621806124023a2202bc015000e30e415b80bb172e092c4ec813b1882009c6218061001e113422d8453188e313c62282db1e29009e01380a513b2015a013c0071872009c6238019172e005412582b700d202ec2a9841f1892488461a8139186206d47428c4a80d3001c61c8027188e006400a82b7172e092c05d8374803316c42d68019189d015e0138c47002a001c61c82b7172e092c05d800f186230fc02b85a700d2313c00c846308420dfc22b8c4b0052157c048832f049637ec3b38f051d261c348b7800312a5024625e8143189101a65cb8015000e30e46188027188e) (q (ReplayFast.packedGroup 6 0x2f2e1838d7687730c1c1dc4233860e08ca086c30702192ef618390de976f0c1c8c5402b860e00aa5dac3071fdd2ba61838ae897670c1c8724bab860e42ba2adc3070ab52e7e1838bf682330c1c08c4539860e14e21c3c307070d2e5e1838f5a97070c1c7c94905860e2412182c30706092e0618390ee96ff0c1c83d41e1860e07825bec3071f692de61838e8896e70c1c81540c7860e031a01bc307006d2d0e1838e4c95230dac5484b3b8532279a572c3991a5a183442a4adf8b9a3e0256bcae307c714741f14ad1984e2942548c2691a5929de3118acc94df189450f464d8ad6177a1ffc307018646b48b940458a1a0ffc325864d19c20112535c5832151096e12d882694d30dbc1e94a458c7e165a4f0c62315d927761348cff00b1276682d8f6093a3173433649cf83f6439a2e6c3070b9926ce3588ae2932b18e48b340bf871e02fa4c7c62b0d99261e2828df092b71ac4732495386b605824a5c0e5130d0af624782bc926b1bd48a549199c3237442d88e2e92071bd41b88f0c8703141c28f838091eb18ac30c48e58d620ada471c67b0a263f5a468c62d23c522460cd8871032d222635890e090f7135c1f1487986e618b479140998132019a439c6ed1bf90ffe31183fe90a706ac0ec485184a22fca423c04f1801210e675906086bb19b41ae912085570da41c588e9055521068568232907f185c30e82d522411d165438475151d153e31c8744895f153c18586550cb62eda1fcc68f07f110d633d8f13095e10d241dcccb18d605b40b38c588f3b29a43ce8a6a905720ac2f6c5ed15da17cc500482b95e2472c503447d8ad641aa044c08908f9207e038807718c9204e336846788ce0f92408c1511c751c7e1718a4081131c7c04447f98ff22662406c1eb0a2a05023fcc4c30feb144457d455d9306263c4c284c30ab91fce020816b21e915b676b861c891341140628488899312bc74340278dda13242b880270ad91fc602c84691f011f9e284895a8f931f2455547d1a1aa2caa3e4caf115e629445ea8a868f832d7c59e852316d91efe31189188f732aac4c081d515cd1ed62da90a50ed91ebe315858b04ce18621b3c36b04d23df2095c12b06cd1eae332898d0a162c2a3b8c07d0ee11e7e25d91788f3b29dc2948a628f33147c28e8ade8ef716242c5811e8eef1b9485786e68ee7058c0cb476fa09a065a3b6c03d01a601923b5c0511f811da603a82b51e41122607484888ecf01d40388c8c89a318943118a288857134475687b908551d961b989ae8447088c2ef47638c0a158a3b0c1ff06291d7e35886b314891d76761888e8e93137c34f47098cde1c2239fc63920d51cf61bd87288db71fbc3f68797109a1b6a395c2db07411ca61d48f451e791c86547862315410cbe0a88111065d1c4631e906a8e0b054471e8ea08477087c11d470180a216847bf46ff9d56363236fc0cb20191b6e83f905e8d032a3428589708ccb142428889a885af19a416b46378a1e04445eb46359a8e34cc6a08d0d103e2f32319ca9116590d1e1a3909e865f3ae419742c3952625e40888a46857f0b0c15f8dbc8c632d8c49a89ae8c3f059c7fe460f935629e4595899516d517e60ea91168baf19a433285d706461b922fac4930a5213122f1c68315b5047e08b811f006d0efe09783be885b0694216432b8b060caa013c0e7004d0576181815c8bb3072c4f045d58a0e33222e9c6871961173e2f78e048b9701d48ea45c983ea46aa2e3c371173d05d628781748b87092c88843518dea0d422ddc0e9207109b62c3826c8b7308248d245b7819646ba2dac16722c1008e017802289631a5c25842398dda08e22c9c071234d058e0e081628ac3038c83b4297840a0a5a2aec67316750bbe23382ee8ab70db45a1455386063f622a7c6731855110e31184428a5b143c60d452b8a2a422a293c6250eb912fe2838de48047006c01144b18cfe12c2243c50115a111ee1808d1688cb2b5c572852315c1115606f9076887719bc33a8a6e86af037c1ab4435809a3b4a216c0cd23fd105613c91c2881b012c1ec83f088130d6c05780b1209a2ffc07e920e8773070c87743af875e0ee43664407836e1ca21ffc50909ba252a1fcc4e91c1108ce377823287c73cfc20e420b86e2082a1efd12906bd08561208214878704740a643bd89ce42621c1c50502a237c21c0c491227613d41bfc10f1c650dd63378b7886ab19e48db402788c6009a1a8c51318e90d1e7a28ffc86773334242856c865f044428781708517020c288877705150cae31c906b0c3e18ac41943218c3a185c18ec2d50c8d0c5603a8f0285d309c410a42d7866a0cdc16b840a85cf167c30042d18d162202164c493087613cc3e88dc0857b19cc850423384661b9a15bc66f1e850aae1c582331ae10a6610f8298853f133c47242998cea208435d88050f1a47ac2c9428d8af2192c8a38618850744fc84f427d86f61b5a13bc5170342065c1b6909684af19e433d83ec84ab1424685424f83961b847cd424d834e076211dc2fd175508e6348852f0c861b8a11bc5e30d023c92119c6ef079a0f2c85786e4845b1a2489185b484470f8474b420d8dea45a2105c33d226102763d7870f080602740334201833a011c0cd41fd903a19442c841e586d609a48fa8ebd183d076e07e815e83a7011c04941d18a961fd427941bd9ada) (ReplayFast.packedGroup 6 0x18ac76d48e991d22ba25a5c50514ad088e3318222961b2c345a541e183c2066a646c66d1ee61322639c1ef0a2a426c07e91bc98df047428b8140984b1afc36182a897ff140461242f9823a172214ec29d05f12c0e63985111605294e5a085e913f11fd66e089a08abb130c3fa855c92d314144f546b78d6e25a428689668d6f143c2888a528abb1adc2618bff0ab925764ae851113dd31b64af85e91359316e28889aa984f27fc26b89f8964b135c5334b219656134c59e41c78392071c3734b0998de316c6368d30932f337457c85031641262e4c5899694df29bc5928b08932f309c4cb4c479622143459647e78fce27b428589549317143c286898a880f116c203495792ae143c6234c7986e63fc2618cc310551129e2878111094d31d663a898d0a06269263ac5110a0a2c12639c9a30a06262a581c505160531961a98a6c9867194c24f4c2d8cf2167461945ed845217b461685e686ab0dcc1aa4c41a30240743714aef81c2074a2f9d15f202e18fc21c43cfa2522bba114c5e70bda19e42f98c41079e31941144c6b85860c3a114c693045131962f0862d0e7e15ac8ee4c6393ea17a459743cf80a23102114d0471dd208a424d820686671a4c19941f7976607dc1b783ce8ff3130c3fc4c59820e0cd2199c33d0665313e024804d034131365cf81a098970dbc2724c498a2a1bd475a4c45883244ca621c62d1d3117ce2f385ed185a17ca61ecb43187930962868b048be730942f98ad315b62bcc878850d159930962f38c4518492f065e0895e984b31042f685e100a219e485983ef184a278c10b8c4292af27a42888956988f14344aa4c458c42364462289e393c6137c4fa4c4593e228244fa850d192d310e4e58a0905062752577c24305960aa22f3c5e713ce17a457745e78be6179c5024c418bda17842b14c3f87d230fa616c57d0d2a48042f083eb185905261898327029130fe2be83eb17e530f608f90c480c344a40304c3b848600a2442c2431f1222121efc6c307bd0e5e098839706612a563598a9498730cf41c68c3782620cc261ac1d51e9930ce254866c8e57070c3954c3198e60ab2616c3e90bb609045f941f98166030c0fc45318d260e7c29886e6914f123c29185071c8e431c718810f024a229a615c6232259309e2888af8983f007404a4c1b86e2334a052c0a508152c962868b248403080404a91bc9803077c1e6413789ce07d409b4bff8a06264a5fdc0af1b712fde02581a097e719ec5a18bb497df42544244be9873a031a5efc395072e031a5e2c3d71ab5279618b83290291278e4f284d313c52e8e0e580c6878707ac1e14b878a0227f256cc529185d2b5e33e8e9495a341cc2378702870713fc1c14a4d85fe293205fc33d017d1c1624987048517189c14547058a0a1c1205dc3850175204628288109597143c5c34ac7860640ba3d2cf350f4a3d3a013c6ed004d29de0a78dff16a513961c784e494df14242838af8949b0e145e28af68333148c26b819894972e0c33649a79656269c5258b5e934f47dc28789a694971a5c26e860e94630dac833428d86ee0a3250ecba313cd286e28084911c7e3a824f0c4650a3e14a456c489184b20a3242bc63b0c7a031a326c64d20d51ee62988bde87c70db4448438389ae0f8a0b9c17309f1001e1f6838305a2001c21a87b880570e3c381833d00560f223dcc38315e22bb44f0867113661c0c31c8c2d15dd1396349833d04650e0e0038383086b13944c04383886a0e0c42b85e113662bb452889e714ee0a621c1ca5115e22bb41c1882b21722a4450f438387da09dc5788435000e0e0c4c087b915ce2b6c28584d715ad286617e8bc88707001c1f689b30a2623b45438aed15e219f44c08adb15c6124c53b8382804f009c37143838a0a19bc1c182b70a3617945f78691004d13962828511158d10d655583ed15da286c53b84e5000e19c426689b314321ee421a8ae69437133400383ed1432139c57887b915b62b9c2858ad69433001c4c046e98d2218e437449e193c229dc56549c182b22eca4dad05d07991dde37783b70eed005600a89c0921f3b948de464385fe0e641cd8e36800f0fb413b83ed000e0db4321889113662b9c5768af115b62b34537890e9123047428b86ed03d6139c0d08f750aed190e57883ed15b61a0c3218ae709ae2bb44d98acd14ee14245684643823a145c37681eb09ce15c42bb920f0a5e1212003c3ed000e09de37583f8802b08844da4007a40220ac003889107da2bb413b885915e222441f68517092e190c00a8373108e0fc2321c3ed14ee224424b8499023a145c50c83731ea217f604783f084ef287484c400790561a4c1f68a4b000e426200ac015217228c426b8a1a802b2934527400787da125c24c866b023a145c33d8ff507e22ef40258f510d860dcc37186e71d66001c16d8277173e39dc32185fd002a287a525c89115da28762668af114ee26cc48b8ae70a122b3250cc9b3122e292c85c8a190a122872525ca4f0a12292a5f0c2670c392f5e7e682a891230fb4376852a8447199c33582228a57145c29583bd023a139c0f585770ae2012c42c889082bb1a4c57b907302ba14c40af4bcd8d060ada21ad1951bc2318a183c30708691dc6183877090830c1c42042ab860e0aaa013c307004d1dee183877a8eef0c1c3bb411f860e047a1dfc307077d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c221e3cbc306610856180821487830dc419e8fb0841b07bc28a8c73121d06360c6820d0afe0fa48f983eb17060f1c19e8a630ac619e434b866f07822c94601869517e62ed46fd8c8d0062341410a8e3104820ba42568d350c5e096456283d106ee14f441b878f20162aa43378ee68a7b19944c243d186e236421e3cc030cf2158c34b818d0afe0fa48f983eb1bf62fcc6828639176a12a4106833d1ae10f061c786930e0641cc2f983351d3a07243b841e383c61c0a11fc23f17cd0636106857f0ac618a434b833d04e618141e08ebd07a2334c14781e90afe18a433c84ed029a052c264901f02c60f1c0c643d18c52171c1b791f305624304430885703be463a1e0c5630d2e09cc30286950c520cf410686790dfe0f4428c83c106750f4637f836f0c5219e4158845500960f2468b904e84e7158c34b86050d2a3aac2bf867904e60ede17f829a867713b40a6420d876e158c34b833d0afe0fac8f983e90cf218a4289820d1a621bd430282390d2a2fcc5da8de9048212a431d853d06750ede1e88697067a18a437a8679189218f4176836f0afe47cc2b186ff0c0a1a542df8935071a0edc42b85df0652051231ec36f056211541e941f78dea0e3c3818ad10a6207dc4fd43d187a20da431e43d1867a18a433c86f50afe1b341e8863c84670e3c349823287a30e1405d89e107a118f634b856304e715fc31486051632378431d863d22fa09cc30e4c798a120dd25cbc3050a2e2e5c5a18037096631e2513ca270a1213fc5124df78c4e0dd2632c8270fa631926cfcda714da222452d4a359526367c6e08a96944f28d44448a269b5b053c6d04c6598ca297a6d3ca0f0c4e296a48fc1112272247c34c4239847245f439f4b519b5a302c1288df6930b261426c8434964b1abc3588b511365298e5928a62958b2b143138da683c7078c0f88e04811303440444e3384d2334a718c2670f5e405c31d84389c5f32f402581a294c7298c26c8a4e96a313845a84da79472138450f4ce3965e2c742008ad2986730cc4074c0399c6158a4f7d129047e2f5a4dcc6cd034207ac37b44d189a226e431389ee92eb300c6d3468192ea1a026f0d15f10c209cc062917c942b378450a471f8e3e281a667c6b31525333636586c309ce3332409c0ab016e333a374c5830656204c3744e1f80fa01e405580b723f5382631c915e9c0b47cc4fd4e018b06193238fc71f158527ee320863f018d0a76024829c93d727ac4fd4de18c4e2a3a322cde114010e4637783910c892c4e589862316d137f61a781ed1bcb09644c9c431202d26466f289910926264a6fdc5bf0c0d37a631488610ad629aa6f2c491091e266a1c1c1d50705378631189f09b8b26ec31389f093d713fc28489ea9b8742ac4ef4db98d621acc5094db79616290267fc5f307b2405a0b0c161038607143734b0b8c4e2c5251fcb5f0c462c2a14dcf73053528ae5158a3e8a7b3efc29e8b79186d2f1e5e38cfe9007192c4014da382a213e26cfca8f0a1a2a4a6cdcdc31c7128fe5888627147d33462868cd087ef0fdc7f086168c13162c30447118b061c4487d861c8c131734304807d0f3136465948f51012a02bc7724d739b222daa323c0b10166191a304c5cd0c22182405b8d729b2b1abc6db4a2d945a188c3128a209b23188c58a4af9a3de0aa2516ca2d0c4e2be26c5c4e9096e1b043554d878de21aaa401c671100535de58584dd15f535ce2c487991d22191a6b8c53301ba38aa1e3c6c1078e46f2551c6b3154535b62688a3b0c4e2c3a6a3c461090935068be8320929327fc23a89f08bbb17744a44d1f9a3e2fb2699c05107e134c62898e989a5f34bc2d585ad1c3d34be6e585a91bad349629c9016929338644a48c0a9a3f372c20d8dce97cf001430c45bf8ad616fc4304aeb886e185a4f0c0e5214d0b5616a827290a31e6473780050b123a423ccc6190c3601fc2e6424b8f3246cc5f3824b1b451e666e288511b2908c62d0823084f7363c63e827b1b7911964f084650f322baa68bc3250289000601e803b0001208607490588bbb177460484171809177620f85dc81bb208406e4c77a0323f842cb4bff8bf6455a5a5c4751629037659c8b650a520372410cd9f1c6a037232bc673104220142c8865718ed2bf65ff8e54930b2bf42828984955f44947c18fbf0ae925ae4b585111695258e55785110a06258a557c9610a0a28924bec97d155e14144bd4cdd823a3372686c9ab02a22d4a30fd0850c3e3a82685c62306e907f634d8827105220040fe4d098cae1292680c07d00f20aba57fc1e7241d25f6288850312f92b2628482b68abb1ae42ae4ac5958a138426c8afe958b2b1426b8ac899ff2c7426c8ad299ef036477f4ce38d2e18124b5c9670a0625aa670c6c306da14aa66ec1eb0a2a0dcc0d0808f22c60ef266dc2e314650ffe04680c6818303041ff47b98dda1ee237ec6750df90f0e27383c2808b13740224ae58d922b923f9c0d10fe517d634385f4882b032c20a41558c920552658c0db196104de37a813692a7070c4a949dd86d62772264c3db099114c63768530903f01cc40f4bf18a0e2fc2140c6750501334e76c861883fb19c40fe4ccb80aa3bb2164c5030591074627f81d08373141c0dc41558d6a0552664c0d9247d32f631591f097eb037c5fa4cb18896409264dc6b32281325e3148fc495d3) (ReplayFast.packedGroup 6 0x3d3c7fe8bd50b9e3cd406c877c8a571a0c533447b8c4614ac8ed847b0a22140c4ac45998b062ed22c3cbd506f62242295c96b08f7188c1e4c5ed03f90ba62f78a0d07920ba221bc2591e6d07f633781fd0c96192469b4409a172258c4728a24880f42e44b043d182c229e21e4c6250c4628321e2c7090c9219545e443af9e7a0dd44138963177625aa10ac58704290e1e34388a68667140472143238d62261a0f0c51503c101a6034892c8627361462641738a0a05ca120c2c7080d08de1c78332831b10244a9415d831a1bbc1c785ed04160634053815d046e191419187e70626090415b868313f10c8e0c6838702b908de0c6870302ba029c1918313046e476c0c6815d06de22dc272423782c21c8431c821f05fa08dc589438786de18ac0fb807d00362be2191c18d02ba0dbc053894309c90c4e1b7920309c9090635989d482c3188c52d415d814e05840ae8d6d0482476c175d0b9137509064b689cb1ada0baa0aec18d02c2029c6b6815d04820c4c85c8963136e36e45e6431382c209040538d6d23b509060538d6d12d6055418989c50d060902189c21d141d0bae50782e9843a0552120c96b11ca271a0b0c18d014e05840dc8a01014e35b467c8a791542326c10d8a3a83730da490284e482c3029c6b681b902c2274c4ae86b3056e1a0c4fb41618372029c0c68a790d2e1bbc1c78693033205842ff8aa11476343410d8d3e837306340aec38b02ba066631c8872831b17b40dc818d033209048ed8a088483188c58b41b9831a029c5b6418d86260664053818d07a206e463c83c513e106e60cc8313031a0ba454f85cf13fd0636175818d0372090405381e918de29dc59e42eb85d2029c5af41b986260ba433f86af0332029c1c383d1075e0c8c0dc82ea875f029c1e8867f0d5e2b243578f3d104e09b468591f913e50e1e17480a714de2cac8788b3c86270634120862b027a068c2e38079011e0c4c1c387f10cd217340ad90b085d30904174818c85d72a342e789ec84db1434175418d8332029c13683af079206341e8c623078a19121e4cf3d104a394c41387e90f2233e41ba8a3f0c421c840758d0d1d9642348c9888e875f38bc120435180b21fc421c418d86ea06343f343479312188c6bb898d123e2bea175c62319d109b637a819904820dbc05381f5068e09b41a8851b108a0ddc3cd426d875e0bac13683c58b9e2a3a1d7cf3d104e1e144c583750e421f444d5426d8c8a09b21a3c6f503ea077a191ca890b9e27a2175c62304db476c4ab83748333066454141df867a02ea0ccc0a70d2e433c52d824108f609b41a380a707a2077c175862f14ea066453342eb8cf6145c31583af078a0bac3d785df051e186485e8c3a862709a44ee91fd146211a44e041df8c56478c8a186230b8e0dbc15482b104c6099c04781df0c5e1e7442541df98f22d0c33d8697139216642d3858317e61a54835852b0cda10dc1898323018e077c1e44599a25217fc19e8cd68a5729cc34a8e0088f70904136834705d3029c34b82e91d610d1e1a38a5b12da342a1e8ca75008a297a1a3c34704e719ec13943478d6e342c52d42e9867a181c5ca42738c5634c2136c0a714f10906053824104da09cc51585ed2172476c4df415582aa200c15b4273950609b612080a704da35b42f68d2113763cf44138801043e1662136c2411396283c2f68f3d04ab209c400885e8497188c5168bb102222582120c0a716da17b433f86af014e09041258d6d05f22c3415b424b814e17b433f86af1ada2c0c15b42418bda029c6b68239932e0dd20c6c37523b625b20a4c4e104a9039684390ba814f063460182411c3e029c1f48e31187d029e60182410d2e09b4053862d0afa19e411c873f07b2432c31c869509da193434a814913ca1ba2053cbc7031a300c2f6869f104e1e14136857d048218b48eb824b05f60ba482d82f7015e02cc06480e501c23f54053917d10c2170423d830b021e065c1e8899104e50ba634b85ed031a300c120826d0d3e092c17d88270f0a387c31682e906e62ba4158825904c6430404688610c76215c5cf8347029e11ec185810f1e962034276447b98ca1a7a1a3c69f104e1f4c3c8834f14690ba634b85ed031a09b434f88270fa61e442ae8665068d092e755824a84e71a7c41387f90d3e209c3e987910d72127c1a3426d98063aac17f824b8d2a15f433c829a8483300c13982410cf2158c8f98639187e16fc682424184e6300c2be818d0bda19e42b191f3187e16fc18082150482341417482590c5e092c34b8ea90f9220d426c8b888497300c2be827323e630fc180824105d20fac34a8a9d031a19e42b185bf1a0a18ec23d84a9191a18a413682f10bda1a7c41388290f0a092c48b89e118ea2e7c2958aaf001d092e1258dc4944f25244f346998a1a137c34c493586da34b23fcc7f9126927be74e877093c319bc48b8a9914b2289c7f389ea87c71bb41f1852a933727bc1e7498582362fda49ac66f0d322b7454a880e921f189c582483b951e296c30f898c8d3319bc41d88270d32192456a483b8fa630ca1a3cb33156e28d44cc8a5f068e42140b38bd08ccb0d4c6e08a61123e266a31ec0c51dc50b5e33382d6878f434457b9129078d17ce28b801d02423d422efc517183514f660f820c840307bc28a8371040112b67898d8c87a320ec6388b991b02)) (q (ReplayFast.packedGroup 6 0xd043548e7b099a2b6c8ae8ad31df62b9c1a289e722a6043c0888981017e11f47f38f35143e085c31683731336121c5638e37209a0e743f38bf91f96065a23ec50719061e2a13ec6eb11a109b689b827c849729445668aed000e2bcc23e8a1f0c5617b433f869b104a394c41386a704da2a1c125859084db2bb44d9800704da2b4c3158af30b0e1994555827315cd1a9e3118a1c8c971f4c3c2850f1239177610b913c88fb17b4690405fa1ae396a00acefb09d2017c900866306820fe473d86ad0d7e192c00a84810bba1196130847c802b08ac178853308ca37e46d780150a5f14bc55f45db946e0b8c4fe405fa40213a424b86630cce17ec2ed84990cd619ec35386bf00be46823b4c227044a00da000c00100cd0876336820702122eda036c0d300d9005610e80148adf301c60684f1179d05562f681548aab19d42b742a5823a33840f59068847f012443891cf054a1552067c0cf0ed10186894823f00c117de21085f68ea30d6487444578e6a1eb426084570ea10f861f08c40908f336c55c483b818a3e52415c3e7087120561668854901b1a3c6c348079ff23862401c6290e0d1c9e23787268ff3372c22b8dd28f3b17b441a46a98bf61aa2297ca0105c628ea25ac50f22650ede1328d82842b099410a43978d261bda158c62d0cf20dcc2cd85a113362b1c15882cd05ee0e5c1d084b5076d0ac6316867906e60ac4154808f05a614bc1d082ff04ca1e7482747e78c5a0dcc5fa87af855e252c15841178c0a16043d783e9006e045c09781e902891e761f483eb0f391f468048f8910a91f26894900906bd1e765c1879c823f0fa408f47af8c0a089c2b1479d806e04bc563900906691e6e1f58b428dc71a4c33c859b0dc51df662c866c8e430fa461e41db9ca2076c86247098c523122383c57f17cd1bf626a862708ea17ba101c20300c11ba676a86f3079a04e490446e387d612a436dc3e914951b4e82d88508d6f0dac69c460785e220ac3038da48ccb19c46154653909e1b5a191c37b0a3e0c8c0a886da8af30bf4343850b0d5e054424986d3221e18bc3f587ef102a1e5c2bc911a878f0f1c34a8a4c843b087c10e8a0a8c9b18e4535464b87f213a434786c30d7e220433b8d8b1fea12643358b43177a012c15882af12960532119c36f046518ee31d8f0b137518ee10e8221139502963478677014a0cc230fc6bf0d920f4a307cad10a6a41ca2f9c517108d0e361b8838d180102ee17f838523da02ea2f7c6af2121173e5f785d28b230bfc847455b8b22194c2ad88068b8f11d46f3447b8d2611ea2dfc4e91da916c65b18b4b15e1163e3128d2685eb0bd473a91e68ab71f642ea453d811e17ca297c1311bb1134603d807d00f2474c15744c3a17a187431d83e4896b145c08e8afe872f0e5c09883311dbe052a243c39f186d11ee1cc873288131e143c8834a880f2d0c4e8437f806a2e821a5cea106fe0d2a146c28d0ab50806100853d1dc90f26115815c8647054424342e9990a16c4659428d84e223a2125c269051907ce053824b161e029c12581f3079233e42f682e9081107ce053824b18b6029c12585ed0792101c0f982e98d060adc3588b5283e717b41ba866f167e245453286ed0d260f14174810f02222c6c27381f30a2612d40138b350aee123428d86b1064611c40b5915a880f17b44cf8683056e1ac44d143c9814e101c053824b079217b44d584090d061a6c41387e9154228fc88780ea8813092c0538b3c8793029c20380a704960f2455085ed0d72188412580a7081226ac23d86ed11c62b5c4a18b3d0d360ba46868b53104e124c3f484f50a36333223dca7d167e0bf43418bc90d36043c41390c50f221fa45aa848d0cce054427c834f0862096430e43c98cfe17b434d83c90496029c26184d108f60f42268c0a704962a82261c8251ca6267c4bb8ad9134511ee41388310f0a1e443d4861e8813029c12586b90d2e2c8430743c982ba029c1258abe875f1abc551438385fe17ba1a3c6ed05d314c434989fb0dc645ec2978be88497092c174834723b61f9c1e4434788f6296a174c47b0496263423d815d014e2acc51f80eb07062c02125c347049611ec2f682e9081238bc1d7440988f6092c1a382e90bda10248ed895512d207f2204c5ed14861acc52a896b17990ebe52d90b914461a0c20442e9814e101c05383d10bda0ebc34d8827104a1e1439082e91d410ebe33e8b16868f0d1c2618e2f0bda0eba261c5ed068e0dd423d815d12fa3cf441887a9104e1e443c2883a868f029c1a384079c5e35b21a3c47b049617b479e88310f52209c3c8878502ba20ec79e88270f0a209433f8a49150a2f44174cf35021e163c37e848d2189092e12589890bda07f412585ed014e0d1c1e8424b88f6092c17485050a1e2bd2174c4c31305092e23d85ed014e092c26882ff0b7e35b420382e921720f140888a2085d30ba44e14407880e259a2dfccbd2162423c00e8c1c89a317b40fe85ed131a0f4457d8a8f162e19f40888a18849711ec2f6815d014e19fc1ba8f3d0c4a20c43d485bf05fe171c2e785ef09a2092c50645efa11e32a409e45cf955a29240888bb113b5171e0ae897b12c2423c09e837705ba1c1a2dfc5ed1e7a20c43d488270f221e141ba862508f605742df883b155a29245f28a848b7f3cf441887a9104e1e144bd897112ce) (ReplayFast.packedGroup 6 0x11646e585c31a2a17645f680d707ae150408e814b149e25fc0e684bb09c61f8c3f287350e2645e42db91c7128a05ba25dc4bb0e11150622c8dcb07ae12046e784b31ba21504384d0111ba5170e2598dd10902373c2e185d9884a2fb22e1c4b31ba212046e784591b96404c6e98541023a15ac6e68dd315c22f0c8c44459896637442408dcf07fb105c00343458b6e1c5c3e78345097212f46e98d15026635a4658843d232237321a2c5b70e261f9415a84e31b9a15048c88dd2864b1134183c54117d50ad620f81a6852f107c25e81a79e8216da0a6c40f1b9503a616784691f85039e213800681c704e468a40cf889e11346eb8bab1ba503260d481a71b920c9468a40aba376373201dc03b000d014e0998d14808710f42b58dcc8077496c68f80c9172203a407180e71b7e31f46b48bed00e200ec02a80ab1bae010c03180670dbe363c0a682df0b8640540298dcb0e660a5c38d8dbd1cd60ad46e684510e45014e0558dd701d236fc5f680e318fa010c36f82610b85010e0558dd717da039c6b480e318fa03a46df847101921c343878f290e36001c0a682df1ba2014c6728307081e2fb402a80711b961fe421084b31992033c6ea8dc91b7a0d146c7804302ca05a4755910b1a850c1e5f682df1ba2155c24042e587fa36f216fc429083e37541308dca829b06ac0a68dd31ba209fe20f8209a026372a0e7c81904f2184c6de40538e261d64387871b0e1a01545c78b9302da232404391d103b2075c20a850905be36f43098f1900a637320a6c1ab0352374c2ec8dc8815703a46df82bb17da01540718c7d007601c40738d6901922e442078dcb08b21c246e8841f10461c34387871519921ff438d87811b9206940d38d431a2a02ac6c7804304fe073c5fc82e48157039c0a6810301560c941968bbd1ee6082410383071b751c262078dcb08b203a46df82bb17da01540718c7d007601c40738d6901921c24391871b0e52332c399c0510b8616841f8919704ea232467284b306891ca60388bed00762fe4665470981ce35a405781ab243e374a36acee9208e126a35ec64f0da91aa62f688448813073420446a796f62a02105c6f50415177e86a87831d821e3c0f68de52119161e82d8c308a1f1b0435f8373011a47a490744af8ce612ba27dc7d91a1110d633c870887bf147427f883d21e61fb40e68e40878f09644c984f8870b034c77f43458b420fb214fc46117450a6e03a9032820b0a7c4de4029870a0cf41a2836905fe41d42728385067a0e24868826f020a0a6c13887c900523e7c6a04105867a0e140824345a31a0f1a14dd0d105fe2bdc1c286950b060cf4526820b02b6463435e80030bbe0a6a090c12116850a7e14f8a7b1a262842082c6bf020a0bcc0f881de86670e1419e83c6853f280c53d8a3c84971a346b54007868a04945788a51053e2a1c00382171e6a1e3441885e30d35001e092824b15e60f7c003429f853e26041b6824b15e6001c33c83330c5245fa199c24b15e60a7c4c0812515e22b8c1b68d39029e2b9c6ff8ada84970494578824b06662aac0928af11e7a20a414f89810cde19e45668435189218844448ae2886b2b34528812515e23cf44138785086a085c79a8a87053e260457385091d7a37dc50f4435824a0f7e0538af0866704945788f3d104a394c41387e907be0ccc1bb829f13020dec54382ff2232053c571812515e22b6c2498d650c5e1b44430843109f50cce14f83330a7e04945788f3d10621ea447588e7106a211439483a70576116c0d58cf6866704945788f3d10621ea4573882707be29444f3812507461b3c37b88251ca61e1414f898115e210d450f862d06e62b8c28f8c2f150e0bfc02b833315a510d60928af1053e2604337821b05c62b3c81f8d6706ee2a1c17d836d06be2b3457182591cb90f7e092824b15e10a7e14f8a50870f08941138720853f0d140928af102ca07cc10b84350cde26cc14f83818d76330415b429f824a2bc40b281f3042e0d1414f867b159a23b4311862715da287c11282270afe1e6c1c086930db50e065668627143e188c576812515e22bcc76e847d150d0d1609285ed15e10a7e0928af10bda04945788ad30a1e0a7a158cbdb1d410a7e5e3891e824b1a3c0928aed13660d0477d8ae715b60a7c35685e114a22b34311850916750a7e0928aed136613342748ad3091e334456640bb8d1e1bcc19f80bb1da904961a0868f1df62b9c14f837715b6049455586f304163b542df8a51130202ec569811122a62a1a092cefb15ce0d145798adb0a461a1c14f83770d1e0d041bd8a8705fe1ccc19a8125056213342748ad3091e141c8cd42b18d5635ac1ef429f868a2bcc77d8ae715b61b5c42487d3053e2aac76a85bf099a453c569429f868a2bcc77d8ae715b61a3c1a0829f0d560fe4266838715a50a7e1a28af31df62b9c56d86d7109a1fec42487e90fa6148c36086c305622b4c267829f215607344c0838115c50ac61d1834515e63bec5738adb0dae213c3d485870d1e0d0447684e90d5a35ac4f383a9159e075450f82b11301161e77d8ae706820d145798adb0a4614cc70944878d1a1aa223ec62d0afe38ca1a2ca51068a2a1c2438aab1df611f2243c68b067e0aaa23ecae7068a2a1c17f83990d161bac1fc834115a6190c73d8335130204e409a893a868b2944375868f000e))) (q (q (ReplayFast.packedGroup 6 0x347c6e9803b00b900666e9803b00ba010c6728bed007a034c033870d0e6a03ec6e9806d18fa012c03c8adb2026372c0008dcd08a20f540218ce517da00f406980670e1a1eb420286891e52016c266807700762e445c78b93039200640d280c90352350c6e4810316f20cb46eb8f730b5e00dc0fd86f901e603d432e8494803301e40008dcd08a2016c03b803b0ffa0acc00c80c71b7e11bc6eb829b011344346de406d808633940b680088027010c67280ef01c50006036804319ca004c63e856b1b9602246e7800901a205b46b48bed1a3e000438681391a2a115c0548dd28027012c01d8093224a0f6403683ef081a23440098dcf08ba159c241401380764494025809307b20fbc20688d1093a010c6728bed007a0594036856b1b9601fc20d80d700ce1c3438787ad0e5e04540768013006e206c2c085a70d461b8c1e181170ded01b603691bb1ba501b62188dd11b9a010c6728bed007a39ac1928dce80cb3d04033400981ee01445f680091b7e01945ee83bb04ea04a2032c0091b7e2fb407b80510086339403280f11a8603bc68a85a100da20e413a827905c901b65f6805100f6373c5c88d1f084a0f5c3808dd1082612a41df400980da09d40048d1f07ae3e7c74b400980da09d45f680f700a2010c672806501e2350c03d80ef1a2a00240768dcf01a2010401d84590b6e10f47948dcd07b214e48c882051ba636f422680ab1ad203a48258dd71b9206dc14d40f781ee0494036cbed0086339403280ef1a2a03c46a18dcf010220e468f842507ae37442098e9702721a5441d8ceb0ee6210a032c04319ca01046e780651ba201b40918bed0b6e1c3c3978115093a20e413a812500a20fd42ce81271b7e04a613c8f631b79049e314803b214d049613a8081007603dc87f827a8247105c2b58dca80db01940218ce50082373c6e88dcd087a2fb4212845880cb373c068804319ca01045f681231b9a10f487b84590e3a347c2138f290e620f5c8098dd500ca04540898dd304c212740368701082613b46c785970bf6087c3e041238ad6040668f800681ff11d400340fb824e345207bcbed1b1e36fc5fc8e7c8157010c672816d0a8a02aa067c16502da032e2b08c7c8113117401d8484810f03647d6406d87ae14fc6e7804319ca2fb401e80d71d2e111c0368dd5084e4012036cdcf07ae15ac6e680631d2e11ac6e980771ab6375c2238eeb0b4e2fb406b804319ca00f402a853f0e02090473f8dc90f9a1f2c794871b00ca2fe4043806d18f9021e0218ce50112021c13a904b1ad101b61eb804b07dd018e21e83ef00a7012c63e4047808633940e481bf038a34546b48d4302ce0932021c0431b96014c6e88bed083e014c0318dcf17da011c2b08c7d0086372c0278dd10b6e1c3438987350eb21f94036849d024603ec07e8d151a8612f48bc406d80a6374402381250a7e46c42718d15097203ec0998dd31116032a031c0431b9601b403190ca8197350c2168d6880c7014c6e8841708960f646e680cb0f9a2fb4092853f01ae018c20184788197014c6e88417008e3ca45f685b7029631f2036c047007601b401983d91b9a41dc63e843d01962fb2036c49d1b962fb40298dd1082e018c1a28c7c80872fb4021840f1b9d010e0318c7d00da010c065c0531ba210942db87170f9e1c4c3ac80cb008e049429f8479089a113c2248dd31bae3734445807f039e350c6df842d019e35a2036c06d00c631f2036c3d701f6345407e8d43035a040407f80ed00a637445c884bb02523a4c3898bed0b6e10942148dcf1baa117c20840638076011c0e94053808e12cc37f404780a631f40c58d690302350c0d28193008e0594092806d081e2fb46e5853f1722034c0ec87570eb23ca407b8d8f238e018c20f8dbf1ba221a415140f79eea2e442de8295047e36fc6de87f90b9501b60298c7d031635a40c08d43034a0594092853f1b9e036c0ec875b0f9e01b46e5844b1a3e11fa036cbed00a631f40c58d690302350c0d281250a7e05946e780db03b21d5c79481930a2a00ec07b806d238e363c7b88bfd053a41045ee40f787ae373c212817880a704940b2853f17da014c6b480f71b9e02ac68f842507ae05e66e884b3219502ae06585b701561c4c6e9875910a503de07b8d430306014c6b48bed019604940b2853f00762e440bc8dd10966155c1518dd30356103c1f681d91b9616342cf85a30eae12146ea85ed0492202c2318d2f0bed05e603d80cb02ca14fc01d840f1b96107c2db870f0e261c6c3ac81d911f606a46e98dc908c20ee45b98dbd082a36fa07bc0531ad22fb404081250a2a14fc01d814f085a06743ab86c31e521ce42db817901ee351c2b840f7824a12cc2ab90cb1ba604d41eb8d151b9603dc0a941798ae6404c68f405382ca04940bc8d4300a606b42a0855f0ad2374c6e8879f0e6e1d0c8df84f11cd637322a0cf991b9e2fb406587190e1a43dc2db8dcd0ad6347a22cc5b7019640f2201c43d18f905be3d687350806004c094414b8076074a055c0db0b6e1c3c38d90f70155006601d80190572375c5bc8dc8824b11646e585c31ba204946e984b90a8104962e1816f1ba224b422c8dcb0296373c20b8124829739ec2308e6d1fa207240a545c382de13b422c84811a3e04922a0cadb083e2fb222cc16f009e3fda0b7c10f093a12046e784b31ba2) (ReplayFast.packedGroup 6 0x3f2a042c0510b4901ee83c8dae80db1444313881c80d705442ef406984d633ea033c1051b610196362866c80c7215c8a6405d8d0e148c24784cf0d5e19cc61182bd0bde20f46ca870b0352036c3f0844f058e3dac263405b8fd61e4c6fe40418dde19e431c8391132a1a4402040558bda1a6a029c6791885011e533804714be134c632841c808f001c536805314ea296c2f684e10d3e20bc3fd80470291014e7578a6d14b61ac42818053150619fc02a83d11a1d01560298a83213e20a4053866f116e0e1c6cf405394b6140c35885130cf61bb433e8a67092601544b781f30d3a343c41386211b4e0f443f48fd72106014a02ac5130dda19f4337869d1052015453c83551b3d015652d866f02c22222029c8d9148e10c46d140478a3a299a021c39905fe04aa020c6291c12365c4198223224100f604782ac80774424608401786f61e72009c50d03f9004611580110a5e28ec5008a790436181a008c013002218ec00b8a0f007640ec413403b8d361a0c51940178022004c00b803b04aa14ac34d403b8022004c85c40198a2a07ca00bc2eb1395004e2f680118e3e08ac082860680131bbc39240038d921afc4da861e8003010c6728bed007a00241eb840f1d2e373c223846b1ba600041838dd0800300241eb8e971ab63bac0018d69002604e4004846b1ba62fb42078dcf01ae375c22380011b9a01dc68a81b5002236fc15d8d2a8023375c004846b1ba62fb406b85a700aa000c6b480011b9a01dc00882411b91004606290428013000c6b480111b962fb4004841f02723742004c04319ca00f4080801902ca00240008dcd1b960f5402d80031ad201dc5c881a722ca027463e87b70e5e05ec38b8d4300d63fac07880d5002e044c6df82190aca363c0248868803300246e580011b9a010c67280191b9e2fb468f803d01ae019200cc009000635a400880011b9a372c5f681391ba20ad40654009800635a46e580191ba212e46e980091d0a373a004cdcb0032374400880031ad200245f6841f0086339401e80d700ce1c3c38d812f0076115463e403b800635a400881bb000237340218ce50fe6057c6a14019800635a409c80108013000c6b48011027205946e58dd10972374c00c800900a500666e58dd10972374c5f680031ad207ac6e58dd1083e00ec00881070086339401e8165000635a40dd80011b9a372c1ea805b00ee006201dcdd100d239ec29940199a6a002463e807902f6350c07880191b9e035c1ed8067139e00da00cce6d073a2df2004c0031ad23a1400440119a2a372c0008dcd008633945f6803d0082004400c91648023010c67280111a2a03bc0008dcd1b960f542288d1f0076374c0a984330e6d01065f680111a2a372c0018d690982374c0208e851a3d01060218ce5007a00046e68dcb08a200ec6e780d71f0a019a01dc0031d0a35a200cc7b30f6e3a4c38b80992061004668a80111b9e372c00c8c7d17da00046e6803b052e374201dc00320a635a200ccd150022373c0008dcd1b9611440018d69008633945c8856102f6350c0d680191b7e2fb401e80d50076414c6e8403b883e12f4033816f0e1900662b0804b10d21592008c0011b9a000c6b4843d18fa012c1ab8d430022035c5f6401188e2010c6728bed1a3e00f47dc4003807600440d580031b9e01b406d854518fa41dc0b281d90eae011c00880031b9e151406d806d18fa00ec00c907702ca012c04a8079039a00046e6804319ca0f5c03183f1093a145c0a080411a2a1d5401e8bec8083058c0818305172e1da41db4019803201545f640198022000c6e7854501b600046e68453035601dc2ac8041008e2f146eb82bb003236fa023c0031a3e3ca40018dcf01b6010c6728feb17d9010600180111b9e151406d80011b9a1f3473f4019800601b463e804b05820222001c0110356010c67280190006345402387b10e723a4c3ab871300ba0acc04d81d707462fb4020876c808f13040a64003808e350c0e6800300bb00046e68bed00aa00640088453035601dc1c2853f0901000e08181c100f6010c01d82b3018e118c6eb82bb058e0b046df8dc91b7a0d6c88580030ee5011e5f680d30086339402a8019000237340088453035601dc27887b50b6a1cec3a08fbb0ea60acc0eb83a300830b848228dbe8033010c0678ce4802300046e68dd30022114410440118082375c00c8dd100220b7c5f640118082375c0088dc9035200646e88dd30002373403b804319ca00ec5f6803d01a6208c042870f0e260ae415f871b0eb236fc3b8805d008e31f42a3828f1eea373a02ec1a9008633940b6806d1192021c0eb82751b7e0e8c2dd4041802237240d480011b9a01dc0218ce5058e017463e8041019a02a45f6808580aa0212054c0191ba2374c13f8bec810b1d1c411405d8022372416380191ba2374c01d90131b96016c02e8d471b9d01760d480011b9a01dc01d80db0a8e3bfc0b2907680232fb402e80191ba2004420f814c8023034c0218ce5007a374c0e5803b00ba11845c08dbd10461c3c38d801118fa05b4042841504ea36fc166877e80231c3c397870d1e5e3ca4069804319ca00f402a81cb007611845c08dbd06ee01e47ba856116f20a7c5b9827502ca375c1598dbf04ba0a6c12f90dd0022069440b405d803237440218ce51b9e151c5f6803d17d500666e990130032)) (q (ReplayFast.packedGroup 6 0x34e41cc8d2d185207144f786e4824742e402341179d422a7a040c5171d9e07340d0808122b504561678814822721d4604410d9e6a2a7a083c57f11ea1c1c3238586820b0dcc3638cde82030dcc4c740fb8c9e015207bc11101eb087c187813b09f61e2a071c4ff0a3e36d206bc6230a120a62060c801043e2e92009c0e3019a27e406b89bb139603044af801313fe142c33a82d11412001c37e89f081e3033407180bb13aa01a408789cb002627fc2df80f481c7035c4e580c112be004c4ff850b00d2043c50385ed1b8a0f1206bc9f9019a0dbc44680d709ca282206bc01313fe030406b81cd019a0dbc4e58069021e038c50386f306860f341bb90c70b7e27d2071c68703e6135c67e40d7819a272c034810f01ae3a8401489d481af01a408780c112be004c4ff850b0f161d3c0b881770ff61e0c76080cd13e2035c21f84410a9a27f40a8851f09de27544318a0881af27c475b89cb0cea22244fe40cd819a371406b80c100d20dac1348cbe81af03044e589df002627fc4af81d500d2043c4ea83fb13f9033600989ff139603044af850b00d2043c0668bd913a903364e580c112be01a4087801313fe277c0ea850b0e9a05dc040893d029e03344dd836b04d242c40d1836305f6085c3c340cd80d203044e589df002627fc4af81d50a16043c06b82808183030407186eb0cee03344ea836d00d234e40c28ae50d99038e0718a068183282407b86450d5e004c4f589f100d2043c4e586751afe20f432d87d901e2030207bca090d5e004c06689d513d601a44e5867501ee37142bf880f104e034450384c919dd03de0668ebd13a9033600989eb00d2043c4e586b305fa03344ef8ea11afe1e0c3228dc50f1e03dc504843715d103de0718a07002627ac034810f13960bf435989ff1afe3714322827d01e903364e582fd002627ac4f8816500d2043c4ff8371023a27d462b8a07019a0d0c1bb89f9099e431c43e8a090fae1f6c46e87bb0f8a1e342f0830d000e2524724842f140a17ec500864504420eec22240f593ea454c4fc40e3939601a4087801313fe315c060c11d13e901a644680f501f6030407b81010c8a27e44f882ff06da272c33a806900a208bc102893506be28241bb8c1913f901a607d806902ba038a034c88d01ea03ec06080f700260db428b867b131e0bfc1b6867b0a1e01a4007804b172e2d0c1ee8f7319de0e5a007c6bf0f5e003a034c26500d20bdc612410186da145c1aa83e907d62e5c132822500d23094868850f05ed03de4fc801313fe03ec0608dc513d60db407a89cb0cea27f428b86b1106e3b046d68f56818303ec0808a070bda004c4af89ff13fa03dc003869f13f220bc6ff851d0ff6348c060410192be03ec07a801313fe02ec34782ff13be075427483f90682055c73d86c31b1639441b2836105a614cc06e8cf51afa35540b581f916fe328207dc9fd002627fc07a80fb140e2754082895f13f2147408089eb13e21acc4e5867509d2001c24084751c8a3c64299864504fa3712082c9cb002627fc0a884e91daa0fe44ef86eb0bf22822080c007002627fc26a89f881f7275407b801313d6272c2f686b3122e1a7c32288270bba029a07bc013184d03d64fe801313fe001c4fc89f50a3a12fc4f8403d86e600f2079c3730a7903c628684a48123198404840ef8a024122076c37309a103a60238a8081a7070c3a840c189c2370a05ac0b50181024632f82d68113160c304402b80a208c2009c9fd0026257c04889d502a200ac504808913ea27e424985130d2614144468efb09ce281c013867d0bda146c75f4091811227d40158a090a62004c4af89fd0a0a1ac477d81db140e024433e85ed056d024635b8dc48113272c009895f13f22b2c076402b8026257c4fe85050056277c04489d502a20dec71d89f88113004c4af89fd0a0a00ac17f8efb140e03444fc88251ca6209c3f48529092602446b284f306d618bc218805790c20042009cefb140e27f4003801313ea015c504867f01d1004e00983c280af27f40038089140e19f402b89f50a02137c34e8827212a27e202bc02b0112281c33e866f000e27f437689f909b21a7441388290f0a015c310888913e1015e50389cb00ae478c4ea80d3002103a626f825b0d3902268668013811227d44f880131b8a03a41a08a0681d317b434c8006802714541b98341140e17b400986790c5a3f5c4e580a71412085c76e847d13a9004e1a08a070bda02244fa8a0113e219140094089868203a44468a0719ba029c04483bc81d314540f582a509ce33841f18985155d00ae01589cb01d20be44fa402b9df6281c0f9800713f213644e581f50dea085c0158a090506077c4ea402b939603a44fa813709ce144c0fa888d0f7200aa074c0e901db3bec50340e9893a278c5e0851501d2035c37a8efb140e03b450086790c5210d48b4895f0c6e2752076c0e901da17b417540ed8bda22340fb8a09170e0dd2074c64501d2014c6e240e98a2a144c4af89f50c8a27f46e2806b07122752071c0bb140d035e35889fc819b0d0c06640d58cde0e02069cf35042e029a068c5ed1e79033e19f823280830e3c65740098c721a440048040819b1bcc89840cb8d861b0417a40c98cf23a6a055c10d06561c9a054ccf30d4a340a04ecb7506f62b0a04dc2e9198902661b7898e811308943cd4087a0b6) (ReplayFast.packedGroup 6 0xcc203406380960034321853300e20d0406e8ca0804b0034031834100e601dc0388d51193a05640124063801a007c13882ff0d1e19dc03783e70c2a33bc78981210935007e006800b06820bfc1b68365126a01dc03880751bd63224177817b1bde018c02580751b3201c46448f83003e227c08b8a7480c701d40388c8900923e0c00f893f02d6248a00fcab51bd90036006807300ea007c4a888d7118a0d34343891a803f003449c89510a46246a006c00d14e2007c0318c170b2e24dc309839f00de031c03980750b2635245bf80e106320c5c31a4063803e0034039807500c60d046a4406394e2184c42a81cb0a69007e006868b001619dc00f86130b2e21540d991b8803f00340b686eb0cee061c0c486cd0c1602b42cb400d8dd6002c33b800d00c6007c0c3818903861b343e38d9b212e382a00fc06300160034039807700ea352c759801f013e165c74e8094813f01dc03980751a96002c0318eb3040a34f4109821110663514375800d0cee1b8430686391ac2063c4ec8d3b1a9a09146a8809f1abe150c443409f928e1bac345867700e601dc1f086a51ab216b46b1406380160034375867700e601dc03a885500c6352c6ab883305aa18343088d45040a063c4ec8d3d1a76353412283a510ed018e60b800b001a1bac33b81870312216436687c71c16366a006c68b0cee01dc0388075191e207c0068c1710aa21643068611107d0036375868b00e201dc03a8c8f103e19dc75991b9042206cc65b8dc7193a0f8418c8cad05e231542608c99108e220a005c67700ee01c403a806302de055c0938c8f103e002c60b8597209a034c08586dc801705940318127103e01c403b8075191e05bc0058ca71faa0ee2005c077024e01c4031800b197605bc0ab8171196d002e031807100ee049c0b7881f0e56329c0b2816318aa055c65b80bd098232b4005807100ee01d418e8c8e801701c403b800d0016027c05085a70ba23204828823c82cb05bc031812702ae29140388077018a207c0b18c55196e304c653816508da05e4656416580ee01c465b81711975049e0b78677024e03140618a7108d20e840bb816521d20eac30a8cec824f055c0b780630cee049c2c9817703021a2c60b80d3105506062c9807100ea1cac645807500e2164c0b18c51192215ac3b38179898202f20bbc0630b26055c0b783730b2e05dc7aa8f7c82ef01c40318075192a055c2cb8c9102de05c464541278d1e049a0b2c1570b2e05bc031807300e2319c634817118c1049e30981570b2e05bc03186770ad610e4415803302ee058c826817902ca049c469417980e232ac6528c5309822444490851f121905de0ab859702de018c039807118ce31a40b88c610622317a0b8c6d1017a24fc28e892e82af018c039807100ea055c0e281cb103e317430988550a65055e0b780631c063a2c33b881f1dca43a442c80310cda14d40388077018a11bc235858302ae251a0b7c26900c605b60388075068232220abd06504863202093c93f06f62a7a05ec8cd12420dec45f406382da055c37583730cee018c05e8517131d02f66cd807300ea049c05e88f111821efc45840bd80e601dc35880bd03d9049e039807511de22f43df88ac817b19c43f680bd1a3222aa05ec7ef0f2e1fb433887bd1a3222ea031c16d02ae1bac039807700c6230c4998925116620b43de87c70f2a478c3f681ed1201018e0ab806304ea01cc03b827d0c5a2c642a7857f110a33fc14a848121820fdc5e981271aba351405e8d3c82db055c03183731a71055e031815682d714a448841579272059417f90b080c7055c375806312720596039807700ea235c4a888c512521d7485a406380c6055c37586bf011e056c0b0c08900b104263cb865280c724e40ab86eb02120a54574806312a220b4039816111aa230c492891306f638ea0b0c2950d7e19dc0b089470d1a160c261821c82c3085c342882d00e601d448d81610a46232c1a688ba80c70234047806f02b2056c0318adf1fda16420b0c07700e215ec221413d811a023c0ac815b04d204f4031813701121b4a084c06f02ae0f640848c25107610e2084c17b0312023c1b9867704ce185401b8e59021233b20abc1890cee04020a9c21b10fd0396072894d029b13ac76a40e59272253476a806f068613a407288b1121a238447f848f029a2f2c46087bd0f261f542ea414d9daa13a447f88e1121a24bc2e388f081cb3b5427484cd00e601dc0ab80e5175a23f2072c06f06861bcc76a84e9029a1fbc3cb87bd02a62f2c1b487e90fee366c266807302c2242c0728e3a82c33b54266807300ee2eb20abc14d0fd61f5445788a9115a124c2ea4153829a1fac3ea88bd1c0e22e20a6c07300ee07b472588fc8137251c03880750136054c63d8c7f0c2616a4643409b928e053403880751926184c04d415380e216ac2d68cb50c261d9a0a6c07700e2401c64041238b823e2208bc21b110d02e63338499092e04dc1a880f3006d02de34b801080ff17b4091407d822e29d2016c07d00fe02dc05c8cd48037006c0164137806a0532016c02d23e604da0a6c62b0b1605220a5c07d026505261338132827700dc18291de82730c2407441378d8e08bc68041338ada1862086c10d14e904ae35d8d7f0f1a0bf418789d70436285a094c0b11ed1049e5e98d5d08363562092c69306d6)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc349815905fe19e42bf86d50cd9056634b855d02b103560b180d482b3045c0ac882700a905660f982170cde1e1418481630caa203a08bc055104e2a4434b80e903e6085c08b40ab8a2a040204cd1550b821c0a00dc01b03e21a4437786390dca0ed41d8838b205226542c1839101562102033c6b11be1006e0f18159067a05c42f2838f02ea002437783cb172a019c349809900361dda0bac00906de019e115806682e305640f185fe82b3078c09cc60122a900260b891f3027207dc0044139801205c48ec857f014e18b43778203042e015441387850d2e0564307400982e21a5c00480550e06209c32087630f0a085c88e8139046d05ce373846f0dc905c605f816a82df07cc10b87850cde203c1e8816d9e6a2a820acc13902b105ae0f9816586fe34ca0b1cda71e6a285209cc2fb0271034e1bc80d282b31a4c1cf8f7b0dcd055e1b6828c824f107c0034125810a3d8a083c1070cf215f434a82ff0cda04940ab9203024e1e6a0abc695020e15f409280a70cf20bfc3368497225618a40998205187d04960928695020e19e42be82ff0cda054e36a80a6824f089410a41258d2a041c17f867901ca413a08fc3090cb6127a083c04700aa209c3c28107014e085c79a8a8e820f011c02a88270f0a029c10b8f35020e1f4c5498a9721a6001a08cc827022f1e14084cf3518d5041e08380a7044a011c02a88270f0a085c79a88c7187d041e0238055104e1e1405382171e6a1a5431487110ad61934535862f153601544138785042e3cd42f68ec881f7015441385ed0cde203c1ba86b116b5015602a85ed0d3e03ec341867d1672138456d40fb8bda3cf4747805481cb089c053409b89b6026c32b40d581aa192432a8f2480bb19e4256400b8016017206fc00b1a55034e0058eee81a31d1454f40cb8a0a1e3c7608151078e4232063c79b023e12da05ec35b0ee502c621880ee81430424805409f890e1afc8d040778d9e01da03ac07500ee2d4c5ad86eb000e0fe477d83411bba2c8c5a68b37090e17845ab8401037a10aa03acb5b0dd601d424e8efb1b3501de03b8afd013e3bec5a6409f800e027c2f880f0813f01dc591800709b6163404d80eb0cad026e32886b50ab502562ed8aba80ef09dc5ad407587f22c8a039c5ed14da28dc85c8b5280e302c4059890480df196c5f84063977e01f2009d135061d00363478dda8017002c006882700aa1a0c06889210016003441380550bc6002c006882700aa19f4005800d104e17b434f84e100aa1a0c488400d80260034005806f15220344031805480df00343c8800b00aa1a0c45787bd117d004e006800b002601c405e85ed00dd01c6009809f1132054c456406f8e92001a009c01300de228c45a8221128101be009877500e201d403782890c4a2502009c7750016029c10b801280df00343c2800b112603ec18440638d062482009c06300e201d44518fe90025003645a87910f7a2314039800b001a20a43ba866f00e201d403780a71282149c44b862311122272037c00b0f0a1dd403782170b7201441878309021e0bec06980c70c520fa406588951136136403b8095012e037c28b836d1b420a340c6813280ef002c2f685a100ee01c40508cb91986328c2b5842301360c7c61640cb8eea032c47b40d380161e14184865910020392063c8a1019623ca039c06310621ea40398217070501ce3c2847d0fd20c2432d807311ee002c2f68d1c80e701cc03b88f3018e2492006c00d11de003406940e58bda1652069c07700e61fa40f688f0817b1dd4031807100ea226414282e310fd027e03b80730fd202f2006c00b013e034c00680e5014e2502072c07700e61fa40f68775042e032c44e400d81ca1fa400640e581a601dc03987e903da1e443de892508fa2312069c7910eea002c48080a7042e032c44c88ad0f7a11f445e40cb80e201d4905409f8f86027c0058623105219bc44488fe818f140c27c40bd83da24a2031c0bd00c6002c06880550cfa254205ec929001601cc49c8dff1235028603b807100ea32e43098c9280c7018c46b409f80ee01c431190b680c700a446288270f221ef4023800a801b01cc03b800c804b09a4083400d915a07b4458400b81ca235c006800b1145003600688b5003f086c078400d916a003417180f0801b018c4a6807300e201d414287790e9e42240ba801f07f2241a005c94d001601dc00686eb013e0094433886b10b6219472587ef0f2e1ef4092885c804b00344a6809f0dd6039401280a11246233c844874b0f1e1ef409288c08143039446b800d013e253449c850500e601dc84481d50e961d3c76087a71bbe13da012c07300ee01c445888a514ea22bc0ea849302e500360068024813f3bec4a6400d80c60394039807700e2003449788db03aa05cc2498920801b01cc03b800d21121d2c760888f1251018e005886c804b253477d8938803f1bc449c400d81ca235a005c94d01ca3bec00686770d1e0bfc00f8063013e002c1f380a0801701dc038800b06823272005c01f001a02f41ad80631b361f1c012826f11ae002c1b6867700ee06240bd86cd01960d047068d79074a37ca05ec07300ee02f41a08d50817b027c33b800d05fe1a3c1f38063003e028630a849b19dd027e006836d00e6056c69c8533068203746aa4063801a007c13882ff0d1e19dc03780630232) (ReplayFast.packedGroup 6 0x1cc24c80b9026e05540f941af820e18ac2c1869500e6123402a8827035e130c12c85ed0182010c1d7891707a22a8476e8bd5042e057455f41b185260dcc0f941af8086041c06087d3093e2cb20d6c8251ca6209c3f480c1001a1f04279843120d618bc8388b6c83573ba405341a98fea26620d3c0c1047106960608aa08297147400640b9892e199c315814b0171021e31582a9010e0aba0bdcba702b901be56c806f14a902860508182815f043c0bd4071815e01c2060c0c1008d058603b822e807b056c134816100b2186c01e85832331067633a883683270dac67d8bd6831f3d5c00640c180aa209c2f680c101e106365078111145d02ae12b80aa8317095c203410184ae04020c4c2570ef9061e12b840a8307095c2cc418184ae263a0bdc257137105de12b83e682eb095c8bf416384ae31220abc257203d055612b8bbc8273095c7eb40fb84ae4782075c2570aa5037612b904e81b7095c78940d984ae35d2069c2571dc1028612b85848137095c7b9407784ae081a03ac2570d9901ce12b866c805f00d4017872080db095c758400d80e601b40068e0f00da01cc00686f300ee02ec19f838d00ea026c58240759206083443c807481372d3400380d31646171c59b407780ee169c0398139001901de039800d22aa01dc2f080bb16a629b454d80f101d608ea03bc0730bf62d5a03ac0e10401003655d8a6d00e63bec1a08075000e00340398077169a16342998b3701ba135471584e91b362c8c075809a801b01cc77d8b4d00ee2d6c2f08125001a366c5918b3701ba13346f386871889025608f81a280eb01cc77d8b5300e601b404a8a3700ea2d345748ebd04b22a6c1bd80a1166d025613a83a300e62d4c06c809505e203c410d83410b42367206ccb53125603645ad8275074601b404a80f104361e9454d86290afe325c2b1808507b23d8c0ab915f06ee18bc35e8d6e81b31b3c069c07500e5017e10d82e30cea017c73340179e7a20c43d488251ca6209c3c8908517aa1cf46178f4f002e06c416080d908b60c52039c0d316a601b40398b5900aa209c3c28ebd014e085c5368f35153501ce51b8073002215fc314809516b201544138775014e085c774813302ea0a1a069ca6d00e616345ac80cd01d6476a039c07300522a6a039ca6d16b217b45ac800916b63b7410b815c80db01b45ac8efb00e501b6536805500da2694069882680db01b402a85ed104e07cc10b903b12d6295c311815480db29b44d28b5300da01cc0f98227044a24ac39040c789ce031a036c1f3042e015441388290f0a0c2432a866f146e01b458240d38c962c8a039c0db01f62d3455d8a6d0f5626944938a9b03aa058c5ac8167042e029c0398b5304ea087c02a882f10622cdc3fd87a9000e135443d85511d9a0eb4292852108ee034a0b3cf350f1a20c402a41639536036c55d89a503aa01d41368b3681f703ec06d8abb169a26940ea87ab02c6037459b800709aa152c3ff87a90bb60eb207dcb4d01f62d64347816316b60bfc0b38377230e2f0c1a0833482cf036c55d89a503aa0ea43d08e530dae2cda0b1c0fb0d9e01d45ac40fb800e015441787fb01b62aec5a689a509c230d458240db94da036c0bb8b5900122d6c3578055105217b421d81f3042e3b740148a8b12e601b450940db81b605dc5ac8055104e1e140148b4d14da269454d827321aa2c8a06dc53f02ee2d6400480dd02ee2d642f6800916b6212c35482c7066603ec13a853f00aa20bc3fd88270f2219fc5368a9b134a249c59b87ab05fa2f4476e837d09ae339c245854902ce036c3b0834e81f714fc0bb8b5900aa209c3c28009005207cc3d5821702c603ea0bbca6d01763bec5a68177166e2a6c8a98111134905e634982aa82ef16fc5914175921e28da0b8c41b000d056606181e082a715d479d8454824b13a400640c78a26031a012c36b004901ee03d8db2823f0234047859105fe2f7c85887f102b6173208bcec514e901be39e81cd00dd043608e831280df0dec1a5404581ca19e40218693014e08945a186da8087010c0228055104e1e142bf867900de1a4c6018217008e3cd4187830905f619b41618a910da901fe314857f0d2e300c302812480df041c021c055104e1e140218009008a269c03f8047022e0334548821f17360b0c8d4404580121a5c0228a91002224d41378a9106da34e434986790afe054c1ae4069821a015441387850bda01bc184404582e2015441387850086011410b810d09ba1f4c6cd811f008d01160b880431b36029c022806902ea1acc0ac417580aa209c3e98a3f0c4613741a98b5280d3011435980a700aa209c3c2866f101e28fc1e88f35161e029c337880f07a2315c087821f00d101160538a9f151e17b40228aa082e3010c5938ccf00aa209c3c2869701d22a4c79a8217014e2bec3328b2a82b301544138d9b1b2503567f380f08087010c06a8373225e2a442988071068d035602186ed00aa209c3f480d518520db469c851b029e2bf40ac84f5240e124458e415980aa209c3e9800716462cdc8698b0481ab2bf402a88270cde03543af8da7101d03560ac8055104e1e142f680a7042e03520acc009016d045e5178a3315962592032c0ef169e2c72021c04703e6045c376869302b214c41cc86e502e20bfc34981af232e010c0af849b0c22019469c4171822e)) (q (ReplayFast.packedGroup 6 0xfc07d800d006e00f6281806e806f00343588037021e15540744037815a003c01e802d0a2e0db41f483eb1652056c2bf8036815b003c0148010806f00dc138856d0f31022e21c8cd480f3057458f405f85fe0db400685010d6203ec02bc05f01e100fe0078016807b003c1b68175126a09bc9028029007a09c469c815b0d260bfc0c5839b007e2f8c0568056807f18fc4fd808b021900f601e8be306da1a4c1cc82ff01b234e40ad809b093500f61b6800f1a7200340a7851b01ca00fa011c07907fd003e548836d01c601b428a80230242056c2c8800f06b218ac01e813b072a047c1b38f4705ee41a462785cd15be2f9c12786950142128c0bb84ab093504f602380871cc201ba09dc62b004604f40d1412181c604841de80e303d6038c28a8141021e3af400680c101d201bc00c8503095d04861ed866b01c601b4011836d1d3e099428a8121011e04ec0f58e58824314540cf81211d0d038e00680470d5e3af4004867106da06b413490b106c619a41bb8f8100aa030431780e2835b015475e800900de06b402386af09fe19c468d41ad829e011c44784310c5600a401e41a5834a38820d5cc9b0049069e358800c8197032c3c140e180d20094382808680eb069c03a814d023101d6087909b04160dc40f785150dea000c1d983c0807f00fc00c400387a601d407082a10005069e08785c8834b38942788d52833301547258086808b05c47134043812a010c28e8044800f1064003418988ee001a0bfc473000d05ee210800682df17ac003416d884a001a0b5c401000d057626a8006821b145c086411f80f2047a017c4cf02b90086010802e82cf1ac41ef400b8a0e002a0b0c3030311057628385ce82b30cf4374412b8cea04aa0aac00d0a0a01a203bc077174d04de2e28bf8801300245b5412b801204aa04ec009013904ce0048b0682330024353410780122dea07dc009161503ce00485b081cb00246db40c1801235ca05bc0090e3d02be0048630814f00243b2409580123442044c009129d021e0048b4480ff0024561407180122972037c009162901a600489ae80ab00245b1404780122dd2022c0091691010e0048b66804b0024553401980122cc200bc0091481003e1ad8c148013011c00780a7042e006402180090bce3b72004c01700e20064752804500de18ac01291e300121a5c37b801900e2120430280d1067a389a022c06f001e029c11280e523e61c8200bc0430452005c038800f014e085c76e8a928087003c0538217001201c40b38aa8802f01544138785001e009403780a7042e0dcc31580090d2e005c28a8435008e2ba414a80af061d005e34b80e9001e0154413878500e2029c10b8068801f03ec0068043001e005c038801901821a5c2f28aa1157e0dec5d4400f804a1454007401780de09d4038801901e203045ae8931153e2af453a85e917aa3b740ff8016808703040048b6c801f0304038802500de0dcc00480190d2e17945b68aa101d22afc683837b0e7a102441340098d2e00240078043002218a42bf80a71dd23d8c0994043801e002434b801107d6010a007c02506e618ac02180091026478c022807f0ef616242c58ba70bfa003a03fc025008601c40798025008600241b98813008a006434b86050d2618ac8f180f1023a01fc05c816080ff0dcc31580871336094c147800e808b15fc0224071804a01c400480190d2e2a44008807f126902160bf807480e300941b6801900e24814042862b04d2025467d86fb17ce0144044408580e200a405b4071804a0db400c86970c5215fc75e81ab00fe1814383915f010a0b6c4744025803201bc0b58025152201c2012c16b0afe47cc0378045008e07cc10b802500aa209c3c28f35105e1fec037800702d6089407291f30e422a7c34084e101a22a5c6948aa8804b01bc315801902d6010c01281f3042e011c08c8c6d020d04660218019096201bc315816b004a07cc10b8047021204643c6852d1062134c529869a823301bc315801902d6010c01281f3042e011c63180431a0e209c89e8a92820f046468340fb8182006434b80070c063bac07d8b3d018210045b440fb8bda0cf470e40718c560092037c04700de0154413878501e2030434b8011147600a47f38aa080df18a42bf801918063ba403f81328033041c2c186970d2a04dc335816d003200240cc86390dda03ec2eb80110c56119200cc10702aa0304083816d026e0bfc81383af06060c0417d8055104e1e443c28583034a01bc1e883090616085c087815d03e600641b980871ea20964131808f069e2e0c0a7815900e101be0068055104a394c41387910f0a20a42f680c10cde203c44484fd160605ec5888ab106e601ba038d02700e218ac2c1890510ae2baa0b6c10702aa04dc17f8055104e1e1408380c102de057410b816d008d05be09b82ff020e030402a8827034e06bc1d7816f06e618ac17d87910f0a160c34b866f15421bdc40791e307a2003479a8217010e09641a48633092206b20d7c13705fe069c02a8827020e0304315830306020bec02191e50e7e09640d88aa10d6605bc3c8834f029e17cc29c41a7820e03045864137820e04dc0aac6970792004209bc1a702aa041c06081371641069e2f6810701821ae409b8043034e311a0aac5830d2a016409b81ae80b301cc3f883e500b104de81385830d2a) (ReplayFast.packedGroup 6 0x6c023400f81d201fc35780190ce60024007802500de143441e8bd90fb202b400f400f8d5e00fc1b682ff00de143402b400981ca00340748009001e00940608019011a10d40f48a1b021e0cf419d400f88fa0302004c00f005a009400780470032002402a80e9001e0274060808d15d2096405882b0801314fc03f8323014e003c37b806900120602011c025071200b200fc019010e24b46e0401b801a008c29f80e9003604cc00786b305fa35fc0878675106e3b04043910f00d2017c00f80a702ce133449680b91c9d008e043806f001a140c074867500361acc0078e8d0046005c07480d50035008e02a86ed01560154006849300de140c00d80e90cea0224007806902a22f64087811909ce43142898663004e146c033401b8036009403781b900e6008c178801701d203c4034867504360a2c04180971719008e0dc80b680372a44012400f801a03943108023003201443c587d900a60dcc0ba800f021e0162007c05301ca0144011801901d218841b98175006e006c060800f004a0bf475b805b029e1e0c760857f009a065c7b2861d0862066201bc0510f161f64011801901d2188402980e506e605d4060800f004a0bf475b805b029e15fc01b806b021e01340cd819f03ce07747b2804880d7006402cc92d16ed014e028878b0fb2008c00c84910d72046425240518046006407280c101d2014437680ab00d211f4035802480a30394029837300a1014e011801901ca030407480690a320324057847d065e0092028c0e900e6009417e80230032124406086b906120c2c10b810f009a053c02d87d5125a127a026c0c101ca013405f8008809b15fc31081010336143c0ee80810093381430c4023818203941f5804908fa00940a880690172008a024c08701820394024847d0099012607286210a2e0dcc09c8048809b00940438493018203a403480cb01d2009417e808701ca0304185810f00a6012602a80f300f1008e060857f0112008a022c1a50ade05c470d8d4f09e23852003c3411df601240228e1d0902001a022cddd0d7e049402240499bba1afc1a081250066001c0248045180901266ee86bf068204940738e17008b0f5c209902123420fb2019cefb0901001e019817b000e3022019c045181d00b600782ff216200b40d1803301fa01340244033805a09a41b581a30b220bfc8588c2108fa003c019831b1ca201da019c02d06ce09a41b58cfb00663d1c0a24033805a068c17f90b1001e040c0288048805b012c007803305fe42c4134836b19f618ac01680490216040c050809117cd012617f90b104d20dac67d8c210c5600b42e68be71ca20282019c26906d633ec315802d001e012400e8033012602cc045404985fe09a42c8831b0c5601642e68049032502d60b68c04815b003408781eb0a2a01cc056801919c20a941de84e7033602e442c8f7502a502b6039850303d614540d38673092202b405880d9016a1b0c066814f01c633642bb40ef82d644ca071c1eb021e3dd40cb40cd8922140c27a851b0ae2133466340b5802e01d408781eb0a2a06840cd814f09ea146c06686bf0ae63e0c00e80b51dc90336012807f034e05d440780470f4640fc06640d980ea01cc012807f021e07ac28a81a706e618ac0a08175029e011c35d8797210a03a2058c10f00e601d401281eb0a2a18840728373028205d40a7809d027902b6039802500ea01fc08781eb0a2a1fbc05687970c4203940608373028205d40a7804720c62ba2056c673034e398a041c08305e202dc058401f81ca01bc33a8017026602b400880f105e202dc314821b1936009400f806922b2020c058cb85051502b609980e5002e03c410d80290355020635c837302ea01540438081001a145c28e8019125a01bc1648de28103022413a803f004a03a41b9817500aa096404380ad01020064496848f22a6043c0a081cd03ba27ec06088610862003428e81d0815b053c84687950fda063a040c37302ea015404380ad02960202056c0b9018215fc04483eb00470fa4011408180aa0dcc13a803f004a03a417e86b300de19d42848d7f021e03fc0404053811200841f58053060a0792029c51300a6022405690c50a2618b433186670f3612a4013846717c102b6012808700d2011c04e8811001901ce0568629003d00de00480c101ca03a401b8269004a01cc006808d80d201ac00c407381ca00dc134802504ce096406080e9011200343cd83eb00e60232011c693004502361f481830ec501ce004821717160544034403799fe0302011cb8300e5002602f8009018201fc67f805f0012039413182590d8e007c0128089018203a428b8693006e0034360808d06ee05cc00c8b9f0046085c14a8b8b029e065c0878a1a80471a4c3608173173e1b9431c86c7003e00342b18a1b021e008c3b981450672051a011c5170d261b040b98b9f0a2a008c0e384ed028d023628b8693001a1b2c158900b0f261e543c88eb70faa1fb43d18f35074e0ea410b82dd039a04b40468019021e1b040778353086213344308e05038e051a004c05f00de188c004857f006e1b1c00f8517001a03a40728047003201fc0128ae906f60bf412c900b0db21e5431787ed0162185a02fc515001a145c00c892d198d00de28a800d00aa1474043401f805201fc00f8019007e017c074401f81d200dc00f803e806f))) (q (q (ReplayFast.packedGroup 6 0x44c00082431b76061a00ec009002a13a41f640158006002400e824b1c4630240938e172346007c0068ff9202615ac0d280c302be382c08e8014803f002400e8e811c4630240938e170b8a00041308e290496169c3808f7f1b56044c0259185193e3c1438686de803b3bac7118e17024e302200cd1291005004e2748008801f05ac5a3400380120d0c0788009003a003c01380211daa133400c80bb22aa17840158025000606240bf801300523a841858a93154a2aa4327801e8053002400780271daa133400c87890f061e2c4048e530fba1f6443e8b2f19c62ccc54986890a46174c36b84c5045a132c162837d01f2037a009c009003a00ac00c814d1b363b54266802f0f161f6458e802d0941000e004802922aa1a3c00e8013001e000c76a84cd003202a409a809100b900be004801d004202ec7508a96805b00240108ed5099a196c2534025801202ec00c814d1b363b542668b27004a01f2015c009017600640a68d9b00063b54266802b164e018c4ce402b801202ec00189a10032000c010897922a6266200ec00f000600744d6801d001200640a68d9b00063b54266802b005a26a44cc86870a4603ba00ec021022200240a68019164e004c017862d06de00740078003004200ac0168b2f19c6242429180bb0066042410b803716320f3a01bc217187200045fc8247176630142358c0c806700242918ed5099a1e243c188091ca61f7411686d7046a0ddc0ac402f805e002400c814d001e000c0108ed5099a02ec0198111005600b44d489ad02121a1c247816b0a462dbc3c140338032000c4cc8009003205345938d9b0006008401582c31936188401680210cea15e4006402f8042006410d818d0006259200ec00f0006008400c816f17722cba009c00f0c020072007c0090006008400c8bff22ae1784078800f029a366c59389a901ee2d7a007c009005e455c2f08bff0066006429f8d9b01e2008400780f51679003e004802122a6004c05d800e8067002400c853f1b3600bc07891570bc22ffc2d3802700423b542668b1d16662cac29186af043e035c18791a90f061f7c424800d1d821b5c2e980650bea0b1c051402f8012455c2f08bff003201d40138003004203c4015802d0a4600bc595821f0a660fcc6d7402f80121abc015801901e201d46cd80211daa133408889ab043e163c4b2802f035218bc3ed878d229a0422016c0270006008400c8b33022226c2015c019004226840888b1c805300240a68480804f0024013801911ba00840148a2f005a31dc671802b01e100b60048019005200840bc8a930d66009c51788dd0bc23bec6cd8bff0b1e2caa014c009004200a446e85e100323bec6cd81791daa13340889139005a196432d82fb05fa128438180410fae18bc11a8099101216cc552402d801200840148ed5099a129a013c027006603fc016403391f2312a016c02d00120064010802902222424067402d801200b41b7802902f223740018ed5099a1bcc0198a69079a0e4c0548d7b2186354c0b48aef193d00ce004802d1daa04fc679402d80660022014c00911ba178400c8003004200a401689ab17fe31dc4d680f102d600dc4b2802b843600ac6d440378012000c43780ce805b002400c899910de3bec6cd80211daa13346e087d7100a237c06789648053000c4d040278012000c0138efb1351009e00480211df600640bc8a9f164e366c76a84cd02224354012c78b0fb212842478b38800707a400140238a462d82001c009000600641f685a122a900768aa80088007002401183710de60f3400c801d011e000c0ca814507de0f741ed8156803b0024011806d09020dc437983d305da03b41e68019003a00940138291173a00340c283ed1fee42fc4308b790089009e8118022804b06840cb8145017a0412011c01907da00243798371079a0f4c779800906e21bcc1e98f8710420f3416682f317fe3e7c29b800900323aac58c86f306e20f3405d9155071e1dbc173917502c600345fd8ee500890076004801d0de60dc41e6811b01761dba010ca6700120d0c0108bff029a120453a8ec51dd6385c0b58a7e804300641f6401f8a4605ac25a401b975e05c467840198b7e002200bc0ff1471004683081910289003e078821f1541002e77d80098012004400b857f0016022431680210292031a005c01f0d9e1204079800b001a02542998e4500aa0574043400b81e61204006800f003e1b3c37b80170022002404a853311a2002c0a180af1b11005e00680e5007a03a4043801b002e14a4023401789261ac433a819d1ca6006c4ad80170e5a011a00bc431002218bc43040118032006c0048017001e004428b86f702010066004801719ba004200bc011002e006400f8069001a20440434019802e006c007809c802f006c01140118022003e00d800d001e01d4043801701d201b400c80470a52038200cc389002f005c01280190d62003c03a8155005203940958070804b002417c800e8033140c31386b1001e00a403a812b01d1003e24080f3001a0cf4005c0430a663892004c0f1004e003c00c806f0a1a19cc004801b008e1abc35d878d004a01b402a800b010d00960748019001e01a486a83890049009e074801900de143433980090036011c35786bb0f1a003c00b8fe700520092007c0e9001e041c00c8155001212ba007c00f003f) (ReplayFast.packedGroup 4 0xbfc19b833516324022012c601000d008e1218bf8801b0114006400f96ca12047958014801300cc002c051000a01640298015001e3fe40044005800a12040328014800b0014078802309020052011c03700ae00240b28136800b001402b802301e240543b58b50804701640298015001f018c4034005808200142998e2a800b01040028b4100462dc2002c0271c5a003c0788041000a010c80a4005808244a409182d9005a083c00286bf0049003e28d80411dd6386448c800f1c224024107802d004a1afc030400f8082003a013c5e1004d01960318eeb016a3862031c3fd02e2302a00bc0171451017e4d480ff1319009e0168026801305b41fe8c04800f001c004405d822a0022001c0030c79016e0018fca80b3000c41d40578496002202ac7d10011014e001848880a32034004404d890e0022024c0a50011011e0018f528087000c8cc40419cf6002201fccef001100f60018f468073237400440379d020022019c4eb001100be3758008805b1a3c004402b80062b02014c5fb0011009e3568008804b1aac00440218d46002200ec34100110056004801d002a13a400f8009000e17ec1f9401f801200e4003401d8012007400a85630d42008400f8df4804303c46d582511811007e0018009003a0bc431680f1013e0054274857f20b6)) (q (ReplayFast.packedGroup 3 0x12000c001000a001c014800380260fb2000c01f00020094078812900a600645fc40019dd600040628015003e016400280131632008c5134001800a000c0978007002600b400082ff01360fb42cd849b007d000600181310a76005400f8131000a004c0168b19001e045c0688a2700020c9c19491291f12090c06e807b0596012c10d82a7002d00060008bf90086011c03d8975048e0dec01d802a801b41844e6805e8007001400380130122009c001853707da167c0198eab028a3f44008917d001900460028007004200440be8084806700140098b19005a036c02785390641000e06280030091009e0028013005a) (q (ReplayFast.packedGroup 2 0x400580390006120400a8a2708f600bc0268eeb0b4200145fc805d00b600f4004813500361dcc0064009800200e4001800b0902005451385a117f2017401e847b01a2045c00292010dc62c64017804d0b36001c198814506ee043c02782b104b23492000c0090001001e018802d01d640240b040038006) (ReplayFast.packedGroup 1 0x1d000200e4001802f000a4804371804d0012015401680d3006a166c003849a8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29555 : (runProg 6 (evenMask 217) (s29555,get4 s29555 0) p29555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h100 h102 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29555 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z6837 u68 68),Z1773,Z1773⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7715,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4154 u84 84) u107 107),Z247,Z247⟩,⟨Z1092,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1092,Z1092⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6965,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z422 65),Z4567,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2354 62),Z7156,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3324⟩,⟨⟨Z683,(R (R (R Z4999 u56 56) u100 100) u120 120),Z683,Z683⟩,⟨(R Z1578 u27 27),Z6030,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2542 121),Z7469,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z5258 u102 102),Z882,Z882⟩,⟨Z1828,(R Z6868 u68 68),Z1828,Z1828⟩,⟨Z2772,(R Z7754 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z309 7),Z4231,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,(R (R Z5574 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2159,(R Z6998 u28 28),Z2159,Z2159⟩,Z3105⟩,⟨⟨Z484,(R Z4619 u107 107),Z484,Z484⟩,⟨(R u91 Z1377 91),(R Z5762 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2406,(R Z7252 u28 28),Z2406,Z2406⟩,Z3382⟩,⟨⟨Z704,(R (R (R Z5026 u56 56) u107 107) u120 120),Z704,Z704⟩,⟨Z1603,(R Z6727 u68 68),Z1603,Z1603⟩,⟨(R u98 Z2602 98),Z7517,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z958 91),(R (R Z5310 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1940,Z6892,Z1940,Z1940⟩,⟨(R u117 Z2866 117),Z7828,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4391 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z7030,Z2207,Z2207⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z588 76),(R (R Z4683 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2459,Z7320,Z2459,Z2459⟩,Z3441⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,(R (R Z6754 u28 28) u68 68),Z1646,Z1646⟩,⟨Z2646,Z7581,Z2646,Z2646⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),Z6923,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4483 u100 100) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,(R (R Z5680 u100 100) u109 109),Z1187,Z1187⟩,⟨Z2259,Z7088,Z2259,Z2259⟩,Z3257⟩,⟨⟨(R Z649 u109 109),(R Z4926 u102 102),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1496 u125 125),(R (R Z5844 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2490,Z7385,Z2490,Z2490⟩,Z3498⟩,⟨⟨Z788,(R Z5125 u84 84),Z788,Z788⟩,⟨(R u65 Z1700 65),(R (R Z6796 u28 28) u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7623,Z2666,Z2666⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R (R Z6843 u28 28) u68 68),Z1790,Z1790⟩,⟨(R u117 Z2746 117),Z7727,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z270,(R Z4172 u84 84),Z270,Z270⟩,⟨(R Z1101 u30 30),(R Z5532 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6972 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4580 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5732 u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z7168,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3337⟩,⟨⟨Z687,(R Z5005 u102 102),Z687,Z687⟩,⟨Z1582,Z6206,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7480,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5265 u56 56) u102 102) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,(R Z6876 u68 68),Z1838,Z1838⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7762 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4267 u90 90) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,(R (R Z5585 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u98 Z2164 98),Z7004,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3119⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1384 91),Z5772,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2413,Z7276,Z2413,Z2413⟩,Z3388⟩,⟨⟨(R u7 Z713 7),(R (R Z5039 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6734 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z7524 u28 28),Z2619,Z2619⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R (R Z5341 u90 90) u102 102),Z974,Z974⟩,⟨(R u7 Z1981 7),Z6897,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z334,Z4414,Z334,Z334⟩,⟨(R u71 Z1158 71),(R (R Z5656 u100 100) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,Z7048,Z2213,Z2213⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4702,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1469 u30 30),(R Z5816 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2475 u64 64),(R Z7333 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3449⟩,⟨⟨(R u71 Z749 71),(R (R Z5081 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1653,(R Z6761 u68 68),Z1653,Z1653⟩,⟨Z2652,(R Z7588 u28 28),Z2652,Z2652⟩,Z3689⟩⟩,⟨⟨⟨Z164,Z4094,Z164,Z164⟩,⟨(R u117 Z1058 117),(R (R Z5389 u90 90) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2019 71),Z6931,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u56 56),(R Z5691 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2284 76),Z7102,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R Z3263 u125 125)⟩,⟨⟨Z654,(R Z4942 u90 90),Z654,Z654⟩,⟨(R u126 Z1530 126),(R (R Z5854 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2498,(R Z7413 u28 28),Z2498,Z2498⟩,Z3505⟩,⟨⟨(R u76 Z796 76),(R (R Z5138 u84 84) u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 Z1746 98),(R Z6804 u68 68),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2675,Z7641,Z2675,Z2675⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5206 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),(R (R Z6847 u28 28) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2758 117),(R Z7737 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z294,(R Z4186 u84 84),Z294,Z294⟩,⟨Z1106,Z5545,Z1106,Z1106⟩,⟨(R u57 Z2089 57),Z6979,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3055 121)⟩,⟨⟨Z459,(R Z4595 u107 107),Z459,Z459⟩,⟨(R u91 Z1368 91),(R Z5742 u102 102),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2368 62),Z7197,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3353⟩,⟨⟨Z693,(R Z5012 u107 107),Z693,Z693⟩,⟨Z1588,(R Z6410 u28 28),Z1588,Z1588⟩,⟨(R Z2581 u34 34),Z7494,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R Z5278 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7766 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4283 u90 90) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R Z5602 u102 102),Z1128,Z1128⟩,⟨(R u98 Z2173 98),Z7018,(R u98 Z2173 98),(R u98 Z2173 98)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4649,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1388 91),(R (R Z5786 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,Z7294,Z2437,Z2437⟩,Z3415⟩,⟨⟨(R u7 Z720 7),(R (R Z5055 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,(R Z6739 u68 68),Z1635,Z1635⟩,⟨Z2632,(R Z7529 u28 28),Z2632,Z2632⟩,Z3645⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z3903 u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z982,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z982,Z982⟩,⟨(R u7 Z1990 7),Z6905,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z338 7),Z4442,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5665 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,Z7061,Z2244,Z2244⟩,Z3231⟩,⟨⟨Z609,(R (R Z4727 u56 56) u120 120),Z609,Z609⟩,⟨Z1475,(R Z5822 u109 109),Z1475,Z1475⟩,⟨(R Z2480 u64 64),(R Z7356 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3458⟩,⟨⟨Z768,(R Z5108 u84 84),Z768,Z768⟩,⟨Z1657,(R Z6772 u68 68),Z1657,Z1657⟩,⟨Z2658,(R Z7593 u28 28),Z2658,Z2658⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4114,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5396 u90 90) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,Z6937,Z2030,Z2030⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z392 1),(R (R Z4523 u102 102) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5705 u56 56) u100 100) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2310,(R Z7130 u28 28),Z2310,Z2310⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z675 u30 30),(R Z4968 u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 Z1542 126),(R (R Z5867 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2503,Z7427,Z2503,Z2503⟩,Z3521⟩,⟨⟨(R u76 Z801 76),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R u98 Z1761 98) u100 100) u102 102),(R Z6813 u68 68),(R (R (R u98 Z1761 98) u100 100) u102 102),(R (R (R u98 Z1761 98) u100 100) u102 102)⟩,⟨Z2682,(R Z7690 u28 28),Z2682,Z2682⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z866,(R (R Z5247 u100 100) u102 102),Z866,Z866⟩,⟨Z1824,(R Z6864 u68 68),Z1824,Z1824⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7750 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4215,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,(R Z5559 u109 109),Z1110,Z1110⟩,⟨(R u121 Z2119 121),Z6986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3092 u64 64)⟩,⟨⟨Z473,(R (R (R Z4610 u56 56) u107 107) u120 120),Z473,Z473⟩,⟨(R u91 Z1373 91),(R Z5754 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2396 u102 102) u109 109),Z7222,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3372⟩,⟨⟨Z700,(R (R Z5018 u56 56) u120 120),Z700,Z700⟩,⟨(R u91 Z1592 91),(R Z6715 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2586 u34 34),(R Z7502 u28 28),(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3609⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z940,(R (R Z5295 u56 56) u120 120),Z940,Z940⟩,⟨(R (R Z1919 u102 102) u109 109),Z6888,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2862 117),Z7821,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4375 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z7025,Z2194,Z2194⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z579 76),(R (R Z4663 u56 56) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1392 91),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2451 u109 109),Z7300,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3425⟩,⟨⟨(R u71 Z733 71),(R Z5067 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1641,(R Z6745 u68 68),Z1641,Z1641⟩,⟨Z2642,Z7557,Z2642,Z2642⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3963 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5366 u90 90) u102 102),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6918,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z342 7),Z4462,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z5673 u100 100) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,(R Z7072 u28 28),Z2250,Z2250⟩,(R Z3235 u64 64)⟩,⟨⟨Z628,(R (R Z4913 u84 84) u109 109),Z628,Z628⟩,⟨Z1485,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1485,Z1485⟩,⟨Z2486,Z7377,Z2486,Z2486⟩,Z3472⟩,⟨⟨(R Z780 u12 12),(R (R Z5115 u84 84) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6788 u68 68),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2662,Z7613,Z2662,Z2662⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4142 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1079,Z1079⟩,⟨Z2052,Z6957,Z2052,Z2052⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5711 u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2320,Z7152,Z2320,Z2320⟩,Z3317⟩,⟨⟨Z679,(R (R Z4976 u56 56) u120 120),Z679,Z679⟩,⟨Z1555,(R Z5958 u68 68),Z1555,Z1555⟩,⟨Z2507,(R Z7447 u28 28),Z2507,Z2507⟩,Z3533⟩,⟨⟨Z808,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z808,Z808⟩,⟨Z1765,(R (R Z6829 u28 28) u68 68),Z1765,Z1765⟩,⟨(R Z2691 u56 56),(R Z7694 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5181 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z6839 u28 28) u68 68),Z1787,Z1787⟩,⟨(R (R Z2716 u84 84) u100 100),Z7716,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z267,(R (R Z4155 u84 84) u107 107),Z267,Z267⟩,⟨Z1095,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1095,Z1095⟩,⟨(R (R Z2078 u100 100) u102 102),Z6966,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5726 u102 102) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2356 62),Z7163,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3326⟩,⟨⟨Z684,(R Z5002 u102 102),Z684,Z684⟩,⟨(R Z1579 u27 27),Z6031,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7470,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z887,(R (R Z5259 u102 102) u107 107),Z887,Z887⟩,⟨Z1835,(R Z6869 u68 68),Z1835,Z1835⟩,⟨(R u62 Z2789 62),(R Z7759 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4243 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,Z5576,Z1119,Z1119⟩,⟨(R Z2160 u34 34),(R Z6999 u28 28),(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z3114⟩,⟨⟨(R Z491 u90 90),(R Z4623 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1378 91),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2407,Z7273,Z2407,Z2407⟩,Z3384⟩,⟨⟨Z705,(R Z5030 u109 109),Z705,Z705⟩,⟨Z1606,(R Z6731 u68 68),Z1606,Z1606⟩,⟨(R u98 Z2605 98),Z7518,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5329 u90 90) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1949 u34 34),Z6894,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2868,Z7830,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z331 71),Z4399,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,Z7032,Z2209,Z2209⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z591 76),(R (R Z4684 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1439 76),(R Z5810 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2461,(R Z7322 u28 28),Z2461,Z2461⟩,Z3443⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z6757 u68 68),Z1649,Z1649⟩,⟨Z2647,Z7583,Z2647,Z2647⟩,Z3672⟩⟩,⟨⟨⟨Z160,(R Z4086 u107 107),Z160,Z160⟩,⟨(R u117 Z1053 117),(R (R Z5383 u90 90) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),Z6925,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z364 71),(R Z4486 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1193,(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),Z1193,Z1193⟩,⟨(R Z2264 u12 12),Z7090,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z651 u109 109),(R Z4929 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1497 u125 125),(R (R Z5850 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2491,Z7386,Z2491,Z2491⟩,Z3500⟩,⟨⟨(R u76 Z790 76),(R (R Z5128 u84 84) u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),(R Z6799 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z7624,Z2668,Z2668⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z5196 u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R (R Z6844 u28 28) u68 68),Z1791,Z1791⟩,⟨(R u117 Z2748 117),(R Z7734 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z284,(R (R (R Z4178 u56 56) u84 84) u120 120),Z284,Z284⟩,⟨(R Z1102 u30 30),(R (R Z5534 u102 102) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6973,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z431 65),Z4587,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5735 u56 56) u102 102) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z7170,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3341⟩,⟨⟨Z689,(R Z5006 u102 102),Z689,Z689⟩,⟨Z1583,Z6322,Z1583,Z1583⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7481,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5267 u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1839 u34 34),(R Z6878 u68 68),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7763 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4271 u90 90) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1125,Z1125⟩,⟨Z2166,Z7006,Z2166,Z2166⟩,Z3120⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R (R Z4640 u56 56) u109 109) u120 120),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1385 91),(R (R Z5776 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2425,Z7283,Z2425,Z2425⟩,Z3390⟩,⟨⟨(R u7 Z714 7),(R (R Z5044 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6735 u68 68),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2620,(R Z7526 u28 28),Z2620,Z2620⟩,Z3620⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3883,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z976,(R (R (R Z5352 u90 90) u100 100) u102 102),Z976,Z976⟩,⟨(R u7 Z1984 7),Z6898,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z335 7),(R Z4427 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5657 u100 100) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2214,Z7054,Z2214,Z2214⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4722 u56 56) u120 120),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1470 u30 30),(R Z5817 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2477 u64 64),Z7337,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3451⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,(R Z6764 u68 68),Z1654,Z1654⟩,⟨Z2655,(R Z7590 u28 28),Z2655,Z2655⟩,Z3690⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4095,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1060,(R (R Z5390 u90 90) u109 109),Z1060,Z1060⟩,⟨(R u71 Z2021 71),Z6932,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1210,(R Z5692 u100 100),Z1210,Z1210⟩,⟨(R u76 Z2287 76),Z7111,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3291 126)⟩,⟨⟨Z657,(R (R Z4944 u90 90) u109 109),Z657,Z657⟩,⟨(R u126 Z1535 126),(R (R Z5860 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2500,Z7416,Z2500,Z2500⟩,Z3506⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5140 u84 84) u102 102) u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 Z1758 98),(R Z6807 u68 68),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2676,(R Z7646 u28 28),Z2676,Z2676⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3822,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5227 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6849 u68 68),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2761 117),(R Z7738 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4191 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1107,(R (R Z5548 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u57 Z2095 57),Z6980,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R Z461 u12 12),(R Z4599 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1369 91),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2386 126),Z7210,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3355⟩,⟨⟨Z695,(R Z5013 u109 109),Z695,Z695⟩,⟨Z1589,(R Z6411 u28 28),Z1589,Z1589⟩,⟨Z2582,Z7496,Z2582,Z2582⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),Z6885,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7777,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4291 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1129,Z1129⟩,⟨(R u98 Z2177 98),Z7020,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z573 76),Z4651,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1389 91),(R (R Z5787 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2448 u107 107) u109 109),Z7295,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,Z3418⟩,⟨⟨(R u7 Z722 7),(R Z5059 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z6741 u68 68),Z1637,Z1637⟩,⟨Z2635,(R Z7530 u28 28),Z2635,Z2635⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,⟨Z983,(R (R Z5363 u90 90) u102 102),Z983,Z983⟩,⟨(R u7 Z1992 7),Z6908,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z339 7),Z4443,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z7063,Z2245,Z2245⟩,(R Z3232 u64 64)⟩,⟨⟨Z620,(R Z4907 u84 84),Z620,Z620⟩,⟨Z1476,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1476,Z1476⟩,⟨Z2481,(R Z7357 u28 28),Z2481,Z2481⟩,Z3469⟩,⟨⟨Z773,(R Z5109 u84 84),Z773,Z773⟩,⟨Z1658,(R Z6773 u68 68),Z1658,Z1658⟩,⟨Z2659,(R Z7594 u28 28),Z2659,Z2659⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5398 u90 90),Z1070,Z1070⟩,⟨Z2035,Z6939,Z2035,Z2035⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z395 1),(R Z4531 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5706 u56 56) u100 100) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2316,(R Z7132 u28 28),Z2316,Z2316⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z676 u30 30),(R Z4971 u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1546 126),Z5868,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2504,(R Z7434 u28 28),Z2504,Z2504⟩,Z3524⟩,⟨⟨(R u76 Z802 76),(R Z5150 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z6814 u68 68),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2686,(R Z7691 u28 28),Z2686,Z2686⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R (R Z5249 u100 100) u107 107),Z875,Z875⟩,⟨Z1825,(R Z6865 u68 68),Z1825,Z1825⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7751 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4219 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1113,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1113,Z1113⟩,⟨(R (R Z2131 u107 107) u109 109),Z6990,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1374 91),(R Z5755 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2401,Z7241,Z2401,Z2401⟩,Z3373⟩,⟨⟨Z701,(R (R Z5021 u107 107) u109 109),Z701,Z701⟩,⟨Z1595,(R Z6716 u68 68),Z1595,Z1595⟩,⟨(R u98 Z2589 98),Z7510,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u27 27),(R (R Z5300 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1927,Z6889,Z1927,Z1927⟩,⟨(R u117 Z2863 117),Z7823,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4379 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z7026,Z2196,Z2196⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u76 Z582 76),Z4666,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1393 91),(R Z5800 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2452 u107 107),Z7301,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3427⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,(R Z6746 u68 68),Z1642,Z1642⟩,⟨Z2643,Z7559,Z2643,Z2643⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6919,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z343 7),Z4467,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2253,Z7073,Z2253,Z2253⟩,Z3254⟩,⟨⟨Z631,(R Z4914 u84 84),Z631,Z631⟩,⟨Z1487,(R (R (R Z5836 u56 56) u109 109) u120 120),Z1487,Z1487⟩,⟨Z2487,Z7378,Z2487,Z2487⟩,Z3475⟩,⟨⟨(R Z783 u12 12),(R (R Z5116 u84 84) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6789 u68 68),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2663,Z7614,Z2663,Z2663⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4144 u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5406 u90 90),Z1082,Z1082⟩,⟨(R Z2053 u56 56),Z6959,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z415 65),(R Z4554 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R (R Z5714 u56 56) u102 102) u120 120),Z1235,Z1235⟩,⟨Z2321,Z7153,Z2321,Z2321⟩,Z3318⟩,⟨⟨Z680,(R Z4980 u102 102),Z680,Z680⟩,⟨Z1557,(R (R Z5990 u28 28) u68 68),Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R Z7448 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3545⟩,⟨⟨Z811,(R (R Z5165 u84 84) u109 109),Z811,Z811⟩,⟨Z1767,(R Z6832 u68 68),Z1767,Z1767⟩,⟨Z2694,(R Z7695 u28 28),Z2694,Z2694⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z6841 u28 28) u68 68),Z1788,Z1788⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7723,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z268,(R Z4162 u84 84),Z268,Z268⟩,⟨(R Z1097 u30 30),(R Z5510 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6969,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4578 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5729 u56 56) u102 102) u109 109) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2358 62),Z7164,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3328⟩,⟨⟨Z685,(R (R Z5003 u102 102) u107 107),Z685,Z685⟩,⟨(R u91 Z1580 91),Z6059,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2547 121),Z7472,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R (R Z5260 u102 102) u109 109),Z897,Z897⟩,⟨Z1836,(R Z6874 u68 68),Z1836,Z1836⟩,⟨(R u62 Z2790 62),(R Z7760 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4263 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R (R Z5578 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z2161 u34 34),Z7002,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3117⟩,⟨⟨Z493,(R Z4627 u109 109),Z493,Z493⟩,⟨(R u91 Z1379 91),Z5768,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2408,Z7274,Z2408,Z2408⟩,Z3385⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z6732 u68 68),Z1614,Z1614⟩,⟨Z2608,Z7520,Z2608,Z2608⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R Z5332 u90 90) u109 109),Z971,Z971⟩,⟨(R Z1950 u34 34),Z6895,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2869,Z7843,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4411 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z7036,Z2210,Z2210⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4698 u56 56) u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1447,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1447,Z1447⟩,⟨Z2463,Z7326,Z2463,Z2463⟩,Z3445⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,(R Z6759 u68 68),Z1650,Z1650⟩,⟨Z2649,Z7584,Z2649,Z2649⟩,Z3675⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4087 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1054,(R (R Z5384 u90 90) u107 107),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6926,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z368 71),(R Z4494 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1203,(R (R Z5686 u100 100) u109 109),Z1203,Z1203⟩,⟨Z2280,(R Z7097 u28 28),Z2280,Z2280⟩,(R Z3259 u125 125)⟩,⟨⟨Z652,(R (R Z4934 u56 56) u120 120),Z652,Z652⟩,⟨(R Z1498 u125 125),(R (R Z5851 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2495,Z7404,Z2495,Z2495⟩,Z3501⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),(R Z6801 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z7625,Z2670,Z2670⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5197 u90 90) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,(R (R Z6845 u28 28) u68 68),Z1803,Z1803⟩,⟨(R u117 Z2749 117),(R Z7735 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z287,(R (R (R Z4180 u56 56) u84 84) u120 120),Z287,Z287⟩,⟨Z1103,(R Z5535 u102 102),Z1103,Z1103⟩,⟨Z2083,Z6975,Z2083,Z2083⟩,(R u121 Z3046 121)⟩,⟨⟨Z436,(R (R Z4591 u107 107) u109 109),Z436,Z436⟩,⟨(R Z1312 u28 28),(R Z5736 u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2365 62),Z7176,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3351⟩,⟨⟨Z691,(R (R (R Z5009 u56 56) u102 102) u120 120),Z691,Z691⟩,⟨(R u91 Z1585 91),Z6359,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,Z7490,Z2560,Z2560⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z5271,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1843,(R Z6879 u68 68),Z1843,Z1843⟩,⟨(R u126 Z2816 126),(R Z7764 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4275 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,(R Z5598 u102 102),Z1126,Z1126⟩,⟨(R u98 Z2167 98),Z7016,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3121⟩,⟨⟨(R Z519 u27 27),(R Z4642 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1386 91),Z5778,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2427,Z7285,Z2427,Z2427⟩,Z3412⟩,⟨⟨(R u7 Z716 7),(R (R Z5048 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6737 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z7527 u28 28),Z2623,Z2623⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,(R (R (R Z5354 u90 90) u100 100) u107 107),Z977,Z977⟩,⟨(R u7 Z1986 7),Z6899,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z336 7),(R Z4435 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z7055,Z2242,Z2242⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4723 u56 56) u120 120),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1471 u30 30),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2478 u64 64),Z7347,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3454⟩,⟨⟨Z758,(R (R Z5086 u84 84) u90 90),Z758,Z758⟩,⟨Z1655,(R Z6767 u68 68),Z1655,Z1655⟩,⟨Z2656,(R Z7591 u28 28),Z2656,Z2656⟩,Z3691⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4111 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2022 71),Z6933,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z387,(R (R (R Z4504 u56 56) u100 100) u120 120),Z387,Z387⟩,⟨Z1222,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1222,Z1222⟩,⟨(R (R Z2289 u100 100) u107 107),Z7113,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R u126 Z3293 126)⟩,⟨⟨Z663,(R Z4945 u90 90),Z663,Z663⟩,⟨(R u126 Z1536 126),(R (R Z5861 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2501,Z7418,Z2501,Z2501⟩,Z3517⟩,⟨⟨Z799,(R (R Z5141 u84 84) u102 102),Z799,Z799⟩,⟨(R (R (R u98 Z1759 98) u100 100) u102 102),(R (R Z6808 u28 28) u68 68),(R (R (R u98 Z1759 98) u100 100) u102 102),(R (R (R u98 Z1759 98) u100 100) u102 102)⟩,⟨Z2680,(R Z7647 u28 28),Z2680,Z2680⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z5232 u56 56) u120 120),Z859,Z859⟩,⟨(R Z1817 u107 107),(R Z6852 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2764 117),(R Z7748 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4207 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1108,Z5550,Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z6981,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R Z462 u12 12),(R Z4600 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1370 91),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2390 126),(R Z7217 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3357⟩,⟨⟨Z696,Z5014,Z696,Z696⟩,⟨(R u91 Z1590 91),(R Z6562 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2584 u34 34),Z7497,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5285 u109 109),Z917,Z917⟩,⟨(R Z1897 u53 53),Z6886,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2850 u56 56),Z7787,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5611,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z2180 98),Z7021,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z576 76),Z4654,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1390 91),(R (R Z5790 u107 107) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z7297 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3422⟩,⟨⟨(R u7 Z723 7),(R (R Z5061 u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R Z6743 u68 68),Z1638,Z1638⟩,⟨Z2637,Z7547,Z2637,Z2637⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R (R (R Z5364 u90 90) u102 102) u107 107),Z986,Z986⟩,⟨(R u7 Z1993 7),Z6911,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z340 7),Z4447,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5670 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z7068,Z2247,Z2247⟩,(R Z3233 u64 64)⟩,⟨⟨Z621,(R (R Z4910 u84 84) u102 102),Z621,Z621⟩,⟨Z1481,(R Z5827 u109 109),Z1481,Z1481⟩,⟨Z2482,(R Z7359 u28 28),Z2482,Z2482⟩,Z3470⟩,⟨⟨Z774,(R (R (R Z5112 u56 56) u84 84) u120 120),Z774,Z774⟩,⟨(R u1 Z1672 1),(R Z6775 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,(R Z7595 u28 28),Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1076,Z1076⟩,⟨Z2041,Z6941,Z2041,Z2041⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1232 u120 120),(R (R Z5709 u102 102) u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2318,(R Z7134 u28 28),Z2318,Z2318⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z677 u30 30),Z4972,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1547 u90 90),(R (R Z5872 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2505,Z7437,Z2505,Z2505⟩,Z3528⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R u98 Z1763 98) u102 102),(R Z6816 u68 68),(R (R u98 Z1763 98) u102 102),(R (R u98 Z1763 98) u102 102)⟩,⟨(R Z2689 u56 56),(R Z7692 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R Z5251 u100 100),Z877,Z877⟩,⟨Z1826,(R Z6866 u68 68),Z1826,Z1826⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7752 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4223 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R Z5565 u109 109),Z1114,Z1114⟩,⟨Z2136,(R Z6995 u28 28),Z2136,Z2136⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u76 Z479 76),(R Z4614 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1375 91),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2402,Z7243,Z2402,Z2402⟩,Z3375⟩,⟨⟨Z702,(R Z5022 u107 107),Z702,Z702⟩,⟨(R u91 Z1597 91),(R Z6724 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2596 98),(R Z7512 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z943 u27 27),Z5301,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1928,Z6890,Z1928,Z1928⟩,⟨(R u117 Z2864 117),Z7825,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4383,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z7028,Z2198,Z2198⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z584 76),Z4670,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2453 u107 107) u109 109),Z7314,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3428⟩,⟨⟨(R u71 Z739 71),(R Z5071 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R Z6747 u68 68),Z1643,Z1643⟩,⟨Z2644,(R Z7568 u28 28),Z2644,Z2644⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5371 u90 90) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z6920,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z344 7),(R Z4474 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R Z5678 u100 100) u107 107),Z1182,Z1182⟩,⟨Z2254,Z7075,Z2254,Z2254⟩,Z3255⟩,⟨⟨Z646,(R Z4915 u84 84),Z646,Z646⟩,⟨Z1490,Z5838,Z1490,Z1490⟩,⟨Z2488,Z7383,Z2488,Z2488⟩,Z3489⟩,⟨⟨(R u76 Z785 76),(R (R Z5118 u84 84) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6793 u68 68),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2664,Z7615,Z2664,Z2664⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4146 u84 84) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1083,(R Z5407 u90 90),Z1083,Z1083⟩,⟨(R Z2054 u56 56),(R Z6961 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3018⟩,⟨⟨(R u65 Z418 65),(R Z4555 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5717 u102 102) u107 107) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2348,Z7154,Z2348,Z2348⟩,Z3319⟩,⟨⟨Z681,(R Z4983 u109 109),Z681,Z681⟩,⟨Z1569,(R Z6002 u68 68),Z1569,Z1569⟩,⟨(R u121 Z2535 121),(R Z7450 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3546⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,(R Z6834 u68 68),Z1768,Z1768⟩,⟨(R (R Z2713 u100 100) u120 120),Z7713,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R (R Z6842 u28 28) u68 68),Z1789,Z1789⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7725,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z269,(R Z4163 u84 84),Z269,Z269⟩,⟨(R Z1098 u30 30),(R (R (R Z5529 u56 56) u100 100) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6970,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4579 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5730 u102 102) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2360 62),Z7165,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3333⟩,⟨⟨Z686,(R (R Z5004 u102 102) u109 109),Z686,Z686⟩,⟨Z1581,Z6142,Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z7479,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5261 u102 102),Z909,Z909⟩,⟨Z1837,(R Z6875 u68 68),Z1837,Z1837⟩,⟨(R u62 Z2792 62),(R Z7761 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4266 u90 90) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,(R (R Z5584 u56 56) u120 120),Z1123,Z1123⟩,⟨(R Z2162 u34 34),Z7003,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3118⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z4637 u56 56) u109 109) u120 120),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1381 91),(R (R Z5771 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,Z7275,Z2411,Z2411⟩,Z3386⟩,⟨⟨(R u7 Z710 7),Z5036,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6733 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7522 u28 28),Z2613,Z2613⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R (R (R Z5337 u56 56) u90 90) u120 120),Z973,Z973⟩,⟨Z1977,Z6896,Z1977,Z1977⟩,⟨(R Z2876 u120 120),Z7844,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4412 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5655 u100 100) u102 102) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,Z7046,Z2212,Z2212⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4699 u56 56) u120 120),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1461,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1461,Z1461⟩,⟨Z2472,Z7332,Z2472,Z2472⟩,Z3446⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,(R Z6760 u68 68),Z1652,Z1652⟩,⟨Z2651,Z7586,Z2651,Z2651⟩,Z3677⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4091 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2018 71),Z6929,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2281 76),Z7100,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z3260 u125 125)⟩,⟨⟨Z653,(R (R Z4941 u90 90) u102 102),Z653,Z653⟩,⟨(R Z1499 u125 125),Z5852,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2497,Z7406,Z2497,Z2497⟩,Z3503⟩,⟨⟨(R u76 Z795 76),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R Z6802 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z7627,Z2674,Z2674⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6846 u28 28) u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2757 117),(R Z7736 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z290,(R Z4182 u84 84),Z290,Z290⟩,⟨Z1105,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z440,(R Z4594 u107 107),Z440,Z440⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5740 u56 56) u102 102) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),Z7195,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3352⟩,⟨⟨Z692,(R Z5010 u102 102),Z692,Z692⟩,⟨(R u91 Z1586 91),(R Z6409 u28 28),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2567,(R Z7491 u28 28),Z2567,Z2567⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5274 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u34 34),(R Z6881 u68 68),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2825,(R Z7765 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4279 u90 90) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,(R (R Z5600 u102 102) u109 109),Z1127,Z1127⟩,⟨(R u98 Z2171 98),Z7017,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4647 u109 109),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1387 91),(R (R Z5780 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,Z7293,Z2435,Z2435⟩,Z3413⟩,⟨⟨(R u7 Z719 7),(R (R Z5054 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,(R (R Z6738 u28 28) u68 68),Z1634,Z1634⟩,⟨Z2625,(R Z7528 u28 28),Z2625,Z2625⟩,Z3644⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3886,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z980,(R (R Z5356 u90 90) u100 100),Z980,Z980⟩,⟨(R u7 Z1987 7),Z6900,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z337 7),(R Z4439 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R Z5663 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,Z7059,Z2243,Z2243⟩,Z3211⟩,⟨⟨Z599,(R (R Z4724 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1472 u30 30),(R Z5821 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2479 u64 64),(R Z7355 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3456⟩,⟨⟨Z761,(R Z5102 u84 84),Z761,Z761⟩,⟨Z1656,(R (R Z6769 u28 28) u68 68),Z1656,Z1656⟩,⟨Z2657,(R Z7592 u28 28),Z2657,Z2657⟩,Z3696⟩⟩,⟨⟨⟨Z194,(R (R Z4112 u56 56) u120 120),Z194,Z194⟩,⟨(R u117 Z1064 117),(R (R Z5395 u90 90) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2023 71),(R Z6936 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z389 1),(R Z4515 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2308,Z7121,Z2308,Z2308⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),(R (R Z5866 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2502,(R Z7424 u28 28),Z2502,Z2502⟩,Z3519⟩,⟨⟨Z800,(R (R Z5142 u84 84) u102 102),Z800,Z800⟩,⟨(R (R (R u98 Z1760 98) u100 100) u102 102),(R Z6811 u68 68),(R (R (R u98 Z1760 98) u100 100) u102 102),(R (R (R u98 Z1760 98) u100 100) u102 102)⟩,⟨Z2681,(R Z7649 u28 28),Z2681,Z2681⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5233,Z864,Z864⟩,⟨Z1823,(R Z6863 u68 68),Z1823,Z1823⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7749 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4211 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1109,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1109,Z1109⟩,⟨(R u121 Z2117 121),(R Z6982 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨(R u76 Z470 76),(R Z4602 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 Z1372 91),(R (R (R Z5751 u56 56) u102 102) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2393 126),Z7220,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3359⟩,⟨⟨Z699,Z5015,Z699,Z699⟩,⟨(R u91 Z1591 91),(R Z6713 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2585 u34 34),Z7499,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u27 27),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1909 117),Z6887,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2851 u53 53),Z7819,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z7024,Z2185,Z2185⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z578 76),(R (R Z4662 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1391 91),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2450 u107 107) u109 109),Z7298,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,Z3424⟩,⟨⟨(R u7 Z725 7),(R (R Z5064 u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R Z6744 u68 68),Z1640,Z1640⟩,⟨Z2640,Z7548,Z2640,Z2640⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R (R (R Z5365 u90 90) u102 102) u109 109),Z989,Z989⟩,⟨(R u7 Z1995 7),Z6912,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4459 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z7069,Z2248,Z2248⟩,(R Z3234 u64 64)⟩,⟨⟨Z625,(R Z4911 u84 84),Z625,Z625⟩,⟨Z1484,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1484,Z1484⟩,⟨Z2485,Z7364,Z2485,Z2485⟩,Z3471⟩,⟨⟨(R Z779 u12 12),(R Z5113 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6786 u68 68),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2661,(R Z7596 u28 28),Z2661,Z2661⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5402 u90 90),Z1077,Z1077⟩,⟨Z2048,Z6954,Z2048,Z2048⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5710 u102 102),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2319,Z7138,Z2319,Z2319⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z678 u30 30),Z4973,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1553,(R Z5957 u68 68),Z1553,Z1553⟩,⟨Z2506,(R Z7446 u28 28),Z2506,Z2506⟩,Z3531⟩,⟨⟨Z804,(R (R Z5159 u84 84) u107 107),Z804,Z804⟩,⟨(R (R (R u98 Z1764 98) u100 100) u102 102),(R Z6822 u68 68),(R (R (R u98 Z1764 98) u100 100) u102 102),(R (R (R u98 Z1764 98) u100 100) u102 102)⟩,⟨Z2690,(R Z7693 u28 28),Z2690,Z2690⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R (R (R Z5255 u56 56) u100 100) u120 120),Z879,Z879⟩,⟨Z1827,(R Z6867 u68 68),Z1827,Z1827⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7753 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4227,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1115,(R (R Z5569 u56 56) u120 120),Z1115,Z1115⟩,⟨(R Z2157 u34 34),(R Z6996 u28 28),(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u76 Z481 76),(R Z4618 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1376 91),(R Z5759 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2404,(R Z7250 u28 28),Z2404,Z2404⟩,Z3380⟩,⟨⟨Z703,(R Z5023 u107 107),Z703,Z703⟩,⟨(R u91 Z1598 91),(R Z6726 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2598 98),Z7515,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z954 91),Z5302,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1934,(R Z6891 u28 28),Z1934,Z1934⟩,⟨(R u117 Z2865 117),Z7827,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4387 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,Z7029,Z2204,Z2204⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z585 76),Z4671,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1427 91),(R Z5806 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2454,Z7318,Z2454,Z2454⟩,Z3430⟩,⟨⟨(R u71 Z740 71),(R Z5072 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,(R Z6749 u68 68),Z1644,Z1644⟩,⟨Z2645,(R Z7578 u28 28),Z2645,Z2645⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4074 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1047 u53 53),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2010 71),(R Z6922 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4478 u100 100) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R (R Z5679 u100 100) u107 107),Z1184,Z1184⟩,⟨Z2256,Z7077,Z2256,Z2256⟩,Z3256⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1495 u125 125),(R (R Z5840 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2489,Z7384,Z2489,Z2489⟩,Z3495⟩,⟨⟨Z787,(R (R (R Z5124 u56 56) u84 84) u120 120),Z787,Z787⟩,⟨(R u65 Z1698 65),(R Z6795 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7616,Z2665,Z2665⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z6964,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z421 65),(R Z4559 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5718 u102 102) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u62 Z2351 62),Z7155,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3322⟩,⟨⟨Z682,(R Z4995 u100 100),Z682,Z682⟩,⟨(R Z1574 u27 27),Z6029,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7454,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3547⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R Z6835 u68 68),Z1770,Z1770⟩,⟨(R (R Z2714 u84 84) u120 120),Z7714,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29555 ok29555)
