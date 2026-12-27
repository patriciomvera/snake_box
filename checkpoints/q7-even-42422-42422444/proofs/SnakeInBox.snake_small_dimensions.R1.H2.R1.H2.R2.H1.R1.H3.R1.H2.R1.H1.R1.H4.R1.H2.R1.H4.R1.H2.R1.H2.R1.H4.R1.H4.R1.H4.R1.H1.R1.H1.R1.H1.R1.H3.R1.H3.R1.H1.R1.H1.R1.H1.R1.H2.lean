import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s20958 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7896071249239915102252) (lf 155653) (lf 155653)) (node (lf 16174686381) (lf 8486457146985404858440) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224275482) (lf 138003205570648) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408241)) (node (node (lf 647199) (lf 981894675969933364) (lf 647199) (lf 647199)) (node (lf 17114325175) (lf 1080983764853407834) (lf 17114325175) (lf 17114325175)) (node (lf 69826572574823) (lf 12349341728) (lf 69826572574823) (lf 69826572574823)) (lf 105560230330375)) (node (node (lf 972878684649324680) (lf 1144014369366425654) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1035945575462789314) (lf 1130507970007253012) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17114783959) (lf 8043645193033766928412)) (node (node (lf 55528894341157) (lf 119853881704506) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 134701315129382) (lf 1728595) (lf 1728595)) (lf 3211553) (lf 15032860712))) (node (node (node (lf 1089541) (lf 1026943871886327852) (lf 1089541) (lf 1089541)) (node (lf 30239992635415) (lf 1080987069293920328) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451359) (lf 828759097586614280) (lf 69825364451359) (lf 69825364451359)) (lf 3187075)) (node (node (lf 10134659219) (lf 963886874261880884) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 1117019159479009382) (lf 5033746499) (lf 5033746499)) (node (lf 202317723467824) (lf 12349390886) (lf 202317723467824) (lf 202317723467824)) (lf 6715389547731715719196)) (node (node (lf 18143888236557) (lf 8486466144289054965814) (lf 18143888236557) (lf 18143888236557)) (node (lf 119310502125705) (lf 137998776270870) (lf 119310502125705) (lf 119310502125705)) (lf 2056411) (lf 1008918477186629660)) (node (node (lf 126456052375714) (lf 131948912394298) (lf 126456052375714) (lf 126456052375714)) (node (lf 1531272257522515988) (lf 1130507971886301232) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3391797) (lf 1026932871938015272))) (node (node (node (lf 11074183301) (lf 1035927976698888244) (lf 11074183301) (lf 11074183301)) (node (lf 136902151184567) (lf 8855392030659290234956) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 792710505600253964) (lf 15504007363) (lf 15504007363)) (lf 112155286634507)) (node (node (lf 117108525670533) (lf 1035947767908483124) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042054213) (lf 1130500272620437512) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007251) (lf 107764488208452) (lf 2007251) (lf 2007251)) (lf 981870486713958428)) (node (node (lf 6375612447) (lf 1026926274868150330) (lf 6375612447) (lf 6375612447)) (node (lf 13691871426) (lf 137999044821018) (lf 13691871426) (lf 13691871426)) (lf 3227907) (lf 1144000075715657756)) (node (node (lf 26941055131661) (lf 8412634137495366893632) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108004270019068102) (lf 2056376) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3391821) (lf 1117018059967332392))) (node (node (node (lf 352267) (lf 139646432919604) (lf 352267) (lf 352267)) (node (lf 532509) (lf 8855473099850629562452) (lf 532509) (lf 532509)) (node (lf 131407143297191) (lf 118757188632596) (lf 131407143297191) (lf 131407143297191)) (lf 125351036878859)) (node (node (lf 12416376969) (lf 1117019159478976564) (lf 12416376969) (lf 12416376969)) (node (lf 7822338331541218279556) (lf 1130496974353940492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023543) (lf 118760409858116) (lf 2023543) (lf 2023543)) (lf 864776894657544220)) (node (node (lf 2617548835) (lf 1144024264971190330) (lf 2617548835) (lf 2617548835)) (node (lf 990904631520952460) (lf 1130496975964553252) (lf 990904631520952460) (lf 990904631520952460)) (lf 3244301) (lf 105557411659816)) (node (node (lf 1958065) (lf 9371927879724791709760) (lf 1958065) (lf 1958065)) (node (lf 123709622509769) (lf 1130534361507938372) (lf 123709622509769) (lf 123709622509769)) (lf 3375461) (lf 1116987273641361452)))) (node (node (node (node (lf 548875) (lf 7527172396562072010796) (lf 548875) (lf 548875)) (node (lf 3691421747) (lf 1008923977697640520) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 2007134) (lf 15101305051) (lf 15101305051)) (lf 3359091)) (node (node (lf 3288473613) (lf 109958276907060) (lf 3288473613) (lf 3288473613)) (node (lf 35738356162593) (lf 1144040764222718054) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438324303) (lf 828753601907441700) (lf 69826438324303) (lf 69826438324303)) (lf 1144040757645852683)) (node (node (lf 50031738724379) (lf 864791191127326774) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120453701) (lf 16845537300) (lf 44535120453701) (lf 44535120453701)) (lf 16577650871) (lf 864776897476165660)) (node (node (lf 125355869642914) (lf 125359358771258) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107586579) (lf 16845684774) (lf 6107586579) (lf 6107586579)) (lf 3211559) (lf 136347495383080))) (node (node (node (lf 4630585349) (lf 9371972904725949218860) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 1026930673317609544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101296856) (lf 891813890416492552) (lf 15101296856) (lf 15101296856)) (lf 3383707)) (node (node (lf 10403111059) (lf 116555346772020) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 1117024657037197418) (lf 15235326147) (lf 15235326147)) (node (lf 16175186096) (lf 108863060230186) (lf 16175186096) (lf 16175186096)) (lf 7822194192156302082076)) (node (node (lf 1946329101) (lf 1144037462869262390) (lf 1946329101) (lf 1946329101)) (node (lf 110514207752328) (lf 1130534358420930582) (lf 110514207752328) (lf 110514207752328)) (lf 2089087) (lf 9371900838335818137628)) (node (node (lf 26940786647049) (lf 7527172407557188288576) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834406084) (lf 1130514568956166192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277119) (lf 123159530078248))) (node (node (node (lf 188423) (lf 105557411708980) (lf 188423) (lf 188423)) (node (lf 4228341803) (lf 9371927886321861476428) (lf 4228341803) (lf 4228341803)) (node (lf 195719848542244) (lf 101164465651724) (lf 195719848542244) (lf 195719848542244)) (lf 1026915279751708683)) (node (node (lf 10256777031044682629126) (lf 125359358771252) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840311491) (lf 1130512367248523272) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023635) (lf 111063023091786) (lf 2023635) (lf 2023635)) (lf 85769020932124)) (node (node (lf 4228112407) (lf 1116998268757737530) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 1130494776672829472) (lf 1679437) (lf 1679437)) (lf 3318163) (lf 918828887084204072)) (node (node (lf 11068262641749675245580) (lf 7896161332227578953792) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1108004270018969750) (lf 1130514569895690302) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3391829) (lf 94561892728876))) (node (node (node (lf 81000833945388945089052676) (lf 963875879145439284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564735) (lf 9372026969911710318676) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 12349259798) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 100059450884107)) (node (node (lf 12416458901) (lf 139646433312820) (lf 12416458901) (lf 12416458901)) (node (lf 8412670172896167501956) (lf 1130514566540247052) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121147447) (lf 130855172161606) (lf 8121147447) (lf 8121147447)) (lf 963856087936090140)) (node (node (lf 11476967587) (lf 1144026463994478650) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 1103489671851704356) (lf 6376005711) (lf 6376005711)) (lf 3244303) (lf 119852807651368)) (node (node (lf 1564839) (lf 9371972915721065496640) (lf 1564839) (lf 1564839)) (node (lf 16711885015) (lf 16443293766) (lf 16711885015) (lf 16711885015)) (lf 3506533) (lf 864785690750566444)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371846803936382615596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388643) (lf 1008926176720928840) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 16846274670) (lf 15101305045) (lf 15101305045)) (lf 3252619)) (node (node (lf 5435957257) (lf 954875276826345524) (lf 5435957257) (lf 5435957257)) (node (lf 106115691323553) (lf 1144050659827368056) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175194343) (lf 93469494558756) (lf 16175194343) (lf 16175194343)) (lf 864776894657396764)) (node (node (lf 85232590957989897410068490) (lf 1008916279908171830) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120453641) (lf 1130493676490096662) (lf 44535120453641) (lf 44535120453641)) (lf 206716307161176) (lf 7822320292945868685340)) (node (node (lf 30239321546787) (lf 136354475212858) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916691) (lf 1130507971483648042) (lf 14295916691) (lf 14295916691)) (lf 3457321) (lf 954868679756480552))) (node (node (node (lf 4630814725) (lf 1144008871808679980) (lf 4630814725) (lf 4630814725)) (node (lf 105015777091751) (lf 8855473093253559795784) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709823844512) (lf 108860778528776) (lf 123709823844512) (lf 123709823844512)) (lf 774704900767711243)) (node (node (lf 46732801122309) (lf 123159664312372) (lf 46732801122309) (lf 46732801122309)) (node (lf 14161633475) (lf 1130484879457419272) (lf 14161633475) (lf 14161633475)) (node (lf 974899) (lf 12349472816) (lf 974899) (lf 974899)) (lf 9371720694350722990108)) (node (node (lf 88521223348365) (lf 9372026953419035902006) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979623499) (lf 1130496975293464602) (lf 58829979623499) (lf 58829979623499)) (lf 1720444884563509310) (lf 123155772162076)) (node (node (lf 10994520700901422022666) (lf 1008916280579260480) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 9003002018649834291348) (lf 16443113520) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227975) (lf 123159932780584))) (node (node (node (lf 40134926016521) (lf 117653516009524) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638576050203) (lf 1008923978502946900) (lf 34638576050203) (lf 34638576050203)) (node (lf 134155788370084) (lf 130851279847436) (lf 134155788370084) (lf 134155788370084)) (lf 3892740107)) (node (node (lf 14429905047) (lf 136354475212852) (lf 14429905047) (lf 14429905047)) (node (lf 125908377215173) (lf 16442785800) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056371) (lf 15973417070) (lf 2056371) (lf 2056371)) (lf 819740897981153308)) (node (node (lf 10625612834976808796176) (lf 963880277192015930) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388872717) (lf 1103489671583268896) (lf 44535388872717) (lf 44535388872717)) (lf 3547567) (lf 1026915279751708712)) (node (node (lf 792728653582860428) (lf 8855392024062220468288) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882133) (lf 16443228222) (lf 66526426882133) (lf 66526426882133)) (lf 3342681) (lf 954857684640104492))) (node (node (node (lf 112710479093893) (lf 1035933474257109044) (lf 112710479093893) (lf 112710479093893)) (node (lf 69823216705591) (lf 9371981935014948159574) (lf 69823216705591) (lf 69823216705591)) (node (lf 1630363545429098570) (lf 111060741341206) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 15032860683)) (node (node (lf 14564139157) (lf 900819985864540214) (lf 14564139157) (lf 14564139157)) (node (lf 98530627489893313900199942) (lf 1130534357749841932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798679) (lf 14496235600) (lf 7986798679) (lf 7986798679)) (lf 1035913683047759900)) (node (node (lf 15235080355) (lf 1080980466318344250) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1130496976098770982) (lf 7449731147) (lf 7449731147)) (lf 3277077) (lf 7113965608)) (node (node (lf 62125695672361) (lf 9150666030031676768320) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564368585) (lf 138002266046538) (lf 14564368585) (lf 14564368585)) (lf 3457383) (lf 981879282807029804)))) (node (node (node (node (lf 1335443) (lf 8412670155297269645356) (lf 1335443) (lf 1335443)) (node (lf 3557187605) (lf 9150566955237920948296) (lf 3557187605) (lf 3557187605)) (node (lf 14832803997) (lf 90169080578056) (lf 14832803997) (lf 14832803997)) (lf 3449251)) (node (node (lf 1204243) (lf 1035940071326974004) (lf 1204243) (lf 1204243)) (node (lf 106115624272032) (lf 9371981942711529554020) (lf 106115624272032) (lf 106115624272032)) (node (lf 1974385) (lf 12349374500) (lf 1974385) (lf 1974385)) (lf 1026906483658653724)) (node (node (lf 14631010459) (lf 8043699250522946633782) (lf 14631010459) (lf 14631010459)) (node (lf 12101460473106039095364) (lf 138001058545686) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1121531563521802424) (lf 8486403079600620503068)) (node (node (lf 10847144912192706764806) (lf 1144039658134208570) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698569875) (lf 138000118562858) (lf 14698569875) (lf 14698569875)) (lf 3391789) (lf 918844280247222312))) (node (node (node (lf 13221568645) (lf 918834384642424884) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 1144024264971468872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 7969714092754625363980) (lf 7181492323) (lf 7181492323)) (lf 864776894657298439)) (node (node (lf 117108525670547) (lf 1080981565829988404) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505150531) (lf 1130493675550572552) (lf 55530505150531) (lf 55530505150531)) (node (lf 1666396739890462770) (lf 118759067680816) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900805692213329948)) (node (node (lf 990879889489035404) (lf 954868679756480570) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291233317385855918090) (lf 1130511268944838682) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140204511707326) (lf 1035913683316555804)) (node (node (lf 11544125602) (lf 9150485886046581620800) (lf 11544125602) (lf 11544125602)) (node (lf 52232641372183) (lf 138001461477438) (lf 52232641372183) (lf 52232641372183)) (lf 3457353) (lf 1144034160575987752))) (node (node (node (lf 9740205152083120300038) (lf 126450682773556) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 483373) (lf 1080987070099226708) (lf 483373) (lf 483373)) (node (lf 61029808136231) (lf 12349243412) (lf 61029808136231) (lf 61029808136231)) (lf 116553870114827)) (node (node (lf 12416376981) (lf 1117018059967332404) (lf 12416376981) (lf 12416376981)) (node (lf 117111747289221) (lf 1130491476795719692) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224480056518695862450) (lf 12751339582) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8043600157037493141532)) (node (node (lf 15100813469) (lf 1035937872303685690) (lf 15100813469) (lf 15100813469)) (node (lf 1495239061920055308) (lf 137999447474208) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3260681) (lf 1116987273641295912)) (node (node (lf 96768634421388) (lf 8855401031261475225664) (lf 96768634421388) (lf 96768634421388)) (node (lf 123709622509781) (lf 134703328395332) (lf 123709622509781) (lf 123709622509781)) (lf 3277151) (lf 1026915279751774252))) (node (node (node (lf 112161729912964) (lf 1144019866924613684) (lf 112161729912964) (lf 112161729912964)) (node (lf 11732696719070832541726) (lf 1080987070501879898) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1957999) (lf 7969714100451206758426) (lf 1957999) (lf 1957999)) (lf 7114014731)) (node (node (lf 14564139145) (lf 123157516599350) (lf 14564139145) (lf 14564139145)) (node (lf 127008023060679) (lf 1130493676355878932) (lf 127008023060679) (lf 127008023060679)) (lf 16712130791) (lf 1144000075715264540)) (node (node (lf 1351717) (lf 117654858416186) (lf 1351717) (lf 1351717)) (node (lf 62127843418185) (lf 1103489671985922086) (lf 62127843418185) (lf 62127843418185)) (lf 3293463) (lf 105557411708968)) (node (node (lf 11216124826914660876304) (lf 7896161336625625464904) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711885001) (lf 16845094992) (lf 16711885001) (lf 16711885001)) (lf 3441003) (lf 94565114003500))))) (node (node (node (node (node (lf 286725) (lf 864785693569187884) (lf 286725) (lf 286725)) (node (lf 16174817457) (lf 954873079279550536) (lf 16174817457) (lf 16174817457)) (node (lf 1558295504352788506) (lf 16443441240) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3441009)) (node (node (lf 9961593097067841011718) (lf 123158724673588) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 139650863194294) (lf 1144034160576118874) (lf 139650863194294) (lf 139650863194294)) (node (lf 69826572574799) (lf 104464342564896) (lf 69826572574799) (lf 69826572574799)) (lf 123159664312331)) (node (node (lf 972878685320429704) (lf 7527136373262611120182) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 126458200129735) (lf 1130514567077117972) (lf 126458200129735) (lf 126458200129735)) (lf 17114783927) (lf 1008911880116764700)) (node (node (lf 125905692565667) (lf 1080983764853276730) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 137999850012710) (lf 5839167571) (lf 5839167571)) (lf 3244321) (lf 126450682773544))) (node (node (node (lf 872488965) (lf 1117015864433901612) (lf 872488965) (lf 872488965)) (node (lf 34638307581975) (lf 1117015866312949832) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913288357382577569822) (lf 7969786148149640167432) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3219847)) (node (node (lf 10403094675) (lf 123159530078260) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 1144040757645885542) (lf 13356277955) (lf 13356277955)) (node (lf 1974510) (lf 130853024677926) (lf 1974510) (lf 1974510)) (lf 774704901707366428)) (node (node (lf 1946378261) (lf 9150548930943806783542) (lf 1946378261) (lf 1946378261)) (node (lf 119310502109321) (lf 137998776385558) (lf 119310502109321) (lf 119310502109321)) (lf 2056413) (lf 9371864809538799108124)) (node (node (lf 26940786663461) (lf 139646433312826) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544182333624451366932) (lf 1103489672657010736) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3359031) (lf 112157300195368))) (node (node (node (lf 13221666949) (lf 100062672109620) (lf 13221666949) (lf 13221666949)) (node (lf 16711622839) (lf 1008926176989364300) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 96766418878476) (lf 15504007331) (lf 15504007331)) (lf 94561490010123)) (node (node (lf 954848892909928580) (lf 1080983764853276724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 138001058430984) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007219) (lf 13154844740) (lf 2007219) (lf 2007219)) (lf 123155771719708)) (node (node (lf 2080595991) (lf 1035933474257109050) (lf 2080595991) (lf 2080595991)) (node (lf 14631403723) (lf 16845586458) (lf 14631403723) (lf 14631403723)) (lf 3252619) (lf 9372026939125384740892)) (node (node (lf 3020251173) (lf 918839884214009920) (lf 3020251173) (lf 3020251173)) (node (lf 972895731106496662) (lf 138004682702958) (lf 972895731106496662) (lf 972895731106496662)) (lf 3457357) (lf 1144040757645852712))) (node (node (node (lf 614411) (lf 900825483422728244) (lf 614411) (lf 614411)) (node (lf 434221) (lf 9371981933915436531796) (lf 434221) (lf 434221)) (node (lf 135805189808295) (lf 87970996813846) (lf 135805189808295) (lf 135805189808295)) (lf 126450682724363)) (node (node (lf 14563860617) (lf 1144040757645852724) (lf 14563860617) (lf 14563860617)) (node (lf 8412634141899923931268) (lf 1103478675124649996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523817079) (lf 130855037943876) (lf 8523817079) (lf 8523817079)) (lf 900805692213379100)) (node (node (lf 2885984291) (lf 981896874993221690) (lf 2885984291) (lf 2885984291)) (node (lf 120960037978252) (lf 1130500274499485732) (lf 120960037978252) (lf 120960037978252)) (lf 3260685) (lf 109955995041832)) (node (node (lf 1400999) (lf 1026943873228505152) (lf 1400999) (lf 1400999)) (node (lf 15101272279) (lf 1130514570432561222) (lf 15101272279) (lf 15101272279)) (lf 3391845) (lf 1144008871808237612)))) (node (node (node (node (lf 286739) (lf 7822320301741961707564) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 8486466154184659615816) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 2056286) (lf 14832853205) (lf 14832853205)) (lf 3391859)) (node (node (lf 5435957261) (lf 1080973869248479284) (lf 5435957261) (lf 5435957261)) (node (lf 4362477601) (lf 131956428636266) (lf 4362477601) (lf 4362477601)) (node (lf 69826438291535) (lf 7969741127546529169444) (lf 69826438291535) (lf 69826438291535)) (lf 774704900767809564)) (node (node (lf 85231410240267290920763402) (lf 9150449851752004452406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964805) (lf 1130534358286712852) (lf 48933166964805) (lf 48933166964805)) (lf 2039929) (lf 8855301932278463594524)) (node (node (lf 125355399856260) (lf 126458870415418) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430150867) (lf 1130534359494672422) (lf 14430150867) (lf 14430150867)) (lf 3227943) (lf 139646432919592))) (node (node (node (lf 1409392645) (lf 1035922479409578028) (lf 1409392645) (lf 1409392645)) (node (lf 11437512780695877238806) (lf 8855464086054305038408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709823844512) (lf 101164197216264) (lf 123709823844512) (lf 123709823844512)) (lf 3408255)) (node (node (lf 12013723795) (lf 1080980466318344244) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 1144050653250650218) (lf 13624729795) (lf 13624729795)) (node (lf 1974448) (lf 111062083518506) (lf 1974448) (lf 1974448)) (lf 8043555121041219354652)) (node (node (lf 88521223397525) (lf 9371981917422762115126) (lf 88521223397525) (lf 88521223397525)) (node (lf 118760746303624) (lf 1130491477735243802) (lf 118760746303624) (lf 118760746303624)) (lf 69826438225983) (lf 1008923974744850460)) (node (node (lf 1333088032240467976) (lf 7822320312737077985344) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 9003002018649834406036) (lf 134701986218032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309887) (lf 1026937269984591912))) (node (node (node (lf 319495) (lf 109955995090996) (lf 319495) (lf 319495)) (node (lf 4228341787) (lf 1035940071595622476) (lf 4228341787) (lf 4228341787)) (node (lf 195719848296484) (lf 12349177868) (lf 195719848296484) (lf 195719848296484)) (lf 94565113888779)) (node (node (lf 10256777044238822162438) (lf 126458870415412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377182403) (lf 1130514566271811592) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023603) (lf 1507408) (lf 2023603) (lf 2023603)) (lf 1080949679992504348)) (node (node (lf 6375596055) (lf 1144019866924613690) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 1130496975696117792) (lf 44535388921925) (lf 44535388921925)) (lf 3350935) (lf 954857684640038952)) (node (node (lf 97318390292645) (lf 1008922877649125440) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108003719927611542) (lf 138001460625470) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473749) (lf 864785690750517292))) (node (node (node (lf 81000834017446539126980612) (lf 981890277923356724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35738356244535) (lf 1026943874704900182) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 104463671476246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026920777309929483)) (node (node (lf 14563942549) (lf 1117024657037197364) (lf 14563942549) (lf 14563942549)) (node (lf 1630279) (lf 134699570298892) (lf 1630279) (lf 1630279)) (node (lf 8523800679) (lf 13556645962) (lf 8523800679) (lf 8523800679)) (lf 981870486714007580)) (node (node (lf 12013838499) (lf 123159530078266) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 16443015204) (lf 7449747535) (lf 7449747535)) (lf 3260687) (lf 15032811560)) (node (node (lf 1958055) (lf 8855473088855513284672) (lf 1958055) (lf 1958055)) (node (lf 123709622493385) (lf 1130534361642156102) (lf 123709622493385) (lf 123709622493385)) (lf 3359079) (lf 900814488306401324)))) (node (node (node (node (lf 1204357) (lf 7822338316140471222316) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 8412697192288196706376) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 630578719991365640) (lf 15101305037) (lf 15101305037)) (lf 3375481)) (node (node (lf 3288604689) (lf 963882476215304244) (lf 3288604689) (lf 3288604689)) (node (lf 106115288670369) (lf 1035953265735155812) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114734831) (lf 828759099465662500) (lf 17114734831) (lf 17114734831)) (lf 900805692213231644)) (node (node (lf 120407060603027) (lf 8412616117599299239990) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852101) (lf 1130494776001740822) (lf 48933703852101) (lf 48933703852101)) (lf 25233924184) (lf 7896107269240841109532)) (node (node (lf 56628540153895) (lf 139653010145338) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698602707) (lf 1130512369530224682) (lf 14698602707) (lf 14698602707)) (lf 3162411) (lf 963875879145439272))) (node (node (node (lf 9463472261) (lf 100059450884148) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091735) (lf 9371981927318366765128) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 9127460872) (lf 1859683) (lf 1859683)) (lf 85765396856839)) (node (node (lf 10182836931262867980292) (lf 1026938369496236084) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15235375299) (lf 1130485978969063432) (lf 15235375299) (lf 15235375299)) (node (lf 811091) (lf 108863462883376) (lf 811091) (lf 811091)) (lf 819740897712701468)) (node (node (lf 990879889489084564) (lf 9372062982216054931510) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829979639883) (lf 1130500273828397082) (lf 58829979639883) (lf 58829979639883)) (lf 140204511772910) (lf 1080987066341130268)) (node (node (lf 10994736873683535806474) (lf 8412616123096857378880) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1761367) (lf 16845766704) (lf 1761367) (lf 1761367)) (lf 3260743) (lf 1035947767908483112))) (node (node (node (lf 9740061023700435124228) (lf 119852807700532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11584834533905444192282) (lf 981901274113589332) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1099004218327990436) (lf 82473304375316) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 105557411659783)) (node (node (lf 117659959222418) (lf 139653010145332) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111478853765) (lf 16845438984) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859795) (lf 107764890763326) (lf 1859795) (lf 1859795)) (lf 7527091322972686172188)) (node (node (lf 1297054836638056464) (lf 981894675969933370) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1495239061920104516) (lf 1130514567882424352) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3178761) (lf 1035922479140667432)) (node (node (lf 96768634470564) (lf 9371900858127027437632) (lf 96768634470564) (lf 96768634470564)) (node (lf 66526426882121) (lf 16845881406) (lf 66526426882121) (lf 66526426882121)) (lf 3359067) (lf 963864884029063212))) (node (node (node (lf 112711552966797) (lf 105560230330420) (lf 112711552966797) (lf 112711552966797)) (node (lf 11732417495893935570974) (lf 1080981565830152278) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1630363545429098538) (lf 10066984982) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 125351036928011)) (node (node (lf 12416458889) (lf 918834384642457654) (lf 12416458889) (lf 12416458889)) (node (lf 98531217785703672605851654) (lf 1130485979774369812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798647) (lf 15972810832) (lf 7986798647) (lf 7986798647)) (lf 85769020981276)) (node (node (lf 12013887651) (lf 1144030862041055290) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 1130500274633703462) (lf 6375989319) (lf 6375989319)) (lf 3162391) (lf 131948911951912)) (node (node (lf 62126769446953) (lf 9372062987713613070400) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885013) (lf 16443326538) (lf 16711885013) (lf 16711885013)) (lf 3539303) (lf 123156845510700)))) (node (node (node (node (lf 1597587) (lf 8855392013067104190508) (lf 1597587) (lf 1597587)) (node (lf 3557072917) (lf 1026943873765376072) (lf 3557072917) (lf 3557072917)) (node (lf 14832738461) (lf 828753600028393480) (lf 14832738461) (lf 14832738461)) (lf 3473785)) (node (node (lf 1543675923) (lf 112157300195380) (lf 1543675923) (lf 1543675923)) (node (lf 106115624206496) (lf 1080989262411546724) (lf 106115624206496) (lf 106115624206496)) (node (lf 62129856716849) (lf 828759099599880230) (lf 62129856716849) (lf 62129856716849)) (lf 85769020833820)) (node (node (lf 119857237680274) (lf 9150503894947532996662) (lf 119857237680274) (lf 119857237680274)) (node (lf 12101460473106039095304) (lf 1130507970141470742) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1121531563521802424) (lf 900805694495195164)) (node (node (lf 10847144912192639614982) (lf 126450951569466) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734814781461) (lf 16443064362) (lf 46734814781461) (lf 46734814781461)) (lf 3178801) (lf 954873077803057192))) (node (node (node (lf 10000375941) (lf 963870381587218484) (lf 10000375941) (lf 10000375941)) (node (lf 9076626847213796245654) (lf 9150666034429723279432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 90169349013516) (lf 15504023779) (lf 15504023779)) (lf 94560953106439)) (node (node (lf 10537312389) (lf 1144031961552699444) (lf 10537312389) (lf 10537312389)) (node (lf 55531042021443) (lf 1130494775062216712) (lf 55531042021443) (lf 55531042021443)) (node (lf 2023669) (lf 12752191550) (lf 2023669) (lf 2023669)) (lf 918820090991247388)) (node (node (lf 2214846491) (lf 963875879145439290) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 1130512368456482842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3187075) (lf 8855473069064303984668)) (node (node (lf 1417261) (lf 7822338327135587500096) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 138002266783818) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490121) (lf 125359358771240))) (node (node (node (lf 13422895236) (lf 7114014772) (lf 13422895236) (lf 13422895236)) (node (lf 483357) (lf 1117015867118256212) (lf 483357) (lf 483357)) (node (lf 13208400242012121219142) (lf 104463537258516) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 119852807651339)) (node (node (lf 10805764233) (lf 1144039658134208564) (lf 10805764233) (lf 10805764233)) (node (lf 125907840311429) (lf 1130493675819008012) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040053) (lf 118760007204926) (lf 2040053) (lf 2040053)) (lf 1008906382558543900)) (node (node (lf 123708011454621) (lf 109958276907066) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713566560397) (lf 16442982432) (lf 112713566560397) (lf 112713566560397)) (lf 3293449) (lf 1144008871808172072)) (node (node (lf 1450155) (lf 9150548936441364922432) (lf 1450155) (lf 1450155)) (node (lf 119311441764553) (lf 138001863278660) (lf 119311441764553) (lf 119311441764553)) (lf 3318163) (lf 1035922479140732972))) (node (node (node (lf 918828892453707908) (lf 918844280247222324) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953575607) (lf 1035947768177016922) (lf 12953575607) (lf 12953575607)) (node (lf 62129856929895) (lf 93468823470106) (lf 62129856929895) (lf 62129856929895)) (lf 131948912001035)) (node (node (lf 828750302433935496) (lf 1035927976698921014) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 127008023044291) (lf 1130494775867523092) (lf 127008023044291) (lf 127008023044291)) (lf 16712130775) (lf 7379562406379015110684)) (node (node (lf 29140078370853) (lf 123159932780602) (lf 29140078370853) (lf 29140078370853)) (node (lf 12396576851988690042896) (lf 1130511269750145062) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326231) (lf 109955995090984)) (node (node (lf 11216124835161333661712) (lf 8043735289215570313288) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9150593986187843240136) (lf 2007120) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3457387) (lf 1080958476085575724))))) (node (node (node (node (node (lf 548869) (lf 8855301941074556616748) (lf 548869) (lf 548869)) (node (lf 132504104607917) (lf 9150539933640156676168) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126020867820241098) (lf 16846094424) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3457393)) (node (node (lf 1140957193) (lf 1026930672914726964) (lf 1140957193) (lf 1140957193)) (node (lf 1581121) (lf 9372026973210245202010) (lf 1581121) (lf 1581121)) (node (lf 69826438324327) (lf 108862389141536) (lf 69826438324327) (lf 69826438324327)) (lf 1035945568885194763)) (node (node (lf 972878685320413320) (lf 7896071254737473241142) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 126458200121538) (lf 137998642167828) (lf 126458200121538) (lf 126458200121538)) (lf 16577781975) (lf 8412580074508629049372)) (node (node (lf 125905692565637) (lf 1117012562409111610) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 137999850127398) (lf 6107603027) (lf 6107603027)) (lf 3277089) (lf 7114014760))) (node (node (node (lf 1409359877) (lf 1144037462198173740) (lf 1409359877) (lf 1409359877)) (node (lf 11437260579116744491030) (lf 1144037464077221960) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12913288357382309134366) (lf 96766150443016) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3416479)) (node (node (lf 12013707411) (lf 1026937269984591924) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 9150666050922397696102) (lf 13624713411) (lf 13624713411)) (node (lf 16175186096) (lf 828759099868315690) (lf 16175186096) (lf 16175186096)) (lf 7379472334386467536924)) (node (node (lf 18143888187405) (lf 9371909859828724056118) (lf 18143888187405) (lf 18143888187405)) (node (lf 118760746303684) (lf 16442900502) (lf 118760746303684) (lf 118760746303684)) (lf 2007261) (lf 8486457122796149047324)) (node (node (lf 22542605918217) (lf 1144046255204073530) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531270608053633044) (lf 1130511270421233712) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522871) (lf 1080976068271767592))) (node (node (node (lf 13221798021) (lf 1080963973643681844) (lf 13221798021) (lf 13221798021)) (node (lf 16711688377) (lf 981896876067078220) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 882806691430170636) (lf 1876069) (lf 1876069)) (lf 94561892663307)) (node (node (lf 1237015) (lf 1117012562409111604) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 1130507969201946632) (lf 125907571876035) (lf 125907571876035)) (node (lf 2056439) (lf 108863999836230) (lf 2056439) (lf 2056439)) (lf 1026906483658752028)) (node (node (lf 4228112411) (lf 105560230330426) (lf 4228112411) (lf 4228112411)) (node (lf 119860459299010) (lf 1130534358689366042) (lf 119860459299010) (lf 119860459299010)) (lf 3260675) (lf 94561490010152)) (node (node (lf 24741897609229) (lf 8855355995265201438784) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108004270019068054) (lf 1130511271360757822) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178833) (lf 139646433312808))) (node (node (node (lf 1155085) (lf 918839882200645684) (lf 1155085) (lf 1155085)) (node (lf 434205) (lf 1080980466318524500) (lf 434205) (lf 434205)) (node (lf 1108016365720846534) (lf 93468555034646) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 136347495333899)) (node (node (lf 14564139159) (lf 131948912394292) (lf 14564139159) (lf 14564139159)) (node (lf 8412670170696942895236) (lf 1130500272888872972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121147495) (lf 13288210502) (lf 8121147495) (lf 8121147495)) (lf 918820090991296540)) (node (node (lf 2886000675) (lf 123158993141818) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 138001058660388) (lf 5436465227) (lf 5436465227)) (lf 3162383) (lf 112155286732840)) (node (node (lf 1564843) (lf 1035951072483262528) (lf 1564843) (lf 1564843)) (node (lf 136903762043081) (lf 138001997496390) (lf 136903762043081) (lf 136903762043081)) (lf 3424613) (lf 819749694074175532)))) (node (node (node (node (lf 548883) (lf 1008916279237083180) (lf 548883) (lf 548883)) (node (lf 3691405347) (lf 963880278534307912) (lf 3691405347) (lf 3691405347)) (node (lf 14832853197) (lf 138004682096734) (lf 14832853197) (lf 14832853197)) (lf 3424627)) (node (node (lf 2214731785) (lf 1117002666804314164) (lf 2214731785) (lf 2214731785)) (node (lf 106115691389105) (lf 139653010145386) (lf 106115691389105) (lf 106115691389105)) (node (lf 13503584177088541573198) (lf 91270471270436) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 85765396955164)) (node (node (lf 85232590831888008332066826) (lf 7822320307239519846454) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 40136939708425) (lf 1130488178931875862) (lf 40136939708425) (lf 40136939708425)) (lf 206716307161176) (lf 9150449837458353291292)) (node (node (lf 125355869642884) (lf 15033253946) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698586323) (lf 1130500274902138922) (lf 14698586323) (lf 14698586323)) (lf 3260711) (lf 900825483422728232))) (node (node (node (lf 2483134469) (lf 8855473077860397006892) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503480342) (lf 9150611991234194735176) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101296800) (lf 12349145096) (lf 15101296800) (lf 15101296800)) (lf 3441023)) (node (node (lf 1220629) (lf 1144030862041055284) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 9372063014101892137072) (lf 14161600707) (lf 14161600707)) (node (lf 974947) (lf 11409162282) (lf 974947) (lf 974947)) (lf 1008900885000323100)) (node (node (lf 88521223397517) (lf 1144014369366818870) (lf 88521223397517) (lf 88521223397517)) (node (lf 118760746287240) (lf 1130493676758532122) (lf 118760746287240) (lf 118760746287240)) (lf 1720444884563640414) (lf 981870487788011548)) (node (node (lf 1400875) (lf 7896107289032050409536) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 138000521101360) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3350935) (lf 116555346772008))) (node (node (node (lf 581639) (lf 112155286782004) (lf 581639) (lf 581639)) (node (lf 3959840795) (lf 8855473095452583051340) (lf 3959840795) (lf 3959840795)) (node (lf 125909316706469) (lf 108861046964236) (lf 125909316706469) (lf 125909316706469)) (lf 1144008871808172043)) (node (node (lf 84023517546408279781031942) (lf 15033253940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747322053) (lf 137997836746760) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056419) (lf 14497022040) (lf 2056419) (lf 2056419)) (lf 1116978477548339228)) (node (node (lf 6375858207) (lf 918844280247222330) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 1130500274231050272) (lf 44535388921869) (lf 44535388921869)) (lf 3482023) (lf 981879282806915112)) (node (node (lf 95119232770189) (lf 8412670166292385923136) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 1130522266477199422) (lf 1777753) (lf 1777753)) (lf 3490133) (lf 900814488306352172))) (node (node (node (lf 81000834017453136398098442) (lf 123158187737140) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 69823350956091) (lf 1080987070233444438) (lf 69823350956091) (lf 69823350956091)) (node (lf 61030076801067) (lf 107762206408726) (lf 61030076801067) (lf 61030076801067)) (lf 105557411708939)) (node (node (lf 12416360585) (lf 1144046255204073524) (lf 12416360585) (lf 12416360585)) (node (lf 56630687899719) (lf 137998105296908) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800663) (lf 118760812511306) (lf 8523800663) (lf 8523800663)) (lf 123155771768860)) (node (node (lf 15235063971) (lf 1035944469373550650) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 16845668388) (lf 5302214727) (lf 5302214727)) (lf 3293455) (lf 125351036878888)) (node (node (lf 1958079) (lf 1116998268758081600) (lf 1958079) (lf 1958079)) (node (lf 15101272277) (lf 138002265931850) (lf 15101272277) (lf 15101272277)) (lf 3408231) (lf 918828887084318764)))) (node (node (node (node (lf 1335429) (lf 9371864818334892130348) (lf 1335429) (lf 1335429)) (node (lf 100067571941522) (lf 8486484168583169130568) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101304989) (lf 828752500516749320) (lf 15101304989) (lf 15101304989)) (lf 3408249)) (node (node (lf 5436088337) (lf 123158993141812) (lf 5436088337) (lf 5436088337)) (node (lf 869299194036617376) (lf 8855473108646722584676) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114718439) (lf 7969786163542802956324) (lf 17114718439) (lf 17114718439)) (lf 954848888546983964)) (node (node (lf 10470252690) (lf 900819988146356278) (lf 10470252690) (lf 10470252690)) (node (lf 44535120437257) (lf 1130496975025029142) (lf 44535120437257) (lf 44535120437257)) (lf 136905708437720) (lf 1008916278163341340)) (node (node (lf 10846928731713944436742) (lf 125351439925306) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14430134467) (lf 1130514568553513002) (lf 14430134467) (lf 14430134467)) (lf 3195179) (lf 105560230330408))) (node (node (node (lf 10000343173) (lf 864791188308672564) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669479) (lf 1080973869248757832) (lf 135802102669479) (lf 135802102669479)) (node (lf 6913040483) (lf 118756383326216) (lf 6913040483) (lf 6913040483)) (lf 85765396856843)) (node (node (lf 10537312403) (lf 1035945568885194804) (lf 10537312403) (lf 10537312403)) (node (lf 8338874188302428700867) (lf 1130488177992351752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811059) (lf 111062486171696) (lf 811059) (lf 811059)) (lf 85765799706652)) (node (node (lf 990879889489084556) (lf 900825483422728250) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979607107) (lf 138001058578458) (lf 58829979607107) (lf 58829979607107)) (lf 1148555360443678910) (lf 1117015863360159772)) (node (node (lf 10994736881380184383498) (lf 8486403099391829803072) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 52232775720983) (lf 1130534360165761072) (lf 52232775720983) (lf 52232775720983)) (lf 3293511) (lf 119853881704488))) (node (node (node (lf 9740205138888510980100) (lf 15032860724) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 532539) (lf 1026943874570682452) (lf 532539) (lf 532539)) (node (lf 134155788124324) (lf 93468420816916) (lf 134155788124324) (lf 134155788124324)) (lf 105557411659787)) (node (node (lf 10805764245) (lf 125351439925300) (lf 10805764245) (lf 10805764245)) (node (lf 125907571875973) (lf 1130534357481406472) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859763) (lf 108864402407486) (lf 1859763) (lf 1859763)) (lf 7822239228152575868956)) (node (node (lf 1297071879269629968) (lf 123158724673594) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1495239061920104460) (lf 137999447359520) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3211529) (lf 94565113888808)) (node (node (lf 96768634470540) (lf 1008923977160769600) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526426865737) (lf 1130534361105285182) (lf 66526426865737) (lf 66526426865737)) (lf 3391835) (lf 981879282806980652))) (node (node (node (lf 94568470126724) (lf 1080969471201902644) (lf 94568470126724) (lf 94568470126724)) (node (lf 11732696719620923932702) (lf 1035951074228093018) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1630363545428901930) (lf 118757322850326) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 126450682773515)) (node (node (lf 14563942537) (lf 954863182198292534) (lf 14563942537) (lf 14563942537)) (node (lf 98531217821735768226848774) (lf 1130488178797658132) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986667575) (lf 130856380121176) (lf 7986667575) (lf 7986667575)) (lf 1080949679992553500)) (node (node (lf 15235113123) (lf 123159664312378) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 138001058676774) (lf 7449731143) (lf 7449731143)) (lf 3227927) (lf 136347495333928)) (node (node (lf 62125695639569) (lf 8043699260418551283784) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101272265) (lf 16845979722) (lf 15101272265) (lf 15101272265)) (lf 3359083) (lf 1026915279751823404)))) (node (node (node (node (lf 1597603) (lf 9371900847131911159852) (lf 1597603) (lf 1597603)) (node (lf 1387137825643986964) (lf 1035951073020133448) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 7969741112153366380552) (lf 69825364451415) (lf 69825364451415)) (lf 3506553)) (node (node (lf 1812111379) (lf 1080976068271767604) (lf 1812111379) (lf 1812111379)) (node (lf 106115221553312) (lf 1144039658134257764) (lf 106115221553312) (lf 106115221553312)) (node (lf 202317723713616) (lf 7969786164642314584102) (lf 202317723713616) (lf 202317723713616)) (lf 1144000075715117084)) (node (node (lf 14631002258) (lf 9371864823832450269238) (lf 14631002258) (lf 14631002258)) (node (lf 119310502125765) (lf 1130512368188047382) (lf 119310502125765) (lf 119310502125765)) (lf 136905573990584) (lf 9150485866255372320796)) (node (node (lf 127005875298467) (lf 1117019159478976570) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972254741) (lf 16845717546) (lf 48933972254741) (lf 48933972254741)) (lf 3211569) (lf 1026930672914726952))) (node (node (node (lf 11074117765) (lf 981884780365135924) (lf 11074117765) (lf 11074117765)) (node (lf 9076653868811560468630) (lf 9372026963314640552008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 828755799320117260) (lf 15369789635) (lf 15369789635)) (lf 94560953106443)) (node (node (lf 14295474325) (lf 123159932780596) (lf 14295474325) (lf 14295474325)) (node (lf 46734412161093) (lf 1130496974085505032) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056437) (lf 891820490707484740) (lf 2056437) (lf 2056437)) (lf 954848888547082268)) (node (node (lf 2214846487) (lf 981890277923356730) (lf 2214846487) (lf 2214846487)) (node (lf 120410282221763) (lf 1130514567479771162) (lf 120410282221763) (lf 120410282221763)) (lf 3195139) (lf 9371981903129110954012)) (node (node (lf 26941055131685) (lf 7896125303430559924288) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441649815) (lf 16845832286) (lf 119311441649815) (lf 119311441649815)) (lf 3195211) (lf 15033253928))) (node (node (node (lf 106507) (lf 131948912001076) (lf 106507) (lf 106507)) (node (lf 532533) (lf 1144037464882528340) (lf 532533) (lf 532533)) (node (lf 13208400242012121219110) (lf 108861583835156) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 15032811527)) (node (node (lf 12416458903) (lf 126450951569460) (lf 12416458903) (lf 12416458903)) (node (lf 125908377182341) (lf 1103473177566429196) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007269) (lf 108864805060676) (lf 2007269) (lf 2007269)) (lf 8486322014807327686684)) (node (node (lf 15101075617) (lf 1080973869248479290) (lf 15101075617) (lf 15101075617)) (node (lf 120960038027460) (lf 1130534359092019232) (lf 120960038027460) (lf 120960038027460)) (lf 3178765) (lf 100059182432296)) (node (node (lf 1450151) (lf 1008926176184057920) (lf 1450151) (lf 1450151)) (node (lf 136903762043093) (lf 134703328510020) (lf 136903762043093) (lf 136903762043093)) (lf 3342687) (lf 94565113954348))) (node (node (node (lf 253969) (lf 954873077803057204) (lf 253969) (lf 253969)) (node (lf 140200686117047) (lf 8855473103149164445786) (lf 140200686117047) (lf 140200686117047)) (node (lf 69826572574827) (lf 107762474844186) (lf 69826572574827) (lf 69826572574827)) (lf 136347495383051)) (node (node (lf 972865490509791368) (lf 100062672142390) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117661167575234) (lf 1130496974890811412) (lf 117661167575234) (lf 117661167575234)) (lf 16712130743) (lf 7527136358968959959068)) (node (node (lf 55528357437477) (lf 1026940568519524410) (lf 55528357437477) (lf 55528357437477)) (node (lf 101553901283135817486237712) (lf 1130512369261789222) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195163) (lf 117653516009512)) (node (node (lf 11216124835161333628944) (lf 1008922878185996360) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 52232909840411) (lf 2056272) (lf 52232909840411) (lf 52232909840411)) (lf 3285391) (lf 1144008871808286764))))) (node (node (node (node (node (lf 155659) (lf 9371810775139363586092) (lf 155659) (lf 155659)) (node (lf 131954281685164) (lf 8043744296414825070664) (lf 131954281685164) (lf 131954281685164)) (node (lf 1126020867820241050) (lf 1130534362850115672) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3482023)) (node (node (lf 2214731789) (lf 1035937872303685684) (lf 2214731789) (lf 2214731789)) (node (lf 4362592289) (lf 1080990369439416422) (lf 4362592289) (lf 4362592289)) (node (lf 61030076833871) (lf 118757993938976) (lf 61030076833871) (lf 61030076833871)) (lf 1144039658134208523)) (node (node (lf 1269787) (lf 8043645207327418089526) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 16442884116) (lf 1646665) (lf 1646665)) (lf 16577781943) (lf 8486367050803601473564)) (node (node (lf 94569074278532) (lf 1144034160575987770) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107619411) (lf 16443031590) (lf 6107619411) (lf 6107619411)) (lf 3162407) (lf 131948912001064))) (node (node (node (lf 2483101701) (lf 9150611975841031946284) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578662) (lf 8486529204579442917448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658223678075989245982) (lf 882806691161735176) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359103)) (node (node (lf 14161191059) (lf 1035944469373550644) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 9372063008604333998182) (lf 14161584323) (lf 14161584323)) (node (lf 16175186096) (lf 96768432144426) (lf 16175186096) (lf 16175186096)) (lf 7527046286976412385308)) (node (node (lf 2214830101) (lf 9371927874227233570870) (lf 2214830101) (lf 2214830101)) (node (lf 972888033719779464) (lf 16845553686) (lf 972888033719779464) (lf 972888033719779464)) (lf 16779215068) (lf 954848890023739420)) (node (node (lf 26940786663433) (lf 1144050653250650170) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522401300) (lf 1130512369932877872) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3391803) (lf 1117004865827602472))) (node (node (node (lf 73735) (lf 1144014369366392884) (lf 73735) (lf 73735)) (node (lf 136352328261814) (lf 8855419052257054507084) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848542276) (lf 909828289194442764) (lf 195719848542276) (lf 195719848542276)) (lf 864785690750451719)) (node (node (lf 10256632915856606773254) (lf 1144034160575987764) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023651) (lf 13289062470) (lf 2023651) (lf 2023651)) (lf 1035913683047710748)) (node (node (lf 6375596059) (lf 1080969471201902650) (lf 6375596059) (lf 6375596059)) (node (lf 14631395522) (lf 1130493677161185312) (lf 14631395522) (lf 14631395522)) (lf 3285391) (lf 94561892663336)) (node (node (lf 26941055082509) (lf 9371864829330008408128) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076770979996205891734) (lf 1130512370872401982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244369) (lf 819749693805723692))) (node (node (node (lf 80999653353768227677749252) (lf 954868679756480564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 368669) (lf 1144030862041235540) (lf 368669) (lf 368669)) (node (lf 1108016365720846502) (lf 96767089967126) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 139646432870411)) (node (node (lf 10805747849) (lf 136347495776308) (lf 10805747849) (lf 10805747849)) (node (lf 8412670172895966150788) (lf 1130507969470382092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121147479) (lf 118760544075846) (lf 8121147479) (lf 8121147479)) (lf 954848888547131420)) (node (node (lf 11208532131) (lf 112157300195386) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 1130507971080994852) (lf 5436465223) (lf 5436465223)) (lf 3211535) (lf 116553870114856)) (node (node (lf 1958059) (lf 1117015865776078912) (lf 1958059) (lf 1958059)) (node (lf 14564384969) (lf 138001997611078) (lf 14564384969) (lf 14564384969)) (lf 3457381) (lf 9371765739143089799212)))) (node (node (node (node (lf 548899) (lf 8412616112101741101100) (lf 548899) (lf 548899)) (node (lf 3691405331) (lf 8855401035659521736776) (lf 3691405331) (lf 3691405331)) (node (lf 14832853149) (lf 16443621486) (lf 14832853149) (lf 14832853149)) (lf 3473779)) (node (node (lf 3288473609) (lf 1144024264971190324) (lf 3288473609) (lf 3288473609)) (node (lf 106115691389089) (lf 1117024664016584816) (lf 106115691389089) (lf 106115691389089)) (node (lf 140203907735783) (lf 828755800930730020) (lf 140203907735783) (lf 140203907735783)) (lf 85765799608348)) (node (node (lf 85232590957989897477251082) (lf 7896107283534492270646) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933703852103) (lf 1130491477466808342) (lf 48933703852103) (lf 48933703852103)) (lf 25233924214) (lf 9371810766343270563868)) (node (node (lf 1368103) (lf 131956428636218) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 138001058709546) (lf 14295916739) (lf 14295916739)) (lf 3309863) (lf 918839882200645672))) (node (node (node (lf 4630618117) (lf 9371981911925203976236) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 1035937872572366920) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101264032) (lf 107761266884616) (lf 15101264032) (lf 15101264032)) (lf 3473791)) (node (node (lf 46732801187861) (lf 981902372551442484) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235342531) (lf 1130480481410842632) (lf 15235342531) (lf 15235342531)) (node (lf 974931) (lf 118758665027626) (lf 974931) (lf 974931)) (lf 8412490002516081475612)) (node (node (lf 86322065875085) (lf 9150666024534118629430) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 1130494776270176282) (lf 1663051) (lf 1663051)) (lf 1720444884563640382) (lf 1035951070067343388)) (node (node (lf 58827831877675) (lf 8043681241621995257920) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002017000365523092) (lf 138000521216048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162439) (lf 1080980466318344232))) (node (node (node (lf 1122313) (lf 116553870164020) (lf 1122313) (lf 1122313)) (node (lf 3959775259) (lf 9371981929517390020684) (lf 3959775259) (lf 3959775259)) (node (lf 134155788370116) (lf 118756651761676) (lf 134155788370116) (lf 134155788370116)) (lf 100059182432267)) (node (node (lf 12282159251) (lf 131956428636212) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 137997836861448) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056403) (lf 1507422) (lf 2056403) (lf 2056403)) (lf 1144000075715215388)) (node (node (lf 1318945) (lf 954873077803057210) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 1130507970812559392) (lf 42336231399437) (lf 42336231399437)) (lf 3514795) (lf 123156845396008)) (node (node (lf 97318390243469) (lf 8486457142587358347328) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603593) (lf 138001460740158) (lf 48934106603593) (lf 48934106603593)) (lf 3359063) (lf 918828887084269612))) (node (node (node (lf 95118293049477) (lf 1026926274868150324) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823350956087) (lf 1117015867252473942) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076604459) (lf 108861718052886) (lf 61030076604459) (lf 61030076604459)) (lf 15032860679)) (node (node (lf 14563844233) (lf 864791188308705334) (lf 14563844233) (lf 14563844233)) (node (lf 56630687883331) (lf 16442818572) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523800631) (lf 130855440597066) (lf 8523800631) (lf 8523800631)) (lf 1026906483658801180)) (node (node (lf 12013854883) (lf 116555346772026) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1130534359360454692) (lf 6375989323) (lf 6375989323)) (lf 3326223) (lf 126450682724392)) (node (node (lf 1450033) (lf 1144019866924957760) (lf 1450033) (lf 1450033)) (node (lf 136903762026697) (lf 1130522267282505802) (lf 136903762026697) (lf 136903762026697)) (lf 3424615) (lf 954857684640153644)))) (node (node (node (node (lf 1597573) (lf 1008922876306948140) (lf 1597573) (lf 1597573)) (node (lf 3557187621) (lf 8855419050058031251528) (lf 3557187621) (lf 3557187621)) (node (lf 14832804045) (lf 7969732104954111623176) (lf 14832804045) (lf 14832804045)) (lf 3424633)) (node (node (lf 5436219409) (lf 1026932871938015284) (lf 5436219409) (lf 5436219409)) (node (lf 106115624272048) (lf 9150621013826612281444) (lf 106115624272048) (lf 106115624272048)) (node (lf 139654084813030) (lf 96768029491236) (lf 139654084813030) (lf 139654084813030)) (lf 123155771621404)) (node (node (lf 119857237680274) (lf 9150485880549023481910) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933703852041) (lf 1130500273559961622) (lf 48933703852041) (lf 48933703852041)) (lf 136905708437688) (lf 8412616103305648078876)) (node (node (lf 10847144904496058220550) (lf 1080989262411497530) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430134419) (lf 138000118448170) (lf 14430134419) (lf 14430134419)) (lf 3244331) (lf 1080969471201902632))) (node (node (node (lf 11074084997) (lf 900819985864507444) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925158) (lf 1117002666804592712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 81373255860236) (lf 7181475939) (lf 7181475939)) (lf 85765799510027)) (node (node (lf 14295408787) (lf 117654858416180) (lf 14295408787) (lf 14295408787)) (node (lf 1613893) (lf 1130491476527284232) (lf 1613893) (lf 1613893)) (node (lf 679987) (lf 11811815472) (lf 679987) (lf 679987)) (lf 864776894657495068)) (node (node (lf 990878240020267148) (lf 918839882200645690) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99739700883462732043010058) (lf 1130507970409906202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140204511772862) (lf 9371972895929856196636)) (node (node (lf 10994736881380117200906) (lf 900825485704495168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106488855) (lf 134702926594110) (lf 48934106488855) (lf 48934106488855)) (lf 3342663) (lf 1080983764853276712))) (node (node (node (lf 79791760605864921497911300) (lf 125351036928052) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 483381) (lf 123159530258516) (lf 483381) (lf 483381)) (node (lf 1892455) (lf 96766955749396) (lf 1892455) (lf 1892455)) (lf 112155286732811)) (node (node (lf 10134659209) (lf 1080989262411497524) (lf 10134659209) (lf 10134659209)) (node (lf 125908377247941) (lf 1130485979237498892) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728691) (lf 111063425695806) (lf 1728691) (lf 1728691)) (lf 7896026204447548293148)) (node (node (lf 12953329821) (lf 1026930672914726970) (lf 12953329821) (lf 12953329821)) (node (lf 1495237412451287052) (lf 1130522264463933472) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227913) (lf 1080958476085461032)) (node (node (lf 95119165653132) (lf 8412679173491640680512) (lf 95119165653132) (lf 95119165653132)) (node (lf 1549287205854937160) (lf 1130512371275055172) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3473755) (lf 123156845461548))) (node (node (node (lf 112160656171140) (lf 1116998268757737524) (lf 112160656171140) (lf 112160656171140)) (node (lf 11732696719620923899934) (lf 123159932911706) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1630361895557480490) (lf 130851950936086) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 7114014727)) (node (node (lf 14564139169) (lf 981884780365168694) (lf 14564139169) (lf 14564139169)) (node (lf 118210990497987) (lf 1130491477332590612) (lf 118210990497987) (lf 118210990497987)) (lf 17114800375) (lf 1116978477548388380)) (node (node (lf 8338730055520019054755) (lf 1035945568885194810) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (lf 3277079) (lf 139646432870440)) (node (node (lf 11215908654132547092496) (lf 1008918480139419720) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16711950553) (lf 1130534361910591562) (lf 16711950553) (lf 16711950553)) (lf 3391851) (lf 1035922479140782124)))) (node (node (node (node (lf 106663500726404) (lf 8486484153190006341676) (lf 106663500726404) (lf 106663500726404)) (node (lf 1499191) (lf 123158724952136) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 91268592222216) (lf 69825364451407) (lf 69825364451407)) (lf 3539321)) (node (node (lf 1812127763) (lf 1144026463994478644) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 9372026978707803340900) (lf 1597507) (lf 1597507)) (node (lf 202317723713584) (lf 96768163708966) (lf 202317723713584) (lf 202317723713584)) (lf 774704901304713244)) (node (node (lf 1286173) (lf 1008922876978036790) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 1130514567211335702) (lf 110514274869385) (lf 110514274869385)) (lf 2089211) (lf 9371846795140289593372)) (node (node (lf 15503646887) (lf 1144040757645852730) (lf 15503646887) (lf 15503646887)) (node (lf 1531272257522516036) (lf 1130534359763107882) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3309873) (lf 954875276826345512))) (node (node (node (lf 13221601413) (lf 123157516566580) (lf 13221601413) (lf 13221601413)) (node (lf 12953526455) (lf 1008922878454431820) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 93467883945996) (lf 15369789603) (lf 15369789603)) (lf 112155286634503)) (node (node (lf 14295408773) (lf 1026940568519524404) (lf 14295408773) (lf 14295408773)) (node (lf 55530505183301) (lf 1103478674856214536) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007267) (lf 909834889216999492) (lf 2007267) (lf 2007267)) (lf 963856087936040988)) (node (node (lf 4228128799) (lf 123158187737146) (lf 4228128799) (lf 4228128799)) (node (lf 119860459299010) (lf 137999044706330) (lf 119860459299010) (lf 119860459299010)) (lf 3219847) (lf 1080949679992946716)) (node (node (lf 3288703019) (lf 1008918479602548800) (lf 3288703019) (lf 3288703019)) (node (lf 118211661586583) (lf 2007224) (lf 118211661586583) (lf 118211661586583)) (lf 3375437) (lf 131956428636200))) (node (node (node (lf 221195) (lf 136347495383092) (lf 221195) (lf 221195)) (node (lf 532525) (lf 1035944469642133588) (lf 532525) (lf 532525)) (node (lf 13208400238163494748198) (lf 9932767252) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 15032811531)) (node (node (lf 14563942551) (lf 1080990361923141684) (lf 14563942551) (lf 14563942551)) (node (lf 8412670172896167502018) (lf 1130494775330652172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007253) (lf 13153992772) (lf 2007253) (lf 2007253)) (lf 819740901202378780)) (node (node (lf 1335331) (lf 1117002666804314170) (lf 1335331) (lf 1335331)) (node (lf 120960038027404) (lf 1130494776941264932) (lf 120960038027404) (lf 120960038027404)) (lf 3195149) (lf 3892740136)) (node (node (lf 1564849) (lf 8855419045659984740416) (lf 1564849) (lf 1564849)) (node (lf 14564384981) (lf 16443277380) (lf 14564384981) (lf 14564384981)) (lf 3514795) (lf 1080958476085526572))) (node (node (node (lf 253963) (lf 963880277192015924) (lf 253963) (lf 253963)) (node (lf 17114341567) (lf 9371981937213971415130) (lf 17114341567) (lf 17114341567)) (node (lf 62129856929871) (lf 108861986488346) (lf 62129856929871) (lf 62129856929871)) (lf 139646432919563)) (node (node (lf 972878685320429716) (lf 1116992771199549494) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 126457260597442) (lf 1130500273425743892) (lf 126457260597442) (lf 126457260597442)) (lf 17114783975) (lf 7822284264148849655836)) (node (node (lf 55528894308389) (lf 1035947767908483130) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396716465226540187664) (lf 1130514568285077542) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3178785) (lf 119852807700520)) (node (node (lf 12953460909) (lf 8412670170690432434248) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275530) (lf 138004682096720) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309935) (lf 7822284272944942678060))))))
set_option maxRecDepth 524288 in
private def p20958 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50e5a5813b027a2cc40c68b1480ff03a403f807d182207946ad81431b0e2af40d3859c8287063c0258521099a131428f846f0286069c0c8cd7f0eb6115c235847d1a3e34720a1c52115662b2c0a18347156a006c6a340e99822012c0f28233105e06440fd81a7091603cc0748ab3157a2ac403081650136031c2bb85fd1b12120a245c1fb034e30440c781e51b06122c55e8d9f0a7d122e0fd81a31b0606444178c110466012c0f280ed09162d845888af900c2059404d85478a8e120a245c1e50916018402e8d6915c1122e6c18191182208cc02581e509162c546d280c70aee17f42b5808306e20dd43e2448b806e148c0768d83032220bc6088233009614840b28d69030e04e400c811b090617f42bb8b27018e027c04d8af48907012c2b5858d0106122c0cd41fb905e30440c7804b0a4213342628d7f0eaa18f4235847d0912347c6a98ded1baa024c07981fa832320bc608818f0a421334262851f043e0a0c142828f032235fc3aa863d0c7611ac6ea80931a3e07ee2378b528323147c10f8283051e0a140f281a303222b245ce804b00c207ec23e84830366020c6b9859483f701840258d9103f612242cd81b30c42164a564c0891bae024c56c8d69168d20be28f87fd0b0f095c3f145438b0e2b6c570453f8096304403080830ad2150c2c585670a7e16540b285210a3e133426281b308de2b2c5648d1f08b211ac417819b08fa087c6c8828505051f162908b951a3e2e4a29dc04b010615a42a1858b0aca14ec2cd851f02ca36b46ac8d7d08ae087c6c082830f8a0a1424081fc9be318442c54def811e02245574ded811e37542378aca9bd7068c0d38ab88b0f071c0e08b608467147c1198d5b05060a140f2858701c2375a2c3c18d1b16161c5a580e101b22af457e81551ba22bde2c185578c22155a2c3c0e101b2161c29d85530afe055455b8dd115ed161e025851f0aca161c041837106ea2b240d38dad090e122c3e24ac98a422b2c68f8ac89ba3012c0d38dd09bd311bc5bf4de783d22e226f2c11f02a1378e5bf8d1f16f937861b58b82819b01240418d970199377e0798aba9bbb0ee45c24ddb812e020a6ecc5211a3e2f926ebc093011e2ada6eac1e50126023c5a580f3157916760f28d4701462bf46b6811f0096147c1478d7b05062b8410f802b00ce15742af853b0a7e161c2ce819903f211ec24088309ba704f40a18b2a95b706f456d4dd1804a014a6e7cb7f08b22f8a6e6c6230abd354e6a981f89b9714845978b3d08b2347c59d4d61897235842f04dc9890211ec5414dbd9b7a370a6e3c5890c4616526cacd950b15371623e8a7e9a3b2dfc5658dad011e34726e1c03300e9370623e873c9b7f147c4cf847d133536f629180db1b77035c0994db98a4600cc01a81369b1f20bc23e882c8b6b0dc41ba8be28a9716dc041854b0add15262c3858f0a7615242a985b51b1d36de2a18db58ad2020a6d9c0830aca15a429d85430aa616c46c7cd8f00ad36c630885b09b5f012c0268b7c9b5b05940cb4dab9af62d326d4cba91a3e2e9a6d3cd1f17cd369604c809f1a8e2cc26d1cb3b1a3e2cf26d0c0530002031a6c8cd91010518ee28f87550eb618ec2448d549b3f0dac5664d9d8c4616726cdcd970105364e6c980829b3318442ba4d978aea365630885689b27151c2b54d918ada07ec2cfc5490b3d363e00282f29b1b11bc58f4d8b80be01845984d89812e023c5664d879662050c58a4d4d826235326c2c6210ae5360e049809716a9360628f81af0f1612143c14d7f8a3e1d543ad84850ea5353e6a78b5c8a8f151c2bb80c69afb012c28f80831aaa15a414285430506162c10f81949ac7358c2c34d7b825a35b26bcc6210b0d35de0f281d48b5f18842d74d7586ce01340a380830aca14ec2e2837a9ae7188c2b34d7182a235be0418d519aa215fa6b6c521023135ae2b2853b0afe054a6b4c03d0a46061c03a801901da351c0994d67818e014c6b2c5731ac718842a94d618c5218226afc0f315a917de31285f69abb163c04185490ad906362908d568313062400a818c9ab7147c119828f050535660b281949aaf02a408e4d5583ee354e041859b1aa318842b24d4f812a2ffa6a6c03b00e9352e290837306de35265f58d1f17ed1816317849f0a9b15343024d478a42047267fc4e319fd169626f82cd082e0ea22a8c5510b4905c60b7817109b1351626d83ef0a29350e2e685110a9f153c30e4d4181a208ea2d0c6250b4134fe27e84db0482146269ec7f504ae1f6269dc4e30a2134e60b6801e9a6f18a42d14d35817a04ca699c4df07160f7c20c80bd075534c61c283a09a5f10342934d2d8d5e09943ec460d8c1a12e2695c51f09ee14d22e9c6290ba534a626d85148b9f18a42e7444f89ba113a693c3cf1a4b0e0c1cf4d238026006c1704d2185560cfa68fc2ab068d34760fc85870c42166a68dc51f0a4d34662fe857682db05ac0b684d88787141417f83c29a2f131c26983c48a3713e428d451d89b6147268ac4db09ee1462689c51f1345344631085c49a1f13141e2897887930f2426483c29a1b2b2c1fe8ace9a17133c2608d098836149a683c50f0892341630a85e38c4a178a681c4130a4d3406198840299ff143c2978cfd8c26189e314862699f7134c264846903d61192536ca5907a229b267cc4e90a2133de1c78391003d) (ReplayFast.packedGroup 6 0x14ee0d3853a850f0ff45f68bf70a3e0944295828703ba3812143c3fd050e2fda70cc46b1b9e267a70bcbed17ee147c0f281db1792129c5d4852b0936092c4d24e05894e2ea424d89a49b6f148c28f8e04850f09440a3852b04f20ff45bf828704462d4c70680dd177506fe24b8499037e354a5ebcbd718152e961b2804705422e925edc047174b0c441794b7b808e0dcc6db8b7a95cb023c0428ae496f7011c2d8858b05e60c345bd8ba502ca069c0cb4bd783d607841fe814700be011c290851f1c32387c68f8343068e0d241528e2308ae125c24c8bd717062eb45f28bdb034e023c1b98029061a385c0414bd7828e017c023809106d235d40418bd70aca0c5431085c506f9388e0a3805f1c462e0c5d68be517b6069c04783731b670c346d94e23828e017c023809106d235d45be8ba702ca38860d38d5c9c3f011c28f8bed17522dfc048836902ca069c0418d5d0aca115c31084970b3612640df81f89c33079c1fe8e189c3b000402a4e198f8a0ff42908e1906860d246ba8e1b83ce2e5a6bac05f01220c446ba4e1983ce2e5270bc5690aae015a70acc0d07722ca2709c09117f92f565948bd5013e09440884e11800a0152707c56b0bfa17645c88b9908462e7a2b7c56f0105383659183fd163d382e60683fd1a9138265948371163d381e1b28bfe9c0b10b44c94d498a423522701c521178e2f3c68f83fd179138063e283fd173134366c585210a3e38044c38111013e3432700cd8904a22c545cc852b0772109a211c52b084537fe1a483428b3b04642ce8b449bfb11bc19d41b78aae171a0dac46f036e06d4005826702150cd6128800d001e044419a81b69b67011c6d94dfb8a562e622dac5b517d60db45fb4da38a420dbc1b98da29bf30dbc5f64df784a225ea6d3cda717e1359e22c8d669beb11645c142878a56094414382749be711bc4c04d5d9aba065a5b2cb290a42133426281b71336165423586231a3e159c58f83710105072e5c781cb16c9182e312860b0971374e290851f1ba609ac1378986920f148428f890713c209c449e45738ae618842bf81549bdb069c5d94dd5808e0694013805296df2e7c0e58b6e9b430ff45c246838a46148426284cf00c2018c5ca87c51a3e0ee41e5842d0d052bee011802515be04bc57d4d67861a0bca6a5c0470af2176c2c781950016000c6b34579808e156c2bc8da086ef0ddc6a54d959b2a06626e9c5210a3e249c13688f69aa3020c6a881549b4b0dbc0414ac986de0da41b98ac89b3f2e841118b169b1336245a241cb82d2072a6c4c251173d361e0b481d48b6f16b42db4d7f84ae1b8a6bec03d039a05a40c34d738c46159c0414d1181060dfc688856496c707842514b61971a09445d041cb839606e257bcaf702a115862ab856092c3223c12b896096bf0e141cf4adb80c206c2416c25d109504660748b43023220b40278d73047e1752418c255136d17562ea825d04aa216a2c8c5910c3517562ea8944905b063426884c51af62c9c11e81e303ba0752118c1e503be074a08ccd7d168603a456d804f105a04646b9823f046220bc5b0818d09a2131411e8b67106207740df8b6282332d0c0c68d7d105a20bc56d80e90a42134426281191af62d940ab8231047a2d9c418854303ba2d8a118c1df04622d8c0d38b5e905b2d0c6bf882d030d35fe2908013023935f65a180e9009e361c6be8d73047e35fc42d4d8795b6361c0bd825910b5361e5a181791af6360c0c847f984ae1fe26c1c1d91b03076c0eb4d7f84aa21ca6bec0e91686013c6b9823f04ae09744a249ef84aa27ba6b9c18d091603ea2d3c6250b4d1bce12b86f29ad3077c5994d0d964614ac59445918c0e1642496c013006604e408d40e9925a35a449680e90a3e09c4686492d81d22424496898d02ba148c2164d0f82ba10c22a7c54f0b9903a60748d731a1e2c6a689c1590861343e06285211302344c2678d0f179d35ce07488fd15b607b40f484cd098a379c0c984671335343e20e89791a1e0f8c4c640e981d235a612b88429ab7138c28745d584ae21ca2d1c6250ba903a612b8d5b0b46239c25e84c517a603a428b45a389de082c56d84cd098a095c67f850f08f2184c31485a3044e063c0c9846711b9356e28f8d0d84ae23a230bc6190c2d2d1e2b6808296372cdc0c68b1a964f077c6bb45c98c4a172257cc3e308552b6e3c282570ee12426142890915b6344a4d0c49b134120c628f87f9106209b4401492d928a242628f890904d609c44f749098a3e24b4136890895b709bc47e4ad982b60a6a564cdd9179120be0dc882d8032351a351c15f037118f6051811c825f1484097463b8a42008c0128ae7160204be051812f02351676598846f167901fe03f8bc08b27343455a453f83522d7a245c0a31a8d01fe03f8de68907095c351407f83da01fa0fdc25b0ff903a628f824504860a0a03fc07f01e607bc074807f03f614840c681911822063c0f284cd098a050c237882f08fa12141198d1f08d6129c416423396a604f458f41fb81e6038411941918ff2095c3ee407f80fe1d540d38ad280ff03a4608818f0096079429084cd098a147c03f814308de07ec1198d470032004c0c38deb032108ce6e98b0d02762c3a0fdcc1103ca03a403f814308de06340fd814702762d620fdc18f0a4213342628ab5167a069c68f846b1afd)) (q (ReplayFast.packedGroup 6 0x18842a98275001e129c6ba83111a9609446ca4d4b8a42147c6a54b61801e1d0c25382eb04ea017c02384cd098a11ac5b08083028a30446f68ba096c30bac26284cd08d6129c18885650c42154c5b08db31bdb126c5f34db3808e36cc5c54b6185d61314266846b0a42147c5d08b73176a2ebc295845914fd1d0e0f681eb028e0c4402f80470e86020c2b285670c42188c2a9857d16c234341288b771b67069c02c4d0d84ea017c0238d0c96c3017c023800f0106159c311857d0aca18842a981ad04ea2d8468647439b660c440f3805f008e020c2b486110b16159c311857d0aca18842cd855304ea147c5b88b91034e1d0c02b84570002000c24b8111032a126413581fc9b67003c0f38b8c9b2f2f242378a809b2b09d402f80470a4204444c180010016015c0f881b09aeb148428f8b61176a26044c38d6788fa260a6a5cb9f093637ec5424c01975e0ee458b4be78a42147c5428a81090a29f25edc2510efd003e0ee800e86e70dcc5fc4bd58a42147c128852b130d2f4e2908be71732303468f82511be62fc24cfc2a11bf925fe290897a903f0ee40644147828a051c5e741cb86ce072a007c1df001d1cf66ca808286ff30445bb8521099a131428f82eb08b211ac53d897f14fe11f40ed8a7d172208040d7881e8677347c6fc8bf8801f003c5fe42ef808e0c446a5400f85de072c0078bd2839714841b483651b4d003e0a282ef04ea017c02381e1010615ac2fe85d9133e003c5c284231715003e2908d1f00be051402380830ace188c2de82750a3e35d418b800f06fe09444c38bdb028a017c13a85670c4615f46b38bd501be301a007c30700be051402380830ad617f42ec85670c4615f413a829f001a003c17f82fd0222115c1d982511aba123439e81a50676072c60080e5164535d62b386230afa15943108553028a09d402f804706fe0944686ce1d02212f6e6fe842686ff15ac2fe85d9028a09d41bf873c933f148428f8be717d614ac4c3825103b62e4a3a1c04701061594310855300ae000c6ae44278a562fc21bfc42303b62e6219dc52b084d0bbe13a805f008e148426684c50a3e0bac1b3831103c211ac1778bcf16ee30440a38459010629fc53d856508fa18842e2837e85df0784188836704ea017c08380470a42134426281450106159c2b4856b0c4618442fe857d0b6217646a583b306760bbc1a3801b03b6343470b80d285df15a430885b10ace188c2de84c505d61334235836704ea017c1778bdb1822373c22c8dfd03b62dc2177c5210a3e0a841778bf117ee14ac53f433b86ce0c440f085690c2216c42b386230b7a159431085c50aa609d4290851f1ace0cec1a1834706920a7c1be8dc917b50cee188836705d609d402f874317b6373c4cf833a9acf148c21682750a4237dc39e4d4b85d60bc417a829f05422f146e78bf697af020c6cb80c8978b14841a34b7d83b62e5a0dac57d0b2a06d25bdc36b03d635225b7c31506f5269602384571bda3572246c14500be12323a1c0471c2106d6128814500be06d239ec5650c42154c5cf81e3171637545b745ff834e15b61118d4a891b027c11180cc850f2e1460684cd098a2f9c235827988b2266a13acc0b17ae0a1c39e827904ea123404881e91795123639e8bd7050e09e413a8c1106ee051c02f8047010615942b4856d0c4218442ed85c50b6217fc4d281e91742380c5e58d7509361d0c24649a583ba09e23a1c3110e86267e23d837e8e870c44290874284eb051c02f825103ba38640ee8377008e020c5bd85650ad215ac29586210c2217f42e285b10b5209d44d2851f094e267c5d649a58a3e268c2908d1f06ee129c4d2847b09362e9c18887438e862f6a5bdc377008e020c2b585fd0b5215a430885b10aca18842e285211a3e147c5f58bb517fe35d42538275133f26940f9878a84f31cf41438bd704f2267c04780911796077c5d6499f97ae0a1c39e8279182214841a382a5053e347c1bb814700be011c04185690c2216c44cf81df16fa2dec22c8de6933f2f5c60880471c062ddc6b38bc484f314841a382a5053e131468f84cd08d60ddc0a3805f008e147c1288279010602446ec8bff0a5637d44cf4279898a133423581470a3e15ac2fe85a91b6614ac13c899f0f16064c5c44db38ad617f42d485690c2216c426284cd08d60ddc0238b8b17d62f846d9830d083a0bc25becc11178e2df429d8ba69aeb011c1888d749b67147c4cf827903261e2a6bac521083a0bc43a1c37b053e0d241a2473d8e7a1d0c0f181e917211d0e5eb873d18220a1c1bb814700be14843a181e503b60d1c7018b7717420a9422c808f034e36cc5e247439c020a1c290834306921d0a39ec2870a420d0c1a4873d03c638043a1cd75172d1cf61438521068e00743a181db03721cf470cc08f01222eb239ecbd7098a14841438d1f099a11ac1a382a506860ddc0a3805f008e020c2b286210aa6386429585230a3e0d8c25380730e7a04244d1899f08f6269239ec51f0e7938660238b8b17d62ed45f081a700520c3402b474397ae38645cf4741804601aa39ec7430e8211ec39e4e198a562f5c2628521050e347c266846b0a3e38045b884590496267a70bc0dd046d38165fb84cd098a147c70c428797ae0ff45fb8377028e017c0238bed0122020c2b585fd0b52385c5ca8287179207a40ef8b7f1752) (q (ReplayFast.packedGroup 6 0x26920dfc001167a2cbc00081e7166205940318b33034e023c023851f03fa2d046d189a5037d0cd60f58335031a1634028853d03ce0a7c5d485af96fe17fc58f458d800207f229ec08d011e36ac572429f85420db40318521023a02640c68047010615942b385690c42188c30885530a7a15d42c5819b053e152e5898ddd01910a7e290811d014602640c6804702ca00440128aff15e6069c1118d588337148408e80a3171a2bf46e88b7080a3000408c852103c2014459b8c11023a006c0cd846f04030d1c5e4419b80a2076c5c8405183ba000429080510336347c1a38b3b003604720cdc05103c21344262829f031a08f40ed8521023a02640c680010232011c28f81fd05de0df43e2800f16fe2c7c0b2852b0446240406381af0aee1f9c2fe82010b1a24c423d819a86fb148408e8099031a000408c804700c60dc42378b71162a088c06385770bfa15ac041808d010a2d2c6bd8ae085df00040fe8521023a02640c68047173e30342a3806106ee15dc2fe856b05de020a14fc1db0b39014626281e1099a0bac2358001008e148428f81fd00a20cbc1a3801b053e0a946a38b39168a2d046e5830d06ea14ac17986890b6218442b48e130105014626281e1099a0bac23580010232134428f84cf0b6a01442d7818d047a0f2c0ed833700c20dcc2378dcf17e22c7c295854a86e7148408e8099031a00040fe8b291c2a2e2c11180cd05df0234042837c80a3078417585b5000207f408c80470a421344262809100a2063408e823d0132076c19b837300c2020c2b486110b6215d4177854707723632028c09105d616d40008b45165e2cf422c80508b3b00042ce45af80022cfa2a5c3b914e10cde26284cd05d611ac5cc833b066d151e0238b29077a2e2a246c14916522c7c211c46f16290ef611180c686fb2d746bd8af086e700040fe82eb098a133423580470a3e30345cc8b851646018422c81650446151c495433b973e11645b843378a3e2e7c5b88b150a56088c495433580022d0a13ac5af0aa507f60a4814d164606345a04051808e018c2a58ba4800300040478091175a077c02841cb96ee304429084cd098a11ac5e3845914f5044606e823c80a30004048808f04ea14845d68bcb16fa09443bf800104ea148c290805112a625fc086c3f5085100165d4836f175d000600080050a42043419d8be4821b0004002837280f7374c483400f8a42369a000c27500f600040078c1103d204440868047009e148426684c50a3e1dfc3dc87b5090a06bc237847d0f66347468f846a8223000400281e5172d003e0f68001800a2f2c0008111000a003c13a82510a3e14844c38981094e359c5ff40018002078c0028b96822307ac000c005066a01ec02f804703fa020c2b285670c42188c2a9857d066e072c5e58275000a148412889811bb200046f48b8a8003001419a805f04ea09440888001008e069c02941cb800a2f2c0fe800f04ea0df45c581cb17090df6002833500be011c0fe807b001e09d40d385210a3e2e5c2538bff06fa115c6e48be686fb020c2b286210b361cf46ae821f02be374c0dc81bb03ed0cde00281fd001e09d419b4339837206ec6a94337898a1334175846b0a42147c5c184a717fe11642e28a7c866b05145e541fd866a01ec00282750a422e0c0fe8bca866b001470d41cb8a561294290851f150613342628a8508f6119c53f4005839600120fec1a717b5002e2908da8800b003c13a85210016129c0028c1100f6126c3db810d834e379a03dc00f17650016007800b094e0df413a8339066a051c0058339001e129c1be827500be011c0028c1116ee2d9c24d8ded034e115c6a98d5d03761a8a002c00b00be011c04185650c42166c19c800f094e09d4290851f000a126c2ec8a85130609b40fe81a717090016005805f008e020c2b286210aa609d41be800f094e0ce42118d491716069c0028057060e0c5c18a8c0717c20a8c17e83b3077a1234594400580be011c04185670c4616f42be827500420014000800300460cdc086899f15e20d2408f81bb00f50cd60f18b67028a0cd25b3c52118222f1c5c8849b1a3e365a19ac05f008e020c2b386230b7a16542be85650c42154c0f18334933f017c02380830ad218442c58275034e35540ca821f1ba50cd6007800b094e0df413a81070a422f4c2ec8d49173e362419a8d0d13060de419b45d98a42147c24d852b1509108e26684c517d611ac6f64339801e002c5d08bb5175e051402f8047010615ac2fe85d904ea108a005c1ed03d6051c1be899f001e09d402f80470a42147c0058bc716ee347c0f381a717922e4404181650ace269431184970afa16f424c8d53037607040de8ae716ce00f403c80750692047c19c81af021d002e00784ab00152d8630585ec8017017c023837d133e020c2b386230b7a16542be85650c42154c00782750a42147c24b8b6104a236540888983001a002c1bc89a5066e378a5b0c1e71739267e007805f0a3e2e840a281e703d62e345b98165134a1d0e255849686fb003c13a8521099a131428f82eb0e86129c1be81e9182211ac6f68be716e611642e2cdc514f50df60a3874316c2078c13a800f094e35d4188805f008e148404185650ace188431185c50b7a352c6088b910936267c1be8dff1791352e3a18b6103c6017c02380830ace188c2ca857d0aca) (ReplayFast.packedGroup 6 0x2b542c98acf04460202066c3f5086101fe5768b5917f204841a686e48007148c21680010005014629088fd11ee0cc4479400f83b6003c0a381fd166d003e000800f03c22d0c02880cd03362b145e48c1108de2ee407982eb1c0601fa0cdc4d1098a08f428f825103362dfc58f8bf70446109c480419b84a21344262823d0a42066c0da898105de11bc1118b8a836b066c1fe8e0d04462e120cdc2510a4223dc47e811987fa11bc60640cd80a207845a180cd1792304423781cb07fa2f3a066c4c503c21334235805116861344007823d04a203345bf8b1f17ee373c11188fa819b01440f08b4309a21314007823d1b16094408c80cd098a1334235819b171611bc4848b75052625120cdc223163a2ca41778278823309442da8daf019a04645c58b8303362d2208ccdaf02ca088c58e8b0f16422ca41778459012a2d92066c8fd08de3042028c1e116861344262800f047a2e445b88b15173e088c02882eb0a42147c5cc8e01010314ac4934051899a13145c9846b0676092c47d400f80a207845a1808101b601440f08b43019a0bac0078bc91c063044237807f8a4614842168a76801f0bac5a18d8b04a2046403f81f9001d01fe128852106e211bc33b898107fa06d45ac86230ace01fc041411985d6382c2918118819b020406d84c5099a11ac0408523019a2f245bb8bc718220dfc22c846f133604246dd8738819b09440668bf7084e3812066c2510a3e033423789a30a560a1a066cc0d07fa033208cc42d023107e62958db6833702546b981b4823314846fb40cd97aa3042040c0010a422b145658ad504a211bc2c9898080ff02545fc407d84a2148c21683fd12fd01a65e58095169d01460008abd01b62e540f08b9f06e22dc40258b311b162d2c0288b9f06e22e641fe8e0e80a3020c04a8b96800b2eec1fe8bbc8007164c4bf4001800607a429080690142000c000800503ca2cc2002c05100022ccc59781a70a4201a468f8b3b065e0014040807d008e066c6088dcb1b5a15241888b3e80d3000c0f2852100d204740098019031a014400180010232066c60881bf019a35ec6bb807f030e150a0a1c5fd0ae1033600280010232050c2378232800b001400181e9019907360ab829c819b000c06681cd03be14f20e6c08f000600046b440cd80060794066805100020464023804f0a3e066c60881bf06ea0dc46f0848708fe12243e281a70f1606bc68e419b83da000a066c00303ca0334030806317290336000811900a2000c03481e503da06fc6088047010615943108553033611bc29d8b7e80d3000c0f281ed0b3901460ef8003800214840018b37023a006c1008001000604640288b7703c62e4423781eb18210146031800100062c6c59b8521023a028c5808d6d023e014429e863b174237442aa86230abe033409e8b4f179635ec573834d00d1033602880031742000459b8521023a028c580853d1ba2154c310856500c6011c041836f179d000e002800281430474005c01b068d00160008bc50036351c5a1400380020464002800303c616740c6848d000a000c0f1859d0a42047405180990036014429e818d019a011c0508be3163e2c0c5ca802500c2002c0418b7b17d9002e02385650ad2188430885530aea002a050c0050006078c2ce8521023a028c04c801b00a214f40c680cd008e018c050819901050286000811903c60bbc02385650ad2188430885530aea30442378b9315fa0094005c05501920c1c1d982fc800700040fe8051000a0334050853d031a000c2d7800a8007001402880cd0142063426884c5047a0a7c001819986e2381a001c82f0376018c290811d013235b408f853d031a011c04185650ad21884308855d0aa615d42a3833500062bec0338adf00a6073429f400380c6011c04185690c22162c2b286210b3615740dd80010232069c0fc8d5508f6374c6ae81990662000c0b0822300d62c440e68ad6866b011c58b83bd16e50a7e1be8c10814300045a2859d16662cf459d8b2f00c60dc40fe81a7011e000408c8047010615942b486210c22154c2c580a1161a088c39e819508f6057c19c40a1834e023c000829f0142374457a429f8002011c6ea8053165a00840148169003e0a8c59c40cd800a01440008119019a078c2ce818d0a7a12342ce8521023a02640c682eb0b6a000408c8047053e018c04185690c2215d4177833508de38540644335808e207c5cc42ef88462ca214fc047172a2c7c5f8806107722f5a0dfcba9171a11bc5da40cd800207f40028051037e063429e8521023a026417585b5008e0cd404185690c2215d42a5800500a206fc0c683350a42047404c84d1098a08f429e82eb0b6a0a7c066882f03760bba19ac4cf098a0bac1e584cd08d6018c5fb8b1f17e2373c1dc868485df069c17584c5099a11ac02383731aaa354c22c8dbf04d61cf2066cba91b3e2c5c600806301990a7e0df818d0a7a0bac2da8047053e0cdc1778ba900c205946e78e20837f0bac26284cd08d600045a28b2f08b2000459981a70a3e2d0429587c2800b07ac00081fd1712014419a81bf031a14f4290811d03ce026400d8005034e16c42c685790ada2c7a2c6c51f0e8515e60b28061008e115c4d28dad06de163c59185db044615e2002c05117522e9c6cf8b17000a018c066858d07660c122d8c56d162916365c6800502ca)))) (q (q (ReplayFast.packedGroup 6 0x4ac08f8d7b031a00045608ab31bde2abc5588049029200ac03d80670abe188c2b3809f159901ee00081bb038220bc55e4005800a000c0838b1b169e01445d08bc9027a012403e8d6c800b014414d8003031a000429184c5099e00145658ba916a62c7c14480f917de2fc421583c5076a2752002c051000a000c03d80ed01f2000c028809d02920124290811d0132051408d8147010603220a3cb57076a2d620a2c1eb0331046e0018d6d023e02740a4804900c6046c04982891ae1046e001804900a2078c0838aff03d606fc074821f00d2020e2bb85fd0ad6020a04ec06300a20a6c001818d161e2c5c144809d023607ac704409d83c61a040f582ee80f7018c0c680011582375c5598ab7009205241448acf06de3542002c051000606340838001000a01ec58d8ac517922d3c5d0813d01da018c0498b01013603e45e68bcf15920ed45eb407d823e2f2c04980631ad6027a03dc003031a0014028800100f62b2c5bf8ba904662d4c58f80ed0446024c144807d160501ee0018051031a1344262823d053601ec07c84bd0139020e03181b501062eb40498b54823706345878b17027e024c1448d5080f701ec08380e90666018c0c680050002148455d8ac11bae2acc55b822302920a2404185650ad21884308857f0aea01a455880a31bca046a034c09b018d01460ee81db000601a40c684d1098a08f400081470a42047404c8d6d1af6041c074818d00a2055c06d81e1000a148c1af8145172a2fdc58f8bed15d201840a480c706d6022c6cd410b821601ea06dc0db163104be0008ac280a30a4c079807b0002148c55d8acb1566088c198835f00a101a6001812f1792018c5a78107163604f40c68005179601a41b280830aca18842bf8bb9027a000456280ed1602049c0a94111822201ea0d8cb8f08de2f0a097c1db0006063426884c5047a078408380e903960a640d884a3025d066e01a81f8825f063410381d7025e066a0d8c4a30a4218f40d841f98a461484496414580f60bbc198814500a1072e040810701d203b40c6819b97ea0bbc0a48b9d08de2c2c6a7809b033506c62918207039e04e46b6419b800a018c1778199010615a43088575018e05161118b7108de2e2a088c3311632036c028410b8662014206dc22316e901460288902813b1454123407d813615cc063400f82fe341a002c04900962c4a001cb4300062ee4001811100f9000e03e8003001e03cc06d84d1098a08e4002807a801f01f4001800f021501d619084648007003c00181e303d600045608acb15aa129c03a407d80fa2f2400181e31722148c290842d179e0ff4127897a80fb003c14d800303c601f45d48b53172a0a2412881b080ff059c0c5407d8006003c14d81e3028a01fc03e8251175e2d64144809c828b07ac001411985f20f1a040c00115a5003e0ee8003801e000c59a800101e62ad2007c00f00062cdc5978b331656024c59e8063027e012c5a08da301061594310857f05122cac04981548007000c0cd8080822300040798ac48103000c00780811791043e01b805a81032d3c5d08bcf07fa0a6c2918521085a0a2c4ee40518a3e0144136891c80eb000455e8acd04a211bc4d0400380ea000c00081fc8007000c03a800f000202040878ace8103134426283fd0396044403d400380ea003c0008297000603cc5654003801e0a5c03a81f90002000c6ef811904020a14025808101e600042c98acf0a56148428f87b91afa37aa040c3710402051402f80f300022b3c6f7852b010615ac2fe85a904ee087c06e8080840300040798ac0823300046af409d8a4224f408c894480eb003c14d81f900ea2dfc5d48b5300960a240498bf116a62fdc0a2805f0a42147c1bb852b010627844a58565021218842bf815080eb003c04e800f053607e403a80010a42147c56a8ab70b262b3c144852b13c101d614d80751815027614d8001013a2b0203ac4d1098a01d20fec1fd159507e60f3800f0002000c56581f903fb03cc5dd41f9972a09445d4829b16a60a240d8c521127a147c4a5852317e2107449d8af9127d043e0798bbc821703cc14b409d89a213145d7807587fa072c03d80e10479000e007800300ea02740798b74813b01d45b88251001e2dcc290829b16920a246d0893c80eb003c001809d00e9027e1b28dda813b012c0a2809f021e09440b281f917f20d9402f8baf012e020c2b386230afa16540d881bb1b86353408f8b05013a042a087c1f91731027e291852103aa0d7c04f825103fa043c5d68bf903820ff43f841fd95da07e61fe80f3039713442628237052e01ea087c521069a1fb44b181c107fa2eba04fc52109a2131428f8ae117322e5c1fe834d12c6292413880f3046e246203ac00f00060a6c03a804b028a017c03f825102ca072c2b386230afa16540d881bb1b8636f408f810f0216027c70641cb836a2eb45aa8bf9012636920dac3650106025c04a8b4c80ff148c2168521171a2d2c5cc828907fa277203ac00f0536148c1af81350a461484216807504a201fc1fe897a80eb148c2168b8d15c22d2c5cb834d051226fa001c14500be000455d8acd157a2b04025809706ca09440b280830ace188c2be8595036206ec0e081bd155e2ae401e80031a9a2ac403a809d023e042a001c2510005066e0008147958a03cc5dc40818002148428f8abb1566) (q (ReplayFast.packedGroup 6 0x2464519847b14712466240847d145d1e6616182c10f31242635386af05861aa2483c443003d1a6634c89070d3e05fc357490782f605f436246998d161a640c0868c8c33139421a86190a1d1e7e3cf850e9207105c041412d825a01da480c4dd0826346a092c12502a3021c0a848fb861a337a47bc4c909ae08f2479ccdd062a33920fbc26103ed20be284823c903f08b424e406b838e01aa3fec61b0a251f160b081948f87120422d47b98a9e144a18cc48104de1672177c2ef06311ede27385108f6b04f40aa47b38a1a1e7e0fe8612800f16cc6d88d191b6a001c064463b887606c230ec63b183d0bbe177861c8a77105c29d479b861a33023c5c4e30a591dfe03983628e87102c29347418d0230a239ec4db1a5d1a8e27b807c8d1310d42234685840a0a72340c311062a32f233bc4fd048201f233ac1a3034a308a331c4f71a5118ee0d18c248c53103c2934625834e069464945c7887611a21d5c40f02710dee1bd83ab0b8d0cfe152833e8c47140c0cc42b385661362310c25d10b90f861f08428884704d431e84228baf0a7c2eb461f878607b41be46198c2a178c2234611891e183e27f81468c1b0e3c17144b5896a0872304c2c10c0f10dc2234603882a10b22ffc50304fa05122fec2bf088d17ee0f68c108beb0b042a345f18876113a2f7c47d05d310dc17484708bd711ec21c84708bcf01cc0ea42d5858a0b5400f454987da152219cc3390c0517960c98ca087e70fcc03d45df838e30f22eec17d08950ec60c983b08b5b0de424e43e587ca16b22edc15d05390e7e199839e8bb3106c1af45d189d2143a2e6c41107b214ea2e2c27119fd170e0be85c1886e11222dec33108e116ee19883fe8b730f742dac4fb1a5116be2d7850e8b6313a411485110b5f154430f4057804601542b080568533055c14c45ad89f601ea1f4c4fb07d201ea2d5c03f00f116a63d5879f057e1e6a0bac17302ea13622d2c14d1b691676275852e8b3710dc683459988961656682850e8b27121c23944b1893e08b62a6861a844b0894258822c80cf1584033458f80922f5a2c6c50709b100ae0fb802b15b5034e05480d28b17106c03981388afb15f412d82570b1615e42b486c28b17095c12d82550976131435b858510d915f62be858b0af221522bec58b04ca15a42be455d897615722c5c58b04ba21542c5825d04c215dc35a458b927e212413285770dc1161620a85268b03218413187fc8aff098c3f9457d8dda15e612283f70a3915de1fb8575882a344a2b9c6e704c224e22b8c435089115b612785e08ad7055c20a84308ad3055c122829903be0a722b3c4110139159605181148abf11f4297455d898a149a2abc38d0139152e122807a85d3111c19c85f885bf0b7c00b82e88a93102c1c6812e8a8f17242f1844709660e7a2a2c3830b920e7a2a1c38d0105150628482388a7f0e2c04f453d85a2036a29dc38b025d11d623e84748a73142406883df078914de168844e8a6b10fc00f45338c3a1442295c6150a21146e26e85268a3303040414517887e10f400f451580c6018423a44bd817a04ba25cc2050955129e33182570ce90a1e14385d6891b0814253448980c6018423f44878c2e17e223fc43708ed094e105827104a5100e1c2840287632d8422e415182a20ec40334455807e01da229c091010a023c620445189ba062a213cb47000a09ca211c4150271101e019807687270fd4217408b87261024088402f811600bc1a8806a880b105c26f852687fb106429342af8a06051a156c2af055a13621e5c41306b90f0e2808144877b081c0a843b387b60e2c2d243b19b9a16021d7c16d03150eb615182e08287136c2934011828600421d5c557008d0ea615182fe86ff07b40a342a985460b92153c2a9054e13621bec501028d0dde1c282bd073d0dce1e183c486e302445b74069827a01a202bc05d0e81011e023805680ab011c02a4059808e01620cac04b032901ae02e806a836701840d942f3809a0bca033c05d00cd0bc602682f085eb013417a41978096065a064c0490191032e02480ca818f0124063406d80ba01b21b7c6190c190cee30c85ee867318642f243378c4a170219ac6250b3107e630881f88667177c2e642ef8bbe16ea14fc6070bf50a2e30385f0850f181c2e142798c0e16e213bc6070bcd07f631481fc84a318a42fa424f8c5217aa11bc5ad0bb908ce2d685d0840f17f42c242018c1e12e20fec609097100462a2801083f315040084051811a011c02841cb809635620dfc4f91a8906d626d851a83631374228419b8a3e14e20ccc51f0a69051e28f8532828b147c29b412f89be0eaa08dc521080d044629084048217137422a40e989ba114a06dc4df0761027e26f83ac813b137c1d4408389be0eba03ec4db0a2d01ee26d851880eb13e4694405385560bf2000c00115a9014657b8052805736742ca40058bb616aa001c0051776000c0028bb88007000c0c68005020e1344262823901d200ac0f181eb036100ae001810709a213140c68005047203a40288297005635ec29180db06be042a015c0051772000c0288005025e00ac08384d1098a063411c80e9052e04446a3819b031a133426280190146068407f81eb00ea016a015c003033600140c685230a42047405180ff00b60c8c1ae400580a2000c000800501e62b2c56280631ada) (ReplayFast.packedGroup 6 0xb0c16089f48baf175c68049078a0a1364220890697ff0b341ae4bf989d21ff25bec61717651ff621b8b7c8eef1ff4224475b8eee098c3ad4bf784c622b2277c20909de0dba3fec2770ff92e0e2748b8297eb143468285c090530fbc441474d82fe1d32083c1070265200e414826311b51f7640187dc977309745dc4805900a21d2239c43708e5238e46f847b11c52016131880497e310e4279847b17df064c22e4bed81b2037409942b185620d1a5f5c5d708e1198e442825d13650f761ee866286a70cc41a94bdb84ba2f6a5f3c2c110f52d864018b6097cb0ab4182439f85860e7a4d0c4e5134217aa599c395166508b611684a097c711f45d44be1865e0adc1ae4bdb84be1f325ebc2450d452f561988d01096611c45e9c47916ad2f3e16a844e979b11f42974bcb86f2287a56dc2bd1a4d165e30d828b08b9083621d8bca816711e40a34011841e083400880b283f307ac59c416382c607e42cb8ada97970be459c4287850e0d4a417c0d1105d2ef61c28d00969f005400e82e08b1b137421d858c8b27164c2874acd969e2ef2038c41b00e22b320f8c1f117511ee6131881687471ee41d14bc9841213a41134bc789ca238a5dec7d104be219a537c8d111060f544514a09977a28245374bbd94a2296c1e989fc94130f441ea8a0894df288c1e78a6e96e32dc43e7483b89d2139c41d4bbb8fa6097c434481f86f2207a5dcc7df04be21d25dac38b1665241627484e712092ece23e878a8a3b091428e4baf883202f41f880da971302f45c44bad883a1e2a5d4c4b11ab52e9e240849c97430bf42344b9f85ae113a5cec3f90369200e12e8802972f06040bf874e952f10e454b4b958a0e110c26c4b93830205fc3ac4b9184ce1b3a519c41914652e3e26984c9171d0b6620b807105b20d8a3a6c1810e992e3e0ce846a971b341428647bb82f61eea2cac5950c0d2d865b087dc873f0e7c3034b8b858218241cfc39f0bd11abe13286ae9713055c09c460382b2180a5c2c2630d592e0e10487b296ff0b0c2a34b7d82fa341a403cb7d04ba098c4034b7d8fc6097c43c4b7b897612fc2324b77882610a23d5c17b0f552dd63e882670d792dce13386b296e3097c4324afd89f22bf2362c2670d892dbe127861296cf10d42728d068a6b082427981fc85b7042c0d882db0a692d8e5b184aa96cb09743624b6184be21ca5aec50516b30be41e04b5789ee051a5aac14708f211c2159c4e50a1d0ac615882b296a70f4453546a984c61aa25a7c25d04c61ffa357c2630d5d200e1318802969b00f403b4b4b84ba1b0a5a4c26510d92b2e2a38aca968b09743834b438d760984432457182fe15c25a0c47909492cfe2818144967b05fc3484b3b8586349259cc50508c92cde1c2879e966b2cd413282570c6d2cd631a825b0ca12cce28f850109b116962d282651afd2bfe12d86b88e1b1c3457f47c396661f0a28cc41705b21462599c25d04ae24d24a3c257128d2cc612a8858965f215412a886c965b0974595c257127d2ca612b89489297095c4a54b2384ba24f612b893c930f095c4c34b2190a609544354b1f84ae260258ec15705352c6e167877e963303444b14b178836050a297c4ef04de14ba589c25b0d811e7e21c84e50f3d2c4619985e8925b139449685ea961f1b1c1308870961b14b430bc6170c592c2e1ea8a1e94430f545104b05859e17c208bc2b7089d02a6054811696070adc2f844b7896e0e82580c2b701d11c36132825d0e192bfe366826110ed26864d085f895a71854289470f8e1e2b4a384c43b0e112bf6122807c8a5b13ac240852c95f710dc4cd4af78ae2127c0d1845c94bf297c532470989f21192364c7090d91297e2408a5e8e1f099412e870e95eb11f42428a3094c311f42428a6091bf11f424288de95e70e5c26c4af18a8e1852576c2650e092b9e21b800e95cb091c07d4ae1802e062a56fcd43074d2b6656c825704ba24e256cc84f04aa219a56bc25510c1298e23d8a6288b70bb422d4ad58582349a558cab114fd246648c8a348a670ccc27385328d971b2c130887495a71b3c1308878959f0b6c0c280e88c2f185c6ad459d89021672566c2db06c52b2e30a8d3a9593138c6834a858dc22a12243c48708e92b1643782610d891b26364826110e52b0e42e825b0d952b0627b814495772aec55ec26504ae1bb255dc8551573096c3614ab795662ad612b82650dcd2ace35e825b109d2ac613286f28dc3097413282570dc11c2612e82650e11211e27184e9108d2abe42b825b0d892a1653e8a8384c2095435a4a7f90b6096c3644a7d8d6e096c42447c390c6095442545a58d72096c425437b81220dea211c4150845109627587c28097012c2d243bb86d21092035c4e7077500b6016806a8d070f8c687422f818a1a0a0b7c16f045d1dfe20d877e87e709141f94069809201a2253c05f0a42018c59e8d1f1676018459881e3165e079c5a284cd098a129a538c03300b50fa612283e8949310e423b44a788b211ac2534a33817a020a4f0c26915b1269612e82570cd9268e0f7829a9343185c287499f82b6180a4cdc17f089125fe1ed809c8c4709f4311496387ce0f224a2c0190026062a117c22f034124c60b381a0925b121c288492b9aca015237fc041018515ce2b9825504b61bfa1ddc3d107060eea493c411025d23ce18888f2923b))) (q (ReplayFast.packedGroup 6 0x2b411980fd0452136c26f8a6f107e234427484dd11920bac0828247018a1cac4ce82f903fe232c14d8193086a09a422f85510449014626e84df1b12162c03780d305ee0b9c02840af84520e741e680ad046603f4082852509ba136c26f80af01621b5c1238285045604e46c480d31b2e16bc341858b00de0f0402882a305cd014626e8b6917ba2d4456381cf031605045d1816700a2069c5bc468389ba17ca2d7c3cd09b6041412385af053607fc34145af82f2136c123828d0b5e1a0e26e83d68b5f07940e943d7972e1eec410422b8dae1a0c11982290f7202bc1e683d70456365c34b43d789b61494215873484570f3405680fd041202bc06284bb098213a42d7822b0326365c3978b5907ad1ee61e6852508621caa36bc0ad079a08cc082823f01fa034429283cd08622752341c229015e0f34056823301fa0414292868301a62fb436b4683815a0f3408284db048e149434187a984ae23e22f9c18916d508a66cf83cd015a08cc07e80c5020a136c26f87a901a2091c52d88a3123e13a410485af045209a414d81ff0f7115462a885f28f53137c52843c78536091a119c3cd0a4a12ec2608233073a2d6c5df8bdf01c22c942188bfb1abe04f46cc85831ae2047c1eb872b063e0f1a1ebc4db09be29bc057873507aa27f2119cd9f0f522d6c5b5810f060e2efc0708b251abe15ec11983d69b3f0f346cb47a989ba137c52a87a902fe228a6b0cd61088d36765ef8045055105860b0819693fb27f405787149b370d6c1734c938292324a4eac25d13a935760488d5c8553137426f82a89b2f1494218499d8ed602bc34b48e191c2095c4ce43c1898212ec1e683c08e57137c39588b1015e294264fc50704792fbe2798bee894b07ac0ee84a48447328463482231975164e21c847b0b2530660f7862c87fb137c1fe4b55886e0cc430385e104a22d5216bc41705ae0272565c2bd1595187664f861d1831327e64f81a7034a325a64fcc8d0352327a40dc74b03e6206a46ec7db10b206bc46e474389be14843a14079806601e26cac7f50f9205fc3a34d93944a0a940014539871614e26c6c60907aa2e322ddc3870b75040606881008237028c053811a9b171064041497f871625fa6c4c525026531ee030805f18f535fe04280468adf04fc04a856e91b3051424b47598f821dd40c0875882f705ec0be88d89aeb35fc35c47fb84ae1fea153c01d00360a9a6b9c037089e062a6b8c09502a50c1636d869703261cba155c2ab06091816240859d03e618126b5c409023535560f784a0884f0574217440f81a2040a0a1c521081e050a1b4c379057e0ce624e8339088d05360a68369084d0bbe177850c9a0305346804d19847e055c14a4d01812e0da46aa462d886e09dc14f862d08912f9623e8d01053607bc5d4454587a2151222cc459198d2bde2f185c90896086c1d2416f82de0c145f2801d046a0682495c14b076a324a317c36d05420bc2148c291028916ce047804680d302340348025125503261ba82f5013605242d98d19019112f620c84bc8c5b11cc0bc81ad03a5151669d85450c290cee21a862b0c5a18bc2f1833b0a9a2bda6b4c2d10be130960398c2497ff105c5ff4d678a3e146a541c25d150500b6044802c983f103c60f45578816155a6a4c4fd048635226b2c0491b25001e02480069abf04f46494d5d862a00a402a4d59806e34e26a9c409085935462f1844a9a9f0fac215449589fe12540cc4d4d83e608b6116850e9a97105455848fd91fa210a4d1c9a3094135261fb807a924f0fb44934d0f84fe0512585c3ed1a1d23f612b88fc94af2c2c52b4d4383fe0762620cc41021509b6136884a84731354263823887230e341c8811c868b0d1400149f3887e060c0d8426b84d627ca440c2571101350620d8d2f87c610a268ec43f03610ad61ca82b49a1b09544994ca584aa1f224e4c9c907a20f544d64c8f80b603f24b4c25712d12bce2828af28bbf32942ef8c8e9277095c49d43fb87f6333260fc113183d341601c805a9a0309a467f4cbd808a113a64dc2a5003d2cae4aa83d512d526161318b2a8b0f09642c348c5918a095c4c24c9381360322644c20503b12f16085803f18812b5e10281d303ca0a6a512cbc5000521e643c825d15ad15060688a2503d21502611c5210a35305611e8246934f1374485493384ba2152135c9a704d624ca485c5210c5123fe1cc8341184509be137890a8c4b23fc60a8625191124e643382571271306e451825712d52cae12b87f291ff306c47f4949965621b2485c94904e2242a620c2e1087a06c260dc1a90346306a61ec24719990e5e28483970426136205cc41919ee007c05c812e8ef31de412a825d0ebd1de63bc87609843257c548c2571119297608e813692972a444a58a5c9653272c12e8a6e944b14246a049e780e617624e5c9e713960f544d8494b87aa289247fcc9b0c4a3082153c215054d21de43b825d04aa217a43bcb2910ed09be137826d11fd21e64a58878985310540a140eb826a03ac09b4c2588360d82611c40f0221307e1cc811a978f143c6ad8bc68f17217412a88748f13095c3c4477984ae1de230bc6170f1527264d583d31391304643185fd886e17f2606c1ad065e11da5dcc43708e120165dc8804981711f42588d3a88b711ec22d4c0784c6227a196c3f50659300615f85dc93eb) (q (ReplayFast.packedGroup 6 0x24c406b8cfb03d603b414a8b9d0232216c63b8c7318de31ac6338c6506d6025424d804d027e0184688485b998e21cc444885b076e3332444ccb7000e32e2439ccd9000e336a42dc2890f26276c48281aa9087039c0768c80901b0b540c547e398c2317c0038c5c8b2713942c9403d807a062a37ecb4304ba1bf2366c25b04ae1b3229eca6d151d06ce0b281b2804b011c29e8025186d1eee469841d11611dc61a584708a5f1394147448399f233f4297446b87aa20321f3c26504c6120a1b9c17d02fe1f8a1b0c37306c10ab63b889f305a90a06140849481870ab423540a587ce034407f80c3014a1502394c24701fd1c7e39483d50e3d1dc63b8844e8187034407f840f006a030a3b8c517030a042a3a0c9f3179d010e69180428acf0e2c2b346fd84ca1bf239fc2650e7d1c2656186f584ae099437a46038c06187e428825b0d7d180e13282570dd1175e27484e3124916c61bc8a42827702dc05f801e824304ec09041198a0a0462003c095000d0b4e1f882d280f7090c03d425f8376097a2bbc20503a514f60118d7e826304c401d453388260332298c211172913f6029835e89db010469c4121810e048225ec1a1043e3592258c74119890c6e21a83d1063512861f8853c888f2bc4289442d883234d2113c227119910ae25d814687ef147c1fe43b9883225fa19dc4f90e1207ac2e3431b888e3492169c0bf05a6027a0bbc19d02ed0bbe240833b0a590a761f684bc84f312c42874107815a041a113c603044e22dc1f185d6844f089c13c857711cd09e65b188e5044e21cc216889b0c3615343dd84a0844f0a74421853311d213b4301842d16c623940ae842b019a0f341fb888911ce143430d854d0ee2268c2768b6311ca14343098d370c4e186c2a6827904d214c442d820b0b62089c1dc82ef09fa0c6a14ec42d16c623946a488e71136186c2a6861f10e6057411f8d550539187e6a488e70a6623a4276842d16c6187c3b8489b8a6623a4276860308520f34286461f9a9a2392301c41514fd0dde1ea83768a9713e42a5442d8c06231c5b188e5085a0e4c209888906f2226a2e6c43517dd14ce2e6861f0822104c454889b079a0fd41fb83e31112239c45b853315b5187e2e6861f07ee239a30fc8d50c3e22da46ac5cd09ce0f341fa83ed111222a428686150b922b546b388d48b9b352c21585cd02ba21ca2e6cd4b08560a142e648c782ba1b222ebc5d7085515de2bb86c887930f8c1e4482185862cec223cb11088d1fa624984a28f7707cc3b847b988222c2a3d0c4130859175e0ae85cd82b21b221c6c3d515950dce1b98aa5090a2aa21b9c47d09022a821b0caa7155a11ec555433d881a0cf41648360815702ac10a433989020ce206ac4170139022e1c685cd07b2022c152837301aa10ba27bc3310bae11c21f9c4f707e51e760c48d8703151e1e12b87868f33257412b888a8e6f09fc1e145a98e6e16a43d042ad855a0bf200cc019003a2d3c16d82e48f0721ec3b7c2c310f916a62d48737057a1e7239bc7990b5111ce23e84728b2308fc14c437f86fe051227ec315034e128201dc03b00ed04661f38118896b178c2d084b5089101ee1fc84fd00f506ae287859103551cd616184468e57261c46345bb85f2171a0dec27d078500a60148c43187606f461f4339886a0ce2143c331050e16ea16bc38b05ad14de26385368b570f4459d435b8b2a071e15b877e838b02d42c5409184b22152014c029194e071464b4029838e0704648400d86b616aa004c029062a0242003c367027a0c3c1db800700120032003c30f027a0edc00346d784222e3c5ca456586d636d2178c1a70b65001e00382f085e705242b242a185420bca2b2c0611b6906560ca8d6300b10246048804684df04bc25e856484bf1a0c12c825f109109ae137826a8d3b095c3f642eb870e0baa341c25d04c6095c3f4407f89ba01fa2f9c0611ac9015e0428056807f00fc26e84df0be5010e02180c28be70a946cd45ef8ede095c3c14051876a0142058c4db016116be07c8bbe8adf2f7c2a8c03f055100362c78007001a0bc2232c3f71a510ffe13082550dc50f061888309185d0e8620a815901990cae1c183d107410c5e20a8d1a85d70cc45f583fe85cf2c0c69241538996135423241218242054a149c5b70add07c623e81f0851f2e34303423386c60d7c15b832f0bdd08ae0ab80bd0b1508a62908980844b0b0c303405595a201545fd40af86220c546ce8be880ab0c445f44051977e02bc028822900a9023e048808f1755015602880f3044a02bc26d8ad1164a2ec4012809b011e01542a98d851926032c5e8821f051e091a114c4bb0986136c0ef829303ba3052112c051177e03cc568831717f5073e04d80ca81bb1cdc0bf869c8163091c5df40af80a203745df40519b3e02bc1e680ad046603f402880d1116101461e680ad0466136c0828247045202bc02881cf09be29bc1ce852509ba089456880b10272162c037876b116206a417b81ff05ce2e8a112c3cd0466136c05784df065629ba0e7c4dd02831dac464817d0fad014605780ad079a08cc07e84dd028201442f94141879a14940688431116101461e68525086208cc26d80af09be29bc02883cd0655014626d80af09be29bc05683cd04660414123828504520e7407e852515a20094058811f00a204e2058c0af079a) (ReplayFast.packedGroup 6 0x6f448a4201858610d4272831b1ac2082c1be890e836b284c4ff8a29036a289c2478238836b0cc41c28a2d0872139414b84790c46244c1058201053e11dc0d781b4852f0cc423885f90bfe0dbc1058912847309640dac48d101d06ae12581d10496052c0d581b50c220b0c12a89b9136e26d429789c90472093619882e8835706ac125c14b12ae253c4a9895f12b6092c308895884970b0c18d89510a0202ca0a5c18b0296092c1268880852b0dbc10585ff121909360a5824d052a08d4109824a852b052c125829384ae089a126c14b02e2092e4ad8957129e254c11ac2c306622f4c174414b8316052c11a40b386620b0c059414b8496220416f814b049605c412b82c309fe2d5411340b381660ba2125c95b12ae254c4af833105860e14174839f08f209320a5c295052e0b0c0a58a17146a28ec518833106360ba4507823988f20df20a5c2c30296286430c8a1482970b0c1258385029628bc1cf83cd04b628742b5871882970e1416185290d1208e463e814b1aae31b2125c24b04aa26bc12a89b706620a4a14bca13145228b45158a27070a0cc423d892d087213dc1e68109143615d438b429592b6255c4a9895d12b20cc4161829388f60ba211bcbd70f85052e2f483330bc2174c1c28b5f08020e941da814b125615ec11b83bb19bd0a265bf8ad2849b253c1e8837d12a108e621a868904721782125c255136908e6126824b03fa334c27284f304fa245a11ac94f0427095c43e41c1838225320e8c255135d073e0da894e838309544d441b584aa26aa0d5c2551365062e4a6825710f5061e4ab817184ae22120b7c00f0ef5054e13e8298829f10240a4c3cd0851035616380d48283207c28641258872116a090c40b0a850466272847b04f103d603981d881c710d42cb40db87061eca065c1a91839032635786c50fb103160628c3311f63392063c4d5099611a40f58152818b23cc1e08c30814f106406d40a388f6026e3b8849c80eb0a2c5f7402980ea00a204ac3d7028101d623084a2806f1eec45e402980ea077401481e9052d00a60ee8a71000e078c01b807505fa00a40e8805b004200d40f48cb11896316465d809501c603d46348c81199e052c1448124812b3164661853f199a0e7440d87fe80eb03cc07c81e9033e077403a83c6809b288452c4037863e0a8c17f831f0072001c151803708c60aa417e838b07be013405b809502e2007a04ac1e91b25013601b853b0c760b8a01bc63b05c9001e01b800700b501266708ce7061233c2003c049018a001c0b3804d126207a404d80f90129026e04d8167009203140038d171ae5026e0b3804d126200dc0f48049018a001c03f80951ae613340b783248133139c2eb407b87d6104406d404f99ee020a024c00702ce013c0248167006e24c4067818b0a2e35ca027c00702ce013449881e9009e03b404a404f809a24c403d816703d607a40ee84a5000e05e40c7804f012a03cc11f80f91ae6134c04f8c770132318c635828918cd02666368c530132273c1ce8c748133026c04c89f108f627b204dc79708f61e5204cc4e50355025611c8d72812704ec04f404d800e059c024c037031610ec6b9400d82ba0e4a003c007001a31cc0708cca801b07ac0ee8049000e0c8c01b807f02ce12a400681e303d2364c0c5807b089a0b4416a8397019e31d46388c6718ee3194237849b155229cc1e88a64801b07740248307063e001c006816703c624c40268323036a0c7c2548037030e062c22682cf05a22ce40ea84070aea32c46688ccd093614f2026c93108ae07a41b3804d01e603846318c7118d6018c14982a080930a940b3803703160b3c1a0400d98de0384663400781460c8c18f8307000e02540f181dd03d224c40f5800d190a03cc663400d88ae012404c83670126026c1db82f51b62029c62a8c57001a316a053cc93190603cc65d409b990e03cc666409386ce15ec6cc85b701260edc17a409998be33c466c8cf3076e032204ac0a306460c7c183803702ce087c04a8c5f19e233941db81cf031615ec16282cf0b6e18bc1a08cea812b087c191831f060e059c01b81dd03c607a40f5818b058a0b3c16a8341013202546748cb3195233541b58097029217ca04ac0950196031c1db814919b502561b380490af636642db8093076e18bc6558cb5001a335a049c049197232bc66d800d812e0bca003c1e3060e0c7c1918093001a087c04a813d029e0314051803703d607a40ee8d930b1a1f8c0538007013633b46738caf06da17ca006c095027a01240f181dd03d224c40f584570b1a001c6738caf19b633d41b380610512126c2b28d911b6206ec0e0885b001a313a003c095027a01240038ca919aa33a4030828906d635bc3da4093827a028c191831f18be33c4672809b076e078c0ee8cad196e07ac03080930b1e0dd467940a782ce326c109807f031603fc22682cf046a13641cc833e8147028c0768cca81472034051809910860a5409e8119043e0c8c18f830702ce00dc0638d990b06029c63f8d710242047c626803b059e062a053c099027a087c063857b0b6e02540518213006e059c1b384bd08ae0bd41db8c05014d12f60f18c7b097920360b380371019216e17a82a1076e33b22c6c8891965029e053858d03150a5606b80ed18d1046642180e706460c7c1838179031e013c0f181dd03d2))))) (q (q (q (ReplayFast.packedGroup 6 0x13c430544af89d2143c30a85c9015a0cac56f89ad10d20adc15e8263137a1dfc4004375882a056428583f50a8602b41958374894324e416ec41502b202f41f684a10266029c06982dd191d053e274850f0c2a25240ac82890b6e151c317814f0b16097a0a7c9c90b92053c257462f929210540ac82890b6e151c09980d30a160fd4394454789d2143c30a85f70b92178c0568547065610dc30385c1058626f40b8862e8b6f252414489cd09d2143c30a85e30b8217242db88668d07145c3a044af939a275c4d98adb1381053e2e485e30d0612bc0a74683937617f44d54663856e02b4053462f90d2098c400462984c22d2a310cb490e0513c610484f08c33098c11340f581ea076c0c545f38dc229f22f6c77f1936279a2f4c25d1589175e42782351099171e44185fd112916ee1328b3c8773181c15b843709d216ec1dc85c7001e21b22e3c791046a1e3a2ddc4370b76003c60888648b771e3c2fe878c8b6f05fc10d879106561e4a2d0cd010939166e4ca823512cd165e1bc83588b27136443844f18416212222fc5fd0df90bb6576886e80d70e0c274806a84432fd421b828f02e305e415b858e80d710e43cf82ed08be088403541198b2605c408c44eb87da15aa177c4eb05dd02be18380ae8793006c47f4033887a0f2200ccdb9002635b42918521006600d452e4015802a0062137c39104dd109e1f1842688d711ac411412589e204922c7c18b181a30922c6c59b044d161e6618cc70612332a2c1c89d10ca20e4241889e88d711ac40b44af9b1a12bc5c545819ab60a9430d457b87ea056420a854287d70fac2b545678ace251c43a456784aa18822b2c25d11910db61b6894104ae21ba2a3c9d706562732241c47d0905150e39480d3026514ce0ae8532891f123c34f82590d6914f613286a88a5f09945c2452b87a222c2231c26508c61a82294c68d04b61d7a282c26504ae1bba281c47d153111a65878265168907e617c843b03f211a217ac2f516ca1c1227fc3db0a7d13de598887089b3095c12e894289972d4c52a445b89ca116a25ec26304b2215a25bc26504c61a2a254c4a90d16098c34644a984ca099c3a244a38b0e1602248c49104b2095c3e344918fca098c41943ff87fe215c12c87d884bf1a0c12f8ca50f95123e133848d84b61f2223bc3f10aad11be16189c688d314142dd446384c62dca22dc4e709d22482220c0f503b201bc6204423876a108a217c43b173d108e3ef825910b910365af88c28817142c59444018ec209943484203840612a21ffc25704c61fd21ebc75104c61db21e4c2c9089d0e560f18394878f099439d43c181a20f221ddc7db04b221621dbc26304ae1fda1dac2630ff5087628886150b92168425b821c873f0b44085439d8f0e1dca09dccf70276249a1ccc2d1175d0e560ee81d2833f141c248819f08cd0dd649d8868863f0c7c00385c685b7042c16482da86df0f7c16b436d84aa097442b436b8812149a066c15d01990d361a6825704c61d1a1a6c75f04b21d121a0c74d0ed104be26f84d90a4604ba11dc2b71a49037e07b80df04750cce22184d3088204ec097403d83a600f40ea432384ae26220a9c23f02a50c6e17c8b1885ff095c4cc42fd87ea15aa17ac26104ca21ba179c395120d0ba60f789e085c702b46c5414d893a025c0a642d585861652163cd37179105be208816e85530f642b3416f87b210a20a4c1491aea096c0b74149858e05240b7c2a912ae256c21b84e302dd0b1e4cf87c2858b0f342b542a981662582150c17905410a9623e814a8497092c388417582ea06e20b7c16f10950a8e41b825711e102ce05985a4833323640cc42a1856e166214fc1af08fd0a6612b877a852f0a5c14c834d0696311214cccbf06a2311a14bcc4919920d3c66040b38a3e0ff40594295854e0b8a061c4d309ae030a144c41907da344a126c2650e29092e38e83d10e25084e109826504ce1f32109c6b904c61a920e0c5f70bd906ae1ff86fb04ca218a0a7c9a90b5626b20a4c257110502ce0598bd7029102ce0a4814f0166136c28f825504b618a437d4149829e05245484171835a07bc2f34149829205c40a7824d0f86092c2ff8257042606ac2748836835714340d581c10c2a071c2a3424d81661f0c11bc15d1aa505260a48213029d05260a48a23029205c40a782370497095c537423784ae08da11cc409085105260598171029e095c4468409029208de144887a82e305c40a7c237029d073e2598734829f02cc0e7814f081a147c29384bb1a1d053e0e7894f016625342ff895f12ae255447884e9029e08d65bf852a83a3079c0f28198839f20b449a41b5836a070612c82570f9906d63f58263109506ae12b8afe816702cc3e181b504b6095c12c80b30f9a1ae403981ab110506d6425826304ca1fac371807312aa06ae0ad8422831701cc0eb414b8a9a306424f40b381662f5c0e081cf0166198c0a581d1046a20c20a5c953046a256a059c18b0296092c0d58611036a02cc4fd8a1913ea285418d8737140d08061f1842e816706d40598a05140213941008259091a202a100ca03086e0cc423c8bb90bf20a541c3873713f102ce1008a37086e0e14161860701661784270850303fa082c48b4201870a0b0c11c824d073e02cc23c83d10a0614041008a0a84730b0c517843509ca0c6c6b08a0d0416) (ReplayFast.packedGroup 6 0x3f21b5c2ed13190d6e4b6896f12e20bb447a432d84fe1252189c20b07610c3e34a872517e21b5217dc59b12dd0bce2f581c117e10bb62e88b6f17e1080e249820285cf2d7c52042e592d60f444ba42dd85ba298452f42dd94d2298c533404980920b7466f830f19b90b76189830b19c90b56290836a85772ee454b8470857311ec2814035806a016a14ec2bf0582204a130c3bd0ac5031e17d80c684732bcc179801e8443006c172420f9a2e03a20b7c33f00062d346bb415582aa05ba065c0cb0cea305c0d38c94819732740658c8a839f11841814155923a073a046c08d02a905c625881710f3630aa0e7caf51479071e23d8dc082e31a041848c2682df246451c416396de143a045c08b055104662f185f70c0e2f845dc4113817a0a72075c113003d02ee059888e8023004405d883504ae23ba05dc25d04aa20ca04fc0e909a6027a008c0110ba900c60e78af68023097c008803101d62d8c27480bb0a1e184c313862912020462008c0bb0022058c686411984ba1b2c5e6870e81d700c405d8a8309d20d6c1b640bb84be17cc00881630062106c05d8c2301d600440188b630176142c1b78119160a272c61e40eb89d2004401880bb02de143c30a85c900e6106c1e680eb02e227740e38b5e82e301cc0898d8300e2060c2f6416f86de24e20a7c4370b2a05c42e0411989d2143c309814f0232279205dc011006202ec1f18b7681770044018862109d23504287861513c6178c0e3860680d710e42428bee806301ac274816f0a1e184c313861b0a9a18542fb801100620f8c5b180bb04c2097437e86cb179a1c3c1be8479047216b436081ab066207e42f5846880d705bc018801100d6058c2b986fd09d2143c30a85e3044a17a203ac2b30872121403a861a82df02ec035801100620f8c2b986fd02de0bb410781ab07aa142c61e420f83f211a410784e90a1e186c1458374841f142c12384a50bca10020b7c57309d20b520b1c3e30ae9053e4e8887513be053c4f540bb806210540ac8af9002101ae018816f002100c601886290c4200c66868031002234cc28589cb09d2058c28789a703f2184c035886d017627920b1c4e913c6143c21b86150bc6058c39a89be82c7219c5738790829f10e41c28534806334340188620822f008c0a840bb887214d41c289dc806313a428686150b92184c018801100d613c44d380a3070a2d7c0fe84390b2607e43e182bd014f219412b8936814724f4435406b9a6624e2018c25f002213a4018806b05da15cc11a86fc80d70db4274850d0c2a178c1dc40318376004469984e90dfa143417a8615051e178c15b845f08ee13a414782b917ea00c428686150bee10dc30980a304ca096c329886b066201ac1c4820f03f9028e274828f05722fd4018850d0c2a17dc21b86390d6e1c0412b8b8306620e24035c48902c611fa008c22100d600440a780a305ba029c130857307a21afa053c0a30a560f441ea83a110fd028e25780a311060e6431440a387a622c2035c14f150601ac0518011029e2d8c05388050906240440340a7829e004415d80a300d608845b180a702b2162c48080ad016a02ec28b82e70706045c1d142e79172120c45d40a79156120c48088ac80d7028c15d8011029e029c110850b00d6091c196406b8a8e13a428786150b92159444982e700d5159613086bf15b61ae22a3c2610d79029e05182bb09d2053c28786150b920884053854717762f6c5668adb16e1151e274850b0af602b428786150b922eec1958acc814f053c00882bb014608845b1841509ba13a428786150b92142c68d8583014e151c24188bb111e2b6c45645479172151c45540a78af602d405d86828147053c0518221014d028e05182bb0022097c285824716360fea2a3cadb1115028e5b182bb002213a40a7850f0c2a172412e88a31162349415b85f109d2228c28786150b9222c4692825510ba13a4287861b0516151c05184391195151e44c8bf10ec9028e287861b0a9a18542fb80a3119501ae274850f0c26173c30d828b1122224c43d806b11310aee0a7801105760b7616e8a82857708840a7825510a9029e13086c28023053c05382bb04ba004445983d111490046274850f0c2a17dc2f184370b2a341c24482b7006205e42a383d10e6a224c008858f1775151e27484371a0e1654018850f0c2a17dc24480110a5722841e9887d074212be29588a28577029c0a782bb04422b14274850f0c2a17dc21b828f17ea1224018801189d2143c30a85c90c2609842b9863300221afa15dc4af06d900461c182bb065600440fe44af814e13a40a7850f0c2a09745fa8179051e0adc2fb843704aa097c2c785d6844309740a740a784be053c1108a83079a13a405e8289014e0adc2ca85648443053c1108289150508860a78a830aca13a428786150bee178c110828f056e09745d785c686eb12bc132837510e910c623e85ac865b0fd466640e788220fb421880e70659150e15b810a829f053c2f9445f8356117c17a44af8d221c2c5f887068943086c2e043758ec22fc4438429d82b2105409c806f0b160a741f6860d014d053e4a484e90a1e18542e4814f05ba12841ba89c9095e10540ac813302722d8c16e89c904be034c032833709d2142c2c585470a8626b44ec89bd057a165a2a1c5c9070634942a18b008a8f043c57245438866)) (q (ReplayFast.packedGroup 6 0x178c07d80c910120f542fa40fb8fa2202c0bf829d08950326161838d089605fc3e640a58192057405240c99ab618542f180c904c6033e2ee826707460b0c35d40a59a5a0e4c05240cb8d32242422540a59ab6185418283a30bea084a04fcb6b170e06945684075818a03e42c3406b977e149a006c63b001a029415681b100d6131c26a8395019e08c411e400d80ea00341fb8075014a2f146c08440801b01d404f800d019601d45b189a70816144c30a861b0b9215342b388790f86150c271814105ba120423e8b5f14f5032e0658074814b003412f409387160f7c0494075801a2a12021c23f03990036035827b00d6164455d800d0085013611f815d0149010e035804302a601d2021c04303fe03ec1e6807516c615ac03580790a16013452b894b02ae2f9203ac04303fe0e643dc810a808703ec1e6804300ea106405e815704de04ca03cc23f017a055c10880790209010e07d806b0a1604c40ec8043077a01bc02d8100808704c407d806b0a16076420383cd077a282402180d1041d04c607d806b0a16042c1de8a5708d62cac080823f1a3206bc03c81e50bbd042e18280fb80d603ec0a9817481f705d403581770262042c68282e7047e02f40ab842d1aae03ea173c3c9081a06c2060c4190026030452e421188322e220bbc17516c60fec0f784dd0262042c15b80cb1a860194485817711a606e612b899282ef34ec30a83370b920b9c605835a82632d8c1fd81ef0846128c6058103861e089a07fc131044d00d60ae80d101fe0f8c01a810282eb0fec0ff83b082e708440bb40c38a0e07940f181b903ce05d40b986d7193e0efc06143fb80ea027c1fd407580ea176c55d43fb80ea142c20783fb00d601d42a084d50361103e03583bd847e176a1cfc4dd05a903fe0ae83e301a203fa080c3cd1412055c1cf4043879a2824021823f02010e7e11f840e80eb08fc035c06b00ea1ea441f435b844e117c1abc25712cd01ae1de801106b601d403584e9073e042c2878615066e0adc23880650f02095c1ab876488e307640f7863b04f217bc23d87bc88bf2f2c1ac435786ae1ef419887b0873f12e43df42e7809a0b9c1ab8a8b066229e2048c985012101d6065807486b701ac1a64107820e089a035c07500d6027e04f83fc80d701ac5b1835b0c7601d426e806b077a13a41cf850f013e161430a820908be11c21cfcb63077a0e7c1e68075002201ac104856b0c760d6c5458a79166e2a1a1cfc39f021511c653b82ed14e90e7e0358b63073e0d6e12b863b06b50e7e31d806b056e0ef403a839f09ba027c2c289f3034213a428686150b920e9c5af821b191a064c53a42e785ce291a231c97b16be25aa206c51700de350a200c25705c90ef64d380748777095c3f843b789ba16121cfc4dd00ea242c31d806b073e08241318257076e1fc459b87ee873f01ac187c2630ff10a6e20688aa80d701d403580cb044e18ec14d42038f9e096442641ad8faa0964429413191562f944564107977a041c698406b802212e4008863b0406089c5e3861b09460eec145806a819713742c2809f899a06c2048c0910fad01d60988a850196027c1d18131150a01d4065cc8908aa042a03ac0cb00ea118a065c075150a032c1ea8837001a20fa065c07502621d7468e8a85035a322420382050c760684065407580ea2a14098810b08aa3224247424b880e187203ac0750262092c54240cb8c4a032c07b8ad68497042c22a8c890a5d01d6098809f00ea2a1404f813109d2143430a85c909ba042c25c82b7073d01d631d8a850a160f54132800d0e321a4c38d824b061e01d438f430f89260df2098c70902620c3c1de82651072089c13284dd05aa20f4198863b134221021dec6df0da6137416a86d9066218ec4d086dc861f0c3c0988265107d0c3e36d8131877a099404f813109d20c3a098c3bd04ca11a41de84e90a1e185413281310412137420082d50e5a117e1c2860b086606c2200c3bd09d2143c132861b05162fc412b863b0de10f9e0ae8be4861f143c30d828b0e4e18ec187413182620ef4274850f04ca186c145873117e218ec39743bd844e14a417683bd0c761b1a1dec25b0c7621621cfc3a304ca098c16a839e8773099412b86d0873f2d7c355430584260f541d1429b919e0bb4465424d84ca1a6a0d6cb730f8d027e1cf809e826310043b5409f877a2a141dc81ad049a18ec644820507ce0f3404f829b04d2117c274850f0c2634dc1828bc8813f1154098809e87cf2a141de824d0aee078c6448a7107ce081431281ad0772032c07b829b08be144c3098d3704d22f2431d830584ca0c12126c1ad0772093422fc2650db509360d683b9049a0994390424d835a0ee412683b9077a06b423884e907ce08b622f81ef06f208b2238c2650e6506b61dc883f07720f9c54283bd09d2143c30a85f7112a11c431d85770e86232c0d688bd044e0cc45244471912a233c1e9822d03de117e0ec81d314e2078c30e43e787ce117c234c2570d1d117e13283e68803099434b43e787721daa1bac3750d4d0ef61f383bd091a1a7a1f3c263091d0f4e1bc8882877b0ee413286ac87731ee454243b187ce123a1d1c53d16e90e661c486ad04c61b0a1c4c26704ca1f5a1bac26704ca1f3a0a0c49d028216c45af8a3e83970f545af41b38396371c0d9436f87be14fa096c407025a) (q (ReplayFast.packedGroup 6 0x321c66d8c4f186a04fc08b409582ee040c04a86151ab604c44124095888a178c04a85c0842702545b5406b851a01aa0e6c401095d05de04d815b0f42052604d814907ee01e40bc822d02ee095c4b288f909d2341c2cc8437058625ba0bbc83f09d216320a4c07902f2026c0a483cd039a05dc109809b1a0e34cc04c4213895a143c30a84b50cc635420bbc1cd045a095c4b2807902f2084c21b81771519084e5648212845b05241e6856b0135073603c8179108e16320a4c07902f2144c30a85e30b82073412b844b045a259c15b809b088a0afc5d78148845b01e40bc84450a2618540e68777095a095c2f185c105f5082600e8ae0839b01e40bc85130c2a178c0d7c5c1044d06960c480788137026c54240dd84ca037204dc1af0136105c26f81a51a3605d60ba80c881372ac404d81cd04ca13a421b8257001e1a3a04dc3b1156206940e684e90136096c28788610c360414384814b08f211ec307885881371b0c1168265045a06bc2098ab1086e069422283b904ae2ad40ba84e90412026c6c686e907c202ca116c1af156211140e68ab309d208c46c6822c84630694064422d8a6602ca0d2cab10762356c30d82a50e12356c55881a5076107361dc81cc8427341c274892883970b040e5421184d20b1a0d7c1af04ca06bc026817904b616342748832835f08440268179035d084635984e9009a05e42c6420f8076360a105c41d05d5080e16183a4809b01e45424035809a00d20b9c40708aa0c9a089c44302e503fe26f8bb481ab0e3c06a40a58a6e351203cc079014a054c03c827f014a03fc0ff8b1c81ff003407f83ff130a089c3eb849117f20d3207fc99f014b01e42ff8abb01fe044c052817f035f06bc287861503f7178c0dcc5c1156106be27483b8814b029408981af08f20ec411381b909d20736419825b0d6506e6287861b02961c220d7c07906fa20ec089850f0c2a178c113861f035e1ee455941af886e089404d883904162132089c00d0217141455740a5814a03fe067852881b7096c34640a5814a0ec2067c26508d1026e1e880da80f301e406781b9013501e60d780ff001a044c03c40ff835e042c067809b12d2095c07f8972835f033c04d817584ca095c37c410b819e026c00682fe819f026c00680cf0646356c30a85e304ae1e0457d898c819f033c03c800d0216044e1f581128217033c0ad81751ab618542f1809b00f206ec14281af039a00c408541cd839a1eb45f287ae839b095c0bf85c112dd06be067815b02ea026c0068257132e2f944ca41779ab61854271803104ae1e04573896e82eb033c0bb8078819f033c55d410b8216095c0bf81418b82259a085cd5b0c26189c30d854d09c61e943d186410c7e157c5f18b7d08fa1682018c5e30061033e04d800d0f721414067825704ca1b92067cd5b0c2a178c1328257156a1a3c4cd82c30215026e04d88d3019e026c006889f11b60a2445680ff85860b1422340cf81360326367825b10c1026e0648079028206bc067822701fe22546ad86150bc6181c15b85f7086e186c2a685fd01362ebc44540ff9ab618542f181751129033e0d78079019205046ad86150bc6056c20a80cf01fe089c2fe8be51a9e222a067c079019205040ad81af019e227207fc15b1ab618542f18227044a03fa0d7c079019205040bbc205163a09a45a08cfe8283356c30d854d0c2a050411381af112a178c1138607086e05da0d7cd5b034b041430d4175844a228a082c205020905060a08175044d05de2fb8709013711f404d417587ce1c220a0c2051ab6186c1138105968218b207dc2050085033e5f28226819708fc5df40c98192003446440c9801a225c03c800d09c60324065856b07ea235c3b6822d1109032e0ad8ad68193003455740a5840a15dc64481e3049501e625181a5014a032406582630d3a033c131874f0762098c6ad86150bc6095c0bf844b057e01e43f540cf89d6098c1ba84b704c6356c30a85e302fe12d42258265015a0adc15f807b0d49032e06481a50196033c3b58d5b0c2a178c2e18226819f03ec06440cb81f61f5a03cc3f100f103260528d5b0c2a069400680c904c605041318d5b0c2a178c12b817f08961fbc16187ec8193356c30a85e30192032c067876502ee1d9a067cd5b0c2a09642f185dd109e0b0c10140cb8192032c6ad861502ea05f417e81048193032c6ad86150bc61f3c3e8874501920bf40bb40cb9ab618542f184a9019e098c13280ca819f356c30a80cf0d3e06bc1c440cf8bc6033a0d7cd5b0c2a17242f187cf0fa216ac064804d0fa506960068d3d001a12f2052c34d094600341ff84e3014a098c3fe8226814b02944c287d682ef0b0c04a844a814b029400680fb0eb605d66ad861509520f5c0a082630ece1d941628b7e8283178c3a487450e9600c61618030821712cc57b40a5814a05041f6856b0216098c5c8410b87da15ac0854141814a00340ba8803082a05dc0a085dd17ee0b0c60341778fce205440e84e9046a0f54066881082eb02940068803021605d45fb82c304ce1c8a0bac00d1006042c1b9844b028309dc30d81318a1e098c42341058bc6098c082844a821707ec35840a5814a03ee27583b0814b00346ad86150bc6029407d84bd04c6177417e8105820a2f9c448410598021dba07dc0a51a7a356c30a82fd01f50406161844a81f7) (ReplayFast.packedGroup 6 0x220c0bb8b2f048a08d41fc8d150ed6232c469803705dd01f660d8437165e089441085e1079a093c2a5807d0ed5046e597802307d22342075c67711a1020635180ea80df03cc55c88d31ab6184c313861b0a9a141c21d84dd119e01c444a800d044e2ecc218888300de1d04040839702a10436079850f0c26189c46788cb0bfe234c2ce848104d209e40f7825b1a321b0a069c2b7057e20a42ab407d97e2232a032c07d131e034c032885481e7051c03e898f01a621540888065131101f6086807d01e626440888989023635a460d411b80fa03cc4c88111131217c415b8611132604342a281f912e90446069811080fb1e044c580d310aa01f408d40d3812224cc49f84b9028e2154069898f050a087c3378671131a17fc4c98be31ab611f430d861719fe15340a6410d821a2d8c4c7814511f2215413286ed04ba024449f8071047e04aa0a2c855043e03cc4c88b63131e0434032c0650f0104364c48855028a03cc4c881111576043405680d302ae162c2bf410d84ba24fc0a989931ab6185408684b4833703d455d4145828a051e079899080fb097403e893e828b2624088814510aa17fc0694145931225544b282bf10aa264c6ad86150bc60434225406581a6142c08d898b11f2174430a85c904c61fcc0a289550c36153419b8065157a00cc1fb8965132610c44c6406592aa306c59582650dda055c019896506f20af41d3846306b202b403241459ad207e42f88c1b12ea0b9411d412b92ca25541bc8cca8237034c095811b131d04ae4c888f90326024455e82b3040a184c1088b1c823726441b588f8822b1a242f186010bc2189c240859d067214b418c8d01093d044642a802301a504360bf878081e701f407940a1882e0282079c85501a7097449f407d848a15f403e40c589022ea2042c8e3093d019e033849503da183a033cd5300ce02140958d6b09920dfa042c40900ce046c1bf84c90399019e0628b3f03da0aba012c08500ce0092062c7e9073e03145608237033605142648d6b0022102408881eb0786034c1978479085203cc059810d01ee088a086c8e111fa24bc491812503820aea079c409021903160f681e906fa051c2648d6b081204441558b57073e08dc2a48159022a031407980110465031621483f50166004c062420d82d617020d8c5cd0ada1a220c1ccbd03610286050851a81eb106c07a40c1818209b426e8709062e233a060c8ed030622ac136826f08f2030413f82b70a8a09dc45c83d5041a1e62137c8ed1ab6184c313885d04de230c2e28bad108a233c45c827b1a3e0f0213fc8ed04da17c4060427b84da23b426e8cff04d2000c2c2870884ef09bc0c18d3b0a9e0a6a137c26d09ba0b54467426d8ace233c46b826d1172060c45583d10f6e18542e4826f15aa222a137c26d1172060c45583d111ae1edc30a85c9167614cc44e426d91ae233c2b38023006b08fc01a41838306233a130c595044d060e3dc878a813b060c0c2809c82c713940b1845c849717c431d833b008a0eb211ec31d067508e62098415009908ce4708ca108b23342115cca319c631446778193069e246a0dbcd5d036e08aa0cec561005d05f65848b070a4d03d6039823281d7125c66840b5845a02862668acf089e0b3c0ce407180e6106c03885d9016a04dc07a8183014102d63bf82c9016a05f2050c0a1067a03aa019c157006508d61228b9c81c7139407182b2834706245b5817b8eb2068c0bd8b930fc1068e3e0817b104d067e00b819d80b60202063c0c7047104ee26e813a82d705e403c413384da218a089c1850306007a055c16b0155037e3c487748187064c151408383461f12037c31f0be1013e40c87ab1149007606c85070e86036400e80bd0226067c1e685130c2a178c037804f056e030a027c4190106013c26b8391033a037c099419f88320ccc0cf4113888a062403c825e8187112c3038179044e01e404ac25d02fe1e5200ec7430186146422280d9003a0254202808101f22f0200ec4df003a14c41a3800313ce079408940c389be111426784d701b20ac45ff82d919ee133c26f89e70186044e0c4811284630a0c001422d89ba340a115c36506960dc2110cd330a7611520e6c1151ad5004e0098220838b07a40f58d2a806700cc0e2817c83030fbc69f417d93e6007c0c282da81d310fc0c180e882ef148439e413b8a3e342204ec41107da04ec67b82cb013900d61f1856b0069054660f80368293120454e413f99360d7a01ac7b90069019603283aa823f089c0bf811e82630d043a6817d0fa9047e11381810ea904661608890822f0e0c1e78b8a82071b3442f82650ded030646f822680df01bc06040ef89b213da06cc023002103565968b2e817303dc078858a812b035405c408788fa157c08c862a80db34c4457402381360524011822b0136055c03680231a66026a036c06d0136052420d8023017a04cc04c839104de020c1e682b7051e040a036c09b07ee008e011827f01360524011841b0aba0512011c09b02ae008a035c20909d9008e04d8149012a01cc20d81350b16008c0f2848b00d6179a011c09b0292025403981bb02ee0d24142811f00460f340e680d91902312c65d813f010e098403640d98836162c06c8d0b0aba0f12011c0730b1606ec142811f022e33346408cbb189603bc09f8151004630b208bc0ed01e2)))) (q (q (ReplayFast.packedGroup 6 0x2ccc27080a981d6143430a85c90155027602f808300de02446b384110a3e0edc25c83c301d6066428984c70c2a113c2e480b68123024404bc15d00dd02461c9806e81070ec402f809109ba0c5a036c32b043a01b2030c1350c7a04e202fc06f133e17fc02f400d89ba02d416a8899001a23040c2850f0c2a172404e88a706ee221c04b83d100c2020a04bc8a70b46172446088991a6202b404b86c7024e048c094815d07ea31e461c80a90259025e0ad8415020d020e08688b4800b00141394003890210d410f803502c62c340628b6719fe186c041828b0a9a37c42128ba706ce025c00140b7856e02ae55b85a51a4e180a02ec521045900d602e8539006a0a040554035806a143c27280ee815700d405f4005800a02aa01ac0350a26143c2728d5b0a1606f405b40bf9ab621e205bc94b06362a22025cd23169e0852001c003009502ae0018b46813727a423789d281271e0c15f811881172c7c113406380c606b203bc8c304ae260a03acb231641018e13183ba80c3109c019405f8046042a005c06700dd000e00580ab0005002e12e800380ea002c00184e90c9e095c334400380ea000c287400b80ea000c6ad800b00be199a005c5ff0015017e03a80031ab602fa02ec0eb0a25000e001805d04ae01d42858b63018d01765b1867a800718542d1800b00ea017c031807700460174001806101362cd405b83f7134e095c04540618c2a01d401185a7012619ac343867300be0184129409380ba18542d3809300be0184327866704a61942049c25701ae000c05b405d80ea008c30a80e900ba192412c867280bb17dc030806308ea017406f864d0c8604ec04940df84ce098c31a813b0ccd017603a800d02f2037c2fb8515066e0cd4031805d00c2072424d826306aa195a074c6190c95022e32c84030cb501de03b800a8007000c04540df8c8a095c32140778c2a01dc06f861500ee089a06fc2570cf1035e1328636816f13742c280f280ef17dc05b851508f2188c03b40bf84ae19fa05bc07500c601842438d5a80eb01d44d2865501570954328409b8ce6095c330407780ee19fa005c66d04ae1952001c06300ba1484253800300162ba2001c4a70a4201cc6bd809b03ca0d0c001409b894e06340308b15045e2e6203ac06f0af201d2005c00b1a8d024e1328630811735b4253407784ae199a03ac66504ae19f2035c86504aa213201dc25704ba24da00fc411007614e400f83d905ae0aa403a808b067e08c428d403b8a7234cc03b401f87ba00ec29c8d33003e004201dcd330205007e280851f00ea14e41c584df080a074401d81d703aa05b404980bf016e007c0354093821e137c280851f07be0dbc0228295089a03fc055829101f900ee1ef851f080a00ec110836e803f137c00f82150a2e2cca03bc70d01360bd203ac3db07660e2c69982d300ea13fc23b812b00ee035c04980e9041e2d343ce40d785ee045c104817303b101de06b82f905ee0e2c16983b31a6601dc1ed807509fe11dc09580b70a720774097851d040a078406f804d01b2044c08540df8a7223841be83610456037a097c38b05a60ecc699807700ea14e40ee80d705f20f6c27f8477025600442da824711c20a5c3d385e51235035e1ed807501ae13fa095cd2101af0c9c06b896280eb34cc1ed83b300ea0134095851d020504ae6998a8480eb01d4168838b05a6137c1d784fb1a6614e4168810301b2042a03ac3db07660e2c26284cd09a2148c097897f1a66083c290833f0006077c03a411d80d22c9208dc25700c9045e21e82b4822b1cd42598202821b095c4bb40198032016a075c06f01d61ee4084c06f01d60a2454240eb81d6180c07583d1156d03ae03780e7879a15d2044c453012e022460940d383e62f8a03dc0e700f5031e06088ea803735ec5938521023a006c51240758a4205ba024c0750091029612e85ba814314840cf8344810f0a643b1407d84ae00ca037c03304ae03ca01bc4390b7900ce5978033119e12e40484033844e02445978033006e23242ff88d308fa052c597803300de234412085ff11a611f469f83cd006e232421b85cb00fa22541b4888303020f9460d8b3b116101f65978091006617fc469803703362322037c037119200cc0488b2f0b0217fc469403780662cbc01b867711a2126404885ff00dd00de0198b2f01d6232c0198499165e139408640338ed620fc03e88d10ba2186c2a6803711920bb44658b2f006635a42178883112a10c419688d2806700dc464807d11a220fc17688cb0876024422782b7030627cc2e886150b921374597808703f202840198aba814322541e982e117fa031a043cc1b116212bc692407d806e232403e80870ed6028427c85f1049608f469440a1919611ec01b88c9012227cc597883f0932064c0d08ca317ae125a043c07d18362cbc0bb88bd070a1dac41f8afd119610e423d84f3062603ca03ec091006e232403e80a1112901f601b88c90e8622f4052888306f20cc404382b70b7201f2043c037119220fc2f888cb05e61daa03ec743117a22c41a982870b7e1eec2e9825107ee2f54361810901e500de41f8b2f0046234408d88b1006e01f41f988d280fb136c27a807d112a10dc04881bb0cba197c23e83690416220c45e81bf01a6232c0d8811480fb105c68d88d301e609c404340379162306c03e8117112a) (q (ReplayFast.packedGroup 6 0x56c2c28be50451005e03288c4802b12e403b401392fa095c45f400f801e095c589400f8dd60994429400980122efc07680f901c214940be8c03164a014460440098012003c2554009801e2ec400c8009002a004c00b8ad117f6003c04780af001e13740c4803d02be115c02c85531af2065c5c34019802600e456881a7170d002600784dd003206240b48d7d03761144022800917562afc571802117450026004801902d2114402284dd031206ec6be801315a2069c5c08add16f200861a8831500ad002600c8d7d02d211440228041004213740c481bb001e009c0448ad10a4a0d8c26e84df00122bac5ec85a9060e011c012855b0b3e07da004cbdf001215546e6802f15dd009e0078bab157e2b8c5d1819d001100660078bb1002f2b440098b87002a004c04f8b6b004e115c0b085891af237342a982f1060e01545fd8019001215ba00ac013001e2b445d88bfb170e069c1ce849b181e00dc18381e717f6003c5d881a7073a126c607808f173600540b280170052087c0ca402989b61dd40078bb101620a1412b802a802f137c00684968027003c26e84db031e005c0f18ad117622fec00a801316d6074c0d4817b0eae1d4c3a8849b01c5004e00784dd02ce004a00ac4dd0376062400a401795a2005c02a80290072137412f818917f62fa40258b6b06ce01e40d4802706920dea00bc03908c22b445fd8c0f09360e740d4801716d500a65688be90072115c0078bfb00aa0004194802d03b22dac01f802700522fcc13a8ba48073003c5d8402d808a01fa014c1a90b6500665b5800f1762137426d81d915de097c0bd81a5069200b200bc00f09ba059c0f18013807a0622007c04f003200a400781cf0072004a007c039009e006425f84bb001e2e84568801700b5004e5f48ad114e2043c00940298072013c000801900522b44682805b17be005c1808be9061616bc60140298072013c25f84bb08ce2dec568805b002e00a201cc019009e0184029852500ce00e427e40678032013c030805309ba137c16f8bf317f606dc5ef406197d2013c000831117f500e62a8835c802b2e6c0e18b6a8027000429284dd09be2fec568830917be0b7c0098015007204fa027c061060e00642928067043e032c5df804f01f203dc07880e515a22d6c08e817c80cf019c03480110a4a0332034c01900d20adc19485af064901a626f800d0132137406c84cb0a2218542e484df09ba306c6928a6a80cf0c1c00c852500c203ac5df8c0301ee0c8418e80f101ca2d6c5688bfb17be05f45928d5d00d204f42ac821f040e02c4142808c80c301840ff804a80c3136c43b404f8212300a00cc01909ba019c0c48061001e136c26f84c100d62dac0bd8023009e2d7400083d5180501ae26e818907c6084a033c1ff00c3077c00784950032136c1238bb7002209aa025c4dd09b6068a007c00f03c210aa007cb63001e136c24b8361181d003e0ed8b6309be003424b8c0f05ba07bc26e8b9b001e012c1138a931546098c2718d5b10561854018826514961ce40c582a10efd012e26f800d09ba012c15c8a948097137c00682dd09b6036401a86150c36178c2a6822500c2019c0258085018d019e23680d9006a18542f1844902f2181c15b85f70b1e363c13188dc80c3293c5f18a4c80970f1c13281c6801f137c00684dd001e121423d8a9f11da036401a86150bc615c41ce400f89ca137c00684dd009610d406c822704c6087c5cd81dd170e003c0d9404b82922a6a01bcbfb15a2000402a83a9062a2f7a00cc4c303ba077c41740018002012c2bc87c28003012c0008afd0f85000650e85a5003200040da80370f86055c34240378486012a00cc00108ae019c035804b0f32055404380370482018412e80010096115c033849702aa00dc120801900f900de040804a8033090c5e1400180ce115c5b1849702aa00dc00c8000806f012c58b804b185201b45b1808307fa27dc033845702aa01ac50f8a11087200dc0198c1b0bf20e1427740838286012a036c06708ae2d8c0aa804b122a01b40418c291221020e2fd80a080fb30a44d8406d8f3201ac0da807101ea061a035c96100cf1f0c2ff804b010e071412280c31941018643181330c09012e02580670b49012e610806101b200d430a85e3088a02cc05d8a3900961702033c06b00c2308406c80350c2a178c0338607056e138c2fb81b5029e024c51984cf07f901ae0308c2100ce10dc271800f010d019e113825712b50186037818700ce30841138b630f3213740358317010e223c069806110c501ae61082270356002c1f3888e80cf061c2d2825712b62d8c3cc84dd0f86018618b8c2102b62f944b0404b82fe021a006c00d00160352024c36d00fa044201dc03b00d5003602f83a100be012c00680e70a3e105428d80b300c2019c68482df05021054697851f0a3602cc181804880cf1054697851f0a3602cc60180b901f20b7c5688bdf05020c341818be880c31054183851f0a362efc68482df082a34bc0ac830700ce0184140830314e205c202fc00b1509012e005825e801b0044005c097065a01bc100805f010601bc048800b0972359c05a851f076e104411c8185013a09f4025844f086605e422d80eb0a1a02a430a861b0b920a2c3848ab700da0e6c30586031562169410c81250019012e26e851f056e1134170804b054e) (ReplayFast.packedGroup 5 0x3c0008609002a007c37385390dd1007e12b8018802b036401a86150b92003c0008ad5002a00642f1801f015a128412b896f003a0084090401f81b200d430a85c9001e000456a84e7002a00642fb85e3002e12d412b801d029e1d0c55a401b84ca006200ac01904ae006406c80350c2a006c05684b502fe005429c877d003e006c05680d9003200d430a8437096a000c30984e7070e008a00fc01901b200d430a801b015a007425a401b81b200d430a80190bc6007c0bf801b0032007c0bf801512061e1421b801902fe036429c877d0702006406c80350c26139c011c21703f9007e00b80d9006a185400a81fb082e01cc1b182b71b0605e46a8401b856e181c3c2401581b200d430a85c9001e000400181cb003217dc2f18017001a25bc4b984e3029e2ad2007c0150036005400f800f01b200d430a85e30045006e00d801f801e036401a861b002e0414558401581b2003c00c80350c2a178c00f801515f62ac200ac00f002a003400c80d9006a18542f18017088a09342e0858101b9008e2e086c8803f003c00c80d9006a18542f1839d02fe170439f401b801e029400c400f802e106c039801f0b1604dc00d800e80430adc6a8401f802e006406c80350c2a01cc05684b502f2360a00ec17f0f09006606c80350c36005c1138019020a006406c8227002e03042c0800b006a089c00b86150bc6181c15b81af02f217dc21b858f0191006606c80350c2a178c0d781790bee089c00b84370c0e0adc2c78a84802f006412f8023006a18542f185c102f2181c15b85f700f2007403782630b86005c1e5401d84be008c01a86150bc617042228d9504b61a64037899f04bd006612f8023047e047c22281891931005e197829f0ebd001e024825f0a16007c068801907c614246978523047210544a282090dfe03f40038017080e2c9c47b4019803201bc0ae8a848033056403740098012242a00bc0091ab1005603782cd00f5004e08d8032801f0024293400380ea000c2b4800e8007004c00180a28027095412e885280072314005872b0026008c00a800300ee23140098023002e03ec0074015804200644628013004600d430a85e3001e005403c81790b822a0453d8a45003a00c45294015802a23140098023006a18542fb85e300161cac271800f029e022a010c015003223140098023001e03ec4614015801200540094019918a004c005872b001e005c0458023006a18542f185c101ea05aa00bc009002b1114007818902622db42c2806e8027004c03180150032095c00b4019918a002c3958d5b0c26189c271800f044e2f8c2af82e90065005e462800b0e56005400780170012))) (q (ReplayFast.packedGroup 4 0x5606c800f0032013400380bd002e001c0078019009a005401a86150bc6362c15b8607012a089a00cc015006a18542f1800702f2112c15b8a331509005e01a86150bc6112c15b80070b8200540d784b505c61b2200ac0350c2a178c003800f00f205e422582b7002a362c0d780ad0969005601a86150bc6003c03c800982f206e2003c0d9001e111401a86150bc6172400a8009002e006408a85ab0202086c00388508033005c007803a802f005401a86150b92178c00b811505861cd408084ad0436098200bc00f00f2003c01a86150bc600240bc81408013005400480350c26189c30a85f7001e005c00c84e30036007412a89c50abe0924239401d84aa270a00dc0350c2a0b0c01882608033005c00689ef002e003c00680350c2a178c222860704aa026a00bc293006a18542f1800f0419005655b8ad9133e306a004c0350c2a178c00481790b8200542ea4009802a00d430a85c9002e0004004800303962b62004c00f0012013200bc00f009a0e8400a8445009100560078079002a005c1028043156d00560bc800f006a18546a882c30bc617041ab81ae801f003c000801901b200d430a8015003e006c12b89791a6600744b782c11aa1006e00d801f0de6006200fc01904ca036401a86150bee10dc00b85e30b8205e430382b70b1e) (q (ReplayFast.packedGroup 3 0xe000800b133e21e2000c00116c600140018ab0800b1bd4060400387ce2a14000cb630012000c4cf83a10002159c4cf85d51ab6186c2a680d30862029a001c009001e000c0f886188007003c0038071001a0024001815b17ca0642001cd5b0c26189c0018bb316c1000e00a8011043e000c210841f0fba034c5f186470f9607d412b8004802b356c309862709c6157c3ee400f800e2d8c03883b50181003602e8007801a001c085400d800e0db44cf806e8017017c006800b05120352004c779001200cc3af899f01b500263bc8257019e267c079400781b200d430a85e3001e001c004804c800f005426783fd000d) (ReplayFast.packedGroup 1 0xc03784650001000e2be8001800200140018032800b095c00080f30007267c0014001800221da001c10300030004009800680030004001800b02e9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20958 : (runProg 6 (evenMask 217) (s20958,get4 s20958 0) p20958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h76 h84 h87 h90 h93 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s20958 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5238,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1212 87),Z5667,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6692 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3827⟩,⟨⟨(R u7 Z315 7),(R Z5355 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 Z1597 87),(R Z5832 u117 117),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2830,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2830,Z2830⟩,(R Z4453 u117 117)⟩,⟨⟨(R u76 Z596 76),(R Z5430 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1815 u67 67),Z6136,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u121 Z3056 121),Z4983⟩,⟨⟨Z882,(R (R Z5562 u93 93) u117 117),Z882,Z882⟩,⟨Z2083,(R Z6430 u104 104),Z2083,Z2083⟩,Z3470,(R (R (R Z5108 u48 48) u84 84) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5292 u48 48),Z35,Z35⟩,⟨Z1355,(R Z5690 u48 48),Z1355,Z1355⟩,⟨Z2417,(R Z6829 u28 28),Z2417,Z2417⟩,Z3866⟩,⟨⟨(R u65 Z415 65),(R Z5373 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),(R Z5864 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4922⟩,⟨⟨Z654,Z5476,Z654,Z654⟩,⟨Z1853,(R Z6216 u104 104),Z1853,Z1853⟩,(R u126 (R u121 Z3156 121) 126),(R Z5005 u48 48)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5581 u93 93) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6500,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3564,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5322 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1427,Z5714,Z1427,Z1427⟩,⟨(R u121 Z2547 121),(R Z6987 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4147 u84 84)⟩,⟨⟨Z484,(R Z5392 u90 90),Z484,Z484⟩,⟨Z1726,Z5988,Z1726,Z1726⟩,⟨(R u121 Z2952 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4944 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5515 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6284 u111 111),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3321,(R Z5053 u117 117)⟩,⟨⟨Z1079,Z5602,Z1079,Z1079⟩,⟨(R Z2236 u111 111),(R (R (R Z6564 u28 28) u52 52) u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3672,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5339 u90 90) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5780,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2658,(R (R Z7168 u52 52) u116 116),Z2658,Z2658⟩,(R Z4291 u90 90)⟩,⟨⟨(R u76 Z580 76),(R Z5410 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1760,Z6056,Z1760,Z1760⟩,⟨Z3018,(R (R Z7813 u52 52) u116 116),Z3018,Z3018⟩,(R Z4966 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5531 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1975 u118 118),Z6356,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3375,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5631,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2273,Z6628,Z2273,Z2273⟩,Z3775,(R Z5206 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5247,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1239 57),(R Z5673 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),(R (R (R Z6702 u52 52) u111 111) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3833⟩,⟨⟨(R u7 Z337 7),(R (R Z5359 u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1614,(R Z5846 u48 48),Z1614,Z1614⟩,⟨Z2839,(R Z7491 u28 28),Z2839,Z2839⟩,Z4707⟩,⟨⟨Z609,(R Z5439 u117 117),Z609,Z609⟩,⟨Z1819,(R (R Z6164 u52 52) u116 116),Z1819,Z1819⟩,(R u121 Z3060 121),(R Z4987 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5566 u48 48) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2102 57),(R (R Z6444 u52 52) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3500,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5302,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1364 u28 28),(R Z5694 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6841 u28 28),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3881⟩,⟨⟨(R u65 Z424 65),(R (R Z5378 u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),(R Z5869 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7671 u52 52) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,Z4927⟩,⟨⟨(R u30 Z669 30),(R Z5493 u48 48),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6232,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3211,Z5020⟩,⟨⟨Z982,Z5587,Z982,Z982⟩,⟨Z2183,Z6512,Z2183,Z2183⟩,Z3610,(R (R Z5150 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5327 u90 90) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1449 30),Z5731,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6996 u28 28) u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4231⟩,⟨⟨(R Z515 u12 12),(R (R Z5397 u48 48) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1744,Z6004,Z1744,Z1744⟩,⟨(R u121 Z2956 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5519 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,Z6300,Z1924,Z1924⟩,Z3326,(R Z5062 u84 84)⟩,⟨⟨(R Z1099 u54 54),Z5608,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2240 u111 111),Z6580,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3708,(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨Z269,(R Z5343 u90 90),Z269,Z269⟩,⟨Z1553,Z5787,Z1553,Z1553⟩,⟨(R Z2663 u116 116),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u76 Z584 76),(R (R Z5414 u90 90) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1764,Z6080,Z1764,Z1764⟩,⟨(R u57 Z3022 57),(R (R Z7832 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4970 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5541 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z6370,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3385,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5642,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u76 Z2278 76),(R (R Z6646 u52 52) u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3782,(R Z5222 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5257,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1276 121),(R Z5680 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R (R Z6712 u52 52) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3854⟩,⟨⟨(R u7 Z341 7),(R Z5363 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1640,(R Z5852 u48 48),Z1640,Z1640⟩,⟨(R u87 Z2858 87),(R (R Z7510 u52 52) u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R Z4908 u84 84)⟩,⟨⟨Z625,(R Z5447 u48 48),Z625,Z625⟩,⟨Z1825,Z6180,Z1825,Z1825⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4992⟩,⟨⟨Z919,(R (R Z5570 u48 48) u93 93),Z919,Z919⟩,⟨(R u121 Z2119 121),Z6460,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3512,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5309 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1372,Z5699,Z1372,Z1372⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z6867 u52 52) u116 116),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z4055⟩,⟨⟨Z460,(R (R Z5383 u48 48) u90 90),Z460,Z460⟩,⟨(R u65 Z1703 65),Z5960,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2941 57),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4936⟩,⟨⟨Z689,Z5507,Z689,Z689⟩,⟨Z1879,Z6248,Z1879,Z1879⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5038 u48 48) u117 117)⟩,⟨⟨(R Z1044 u23 23),(R Z5591 u48 48),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2188,(R (R Z6526 u52 52) u116 116),Z2188,Z2188⟩,Z3645,(R (R Z5165 u48 48) u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z5331 u90 90) u93 93),Z160,Z160⟩,⟨Z1461,(R Z5754 u48 48),Z1461,Z1461⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7036 u52 52) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u76 Z529 76),(R (R Z5401 u48 48) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1752,(R (R Z6022 u52 52) u116 116),Z1752,Z1752⟩,⟨(R u121 Z2960 121),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4952 u93 93)⟩,⟨⟨(R Z779 u12 12),(R Z5523 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1937,Z6318,Z1937,Z1937⟩,Z3339,(R Z5067 u84 84)⟩,⟨⟨(R Z1123 u94 94),Z5614,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2245,(R (R Z6594 u52 52) u116 116),Z2245,Z2245⟩,Z3732,(R Z5198 u90 90)⟩⟩,⟨⟨⟨Z291,(R Z5347 u90 90),Z291,Z291⟩,⟨Z1566,Z5810,Z1566,Z1566⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7281 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4395 u48 48) u93 93)⟩,⟨⟨(R u76 Z588 76),(R Z5419 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1787,Z6100,Z1787,Z1787⟩,⟨(R u57 Z3032 57),(R (R (R Z7844 u52 52) u104 104) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4974 u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5548 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z6404,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3417,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨Z1195,Z5650,Z1195,Z1195⟩,⟨(R u76 Z2283 76),(R Z6664 u111 111),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3789,(R Z5227 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5271,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1294 30),Z5685,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u126 Z2393 126),(R (R Z6804 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3861⟩,⟨⟨Z387,(R Z5368 u90 90),Z387,Z387⟩,⟨(R (R Z1655 u94 94) u128 128),Z5856,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2878,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2878,Z2878⟩,(R Z4915 u84 84)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5456,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R Z1839 u52 52),(R Z6196 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z3120 u128 128),Z4997⟩,⟨⟨(R Z942 u23 23),(R Z5576 u93 93),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u121 Z2128 121),(R Z6484 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3528,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5316 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1390,(R Z5704 u117 117),Z1390,Z1390⟩,⟨(R u57 Z2518 57),Z6942,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4069⟩,⟨⟨Z473,(R Z5387 u90 90),Z473,Z473⟩,⟨Z1718,Z5976,Z1718,Z1718⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7728 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4940 u90 90)⟩,⟨⟨(R Z704 u94 94),(R Z5511 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1895,Z6264,Z1895,Z1895⟩,(R (R Z3261 u111 111) u128 128),(R Z5047 u117 117)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5596,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2207,(R Z6536 u28 28),Z2207,Z2207⟩,Z3656,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5335 u90 90) u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5771 u48 48),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2632,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2632,Z2632⟩,(R Z4275 u90 90)⟩,⟨⟨(R u76 Z575 76),(R Z5406 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1756,Z6044,Z1756,Z1756⟩,⟨(R u121 Z2964 121),(R (R (R Z7789 u52 52) u104 104) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4958⟩,⟨⟨(R u76 Z797 76),(R Z5527 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6340 u111 111),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3355,(R Z5071 u84 84)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z5622,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2269,(R Z6610 u104 104),Z2269,Z2269⟩,Z3754,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5351 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1579 u23 23),(R Z5820 u48 48),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2825,Z7303,Z2825,Z2825⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u76 Z592 76),(R (R Z5424 u48 48) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1799,Z6116,Z1799,Z1799⟩,(R u121 Z3046 121),(R Z4978 u93 93)⟩,⟨⟨Z864,(R (R Z5555 u93 93) u117 117),Z864,Z864⟩,⟨Z2042,Z6418,Z2042,Z2042⟩,Z3428,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨(R Z1205 u23 23),Z5663,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u76 Z2288 76),(R (R Z6680 u104 104) u111 111),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3805,(R (R Z5231 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5243 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1217 87),(R Z5668 u117 117),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6694 u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3828⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5356 u48 48) u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5834 u117 117),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2833,(R (R Z7459 u52 52) u116 116),Z2833,Z2833⟩,(R Z4595 u48 48)⟩,⟨⟨(R u76 Z597 76),Z5432,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6148,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u121 Z3057 121),(R Z4984 u48 48)⟩,⟨⟨Z897,(R Z5563 u93 93),Z897,Z897⟩,⟨(R u57 Z2086 57),(R Z6432 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3471,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5296 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,(R Z5691 u48 48),Z1358,Z1358⟩,⟨(R Z2425 u48 48),Z6835,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3868⟩,⟨⟨(R u65 Z418 65),(R (R Z5375 u48 48) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R Z5865 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R Z7632 u52 52) u116 116),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4923 u93 93)⟩,⟨⟨(R u30 Z658 30),Z5479,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1859,(R Z6224 u111 111),Z1859,Z1859⟩,(R u126 Z3198 126),Z5011⟩,⟨⟨Z971,(R (R Z5583 u93 93) u117 117),Z971,Z971⟩,⟨(R Z2160 u58 58),Z6502,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3572,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5323 u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1430 76),(R Z5725 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2548 121),(R (R Z6990 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z5394 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1729,(R Z5992 u28 28),Z1729,Z1729⟩,⟨(R u121 Z2953 121),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4945 u48 48) u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5516 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R Z6288 u52 52) u116 116),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3322,Z5055⟩,⟨⟨(R u30 Z1081 30),(R Z5604 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2237 u111 111),(R Z6568 u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3675,(R Z5186 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5340 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5782,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2659,(R (R Z7200 u52 52) u116 116),Z2659,Z2659⟩,(R Z4295 u90 90)⟩,⟨⟨(R u76 Z581 76),(R Z5411 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1761,Z6058,Z1761,Z1761⟩,⟨(R u57 Z3019 57),(R (R Z7817 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4967 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5534 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6360,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3376,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5632 u48 48),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u76 Z2275 76),Z6632,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3776,(R Z5207 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),Z5675,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),(R (R (R Z6704 u52 52) u111 111) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3835⟩,⟨⟨(R u7 Z338 7),(R Z5360 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1620 30),(R (R Z5847 u48 48) u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2842,Z7497,Z2842,Z2842⟩,(R Z4904 u84 84)⟩,⟨⟨Z620,Z5441,Z620,Z620⟩,⟨Z1820,Z6168,Z1820,Z1820⟩,Z3071,Z4988⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5567 u48 48) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),Z6448,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3501,(R (R Z5114 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5303 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1365 u28 28),Z5695,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6843 u28 28) u104 104),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3882⟩,⟨⟨(R u65 Z427 65),(R Z5379 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),(R Z5871 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z7676 u52 52) u116 116),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,Z4929⟩,⟨⟨Z679,Z5502,Z679,Z679⟩,⟨(R (R Z1869 u104 104) u116 116),Z6236,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3231,(R Z5022 u48 48)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5588,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2185,(R Z6514 u104 104),Z2185,Z2185⟩,Z3611,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5328 u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1450 30),(R Z5743 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z517 u12 12),(R (R Z5398 u48 48) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1746,Z6008,Z1746,Z1746⟩,⟨(R u121 Z2957 121),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4949 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5520 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,Z6304,Z1925,Z1925⟩,Z3328,(R Z5063 u84 84)⟩,⟨⟨Z1103,(R Z5610 u48 48),Z1103,Z1103⟩,⟨(R Z2241 u111 111),(R Z6584 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3712,(R Z5195 u90 90)⟩⟩,⟨⟨⟨Z270,(R Z5344 u90 90),Z270,Z270⟩,⟨Z1554,(R Z5796 u48 48),Z1554,Z1554⟩,⟨Z2665,(R (R Z7263 u52 52) u116 116),Z2665,Z2665⟩,Z4347⟩,⟨⟨(R u76 Z585 76),(R Z5415 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1765,(R Z6082 u104 104),Z1765,Z1765⟩,⟨(R u57 Z3029 57),(R (R (R Z7835 u52 52) u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4971 u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R Z5544 u48 48) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R (R Z6394 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3386,(R (R (R Z5081 u48 48) u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5644,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2279,Z6652,Z2279,Z2279⟩,Z3784,(R Z5223 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5258,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1277 121),Z5681,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R Z6726 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3858⟩,⟨⟨(R u7 Z342 7),(R Z5364 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1649,(R Z5853 u117 117),Z1649,Z1649⟩,⟨(R u87 Z2860 87),(R Z7512 u28 28),(R u87 Z2860 87),(R u87 Z2860 87)⟩,(R Z4909 u84 84)⟩,⟨⟨Z632,Z5448,Z632,Z632⟩,⟨Z1829,Z6184,Z1829,Z1829⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4993⟩,⟨⟨Z926,(R (R Z5571 u48 48) u93 93),Z926,Z926⟩,⟨(R u121 Z2121 121),Z6468,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3517,(R Z5118 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5313 u90 90) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1373,Z5701,Z1373,Z1373⟩,⟨Z2507,(R (R (R Z6876 u52 52) u104 104) u116 116),Z2507,Z2507⟩,(R Z4057 u90 90)⟩,⟨⟨(R Z461 u12 12),(R Z5384 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1704 65),Z5964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2945 57),(R (R Z7716 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4937 u90 90)⟩,⟨⟨(R Z701 u94 94),Z5508,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1885,Z6252,Z1885,Z1885⟩,(R (R Z3258 u111 111) u128 128),(R Z5039 u48 48)⟩,⟨⟨(R Z1046 u23 23),Z5592,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2189,(R (R Z6528 u52 52) u116 116),Z2189,Z2189⟩,Z3647,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5332 u90 90) u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1473 u61 61),(R Z5764 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2611 u118 118),(R (R Z7051 u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4261 u90 90)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5402 u48 48) u90 90),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1753,(R (R Z6024 u52 52) u116 116),Z1753,Z1753⟩,⟨(R u121 Z2961 121),(R (R Z7774 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4955⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5524 u93 93),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6328,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3351,(R Z5068 u84 84)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z5616,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2250,(R (R Z6596 u52 52) u116 116),Z2250,Z2250⟩,Z3733,(R Z5199 u90 90)⟩⟩,⟨⟨⟨Z293,(R (R Z5348 u90 90) u117 117),Z293,Z293⟩,⟨(R Z1574 u23 23),(R Z5811 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z7285 u52 52) u104 104) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u76 Z589 76),(R Z5420 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1788,Z6104,Z1788,Z1788⟩,⟨(R u57 Z3033 57),(R (R (R Z7848 u52 52) u104 104) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5550 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),Z6408,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3422,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨Z1200,Z5652,Z1200,Z1200⟩,⟨(R u76 Z2284 76),(R (R Z6666 u52 52) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3792,(R (R Z5228 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5274,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1305 30),(R Z5687 u48 48),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2394 126),(R Z6808 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3862⟩,⟨⟨(R u1 Z389 1),(R (R Z5369 u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5857 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2888,(R Z7578 u28 28),Z2888,Z2888⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5462,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1843 u52 52),Z6200,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R Z3121 u116 116),(R Z4998 u117 117)⟩,⟨⟨(R Z943 u23 23),(R (R Z5577 u93 93) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2145,(R (R Z6486 u52 52) u116 116),Z2145,Z2145⟩,Z3545,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5318 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1391,Z5705,Z1391,Z1391⟩,⟨(R u121 Z2535 121),(R (R Z6957 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u76 Z477 76),(R Z5389 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1720,Z5980,Z1720,Z1720⟩,⟨(R u121 Z2949 121),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4941 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5512 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,Z6268,Z1897,Z1897⟩,Z3318,Z5048⟩,⟨⟨Z1076,Z5598,Z1076,Z1076⟩,⟨Z2213,(R Z6548 u28 28),Z2213,Z2213⟩,Z3658,(R (R Z5172 u48 48) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5772 u48 48),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2634 u52 52),(R (R Z7143 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u76 Z577 76),(R Z5407 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1757,Z6048,Z1757,Z1757⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7792 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4959 u48 48)⟩,⟨⟨Z800,(R (R Z5528 u93 93) u117 117),Z800,Z800⟩,⟨Z1957,(R (R Z6342 u52 52) u116 116),Z1957,Z1957⟩,Z3357,(R Z5072 u84 84)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5623,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2270,(R Z6612 u104 104),Z2270,Z2270⟩,Z3756,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5352 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 Z1584 87),(R Z5828 u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2826,(R (R Z7341 u52 52) u116 116),Z2826,Z2826⟩,(R Z4411 u93 93)⟩,⟨⟨(R u76 Z593 76),(R Z5426 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1805,Z6120,Z1805,Z1805⟩,(R u121 Z3047 121),Z4979⟩,⟨⟨Z875,(R (R Z5559 u48 48) u93 93),Z875,Z875⟩,⟨(R Z2052 u48 48),Z6420,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3430,(R (R Z5103 u84 84) u93 93)⟩,⟨⟨(R Z1206 u23 23),Z5664,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2289,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2289,Z2289⟩,Z3806,(R Z5232 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5244,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1223,Z5670,Z1223,Z1223⟩,⟨(R Z2342 u111 111),(R (R Z6696 u52 52) u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3829⟩,⟨⟨(R u7 Z335 7),(R Z5357 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1606,Z5836,Z1606,Z1606⟩,⟨Z2836,(R (R Z7472 u52 52) u116 116),Z2836,Z2836⟩,Z4603⟩,⟨⟨(R u76 Z598 76),Z5434,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6160 u111 111),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z3058 121),Z4985⟩,⟨⟨Z909,(R Z5564 u93 93),Z909,Z909⟩,⟨(R u57 Z2089 57),(R Z6440 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3472,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5297 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1362 u28 28),(R Z5692 u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2426 u48 48),(R (R Z6837 u52 52) u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3875⟩,⟨⟨(R u65 Z421 65),(R Z5376 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),Z5866,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7633 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4925⟩,⟨⟨Z663,Z5480,Z663,Z663⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6226 u52 52) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u126 Z3205 126),Z5016⟩,⟨⟨Z973,(R Z5585 u93 93),Z973,Z973⟩,⟨(R (R Z2161 u46 46) u58 58),Z6504,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3579,(R Z5145 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5324 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z1439 76),(R Z5728 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2560,(R Z6993 u28 28),Z2560,Z2560⟩,(R Z4199 u93 93)⟩,⟨⟨Z493,(R Z5395 u90 90),Z493,Z493⟩,⟨Z1741,Z5996,Z1741,Z1741⟩,⟨(R u121 Z2954 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4946 u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R Z5517 u93 93) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6292,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3323,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z1082,Z5605,Z1082,Z1082⟩,⟨(R Z2238 u111 111),Z6572,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3689,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5341 u90 90),Z247,Z247⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5783 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2660 u116 116),(R (R Z7236 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u76 Z582 76),(R (R Z5412 u90 90) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1762,Z6060,Z1762,Z1762⟩,⟨(R u57 Z3020 57),(R (R (R Z7825 u52 52) u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4968 u93 93)⟩,⟨⟨(R u1 Z823 1),(R (R Z5535 u48 48) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R Z6364 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3382,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5633 u48 48),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2276,(R Z6636 u104 104),Z2276,Z2276⟩,Z3778,(R Z5208 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5251 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1250 57),(R Z5676 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2382 126),(R Z6708 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3837⟩,⟨⟨(R u7 Z339 7),(R Z5361 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1637,(R (R Z5849 u48 48) u117 117),Z1637,Z1637⟩,⟨(R Z2849 u23 23),(R (R Z7499 u52 52) u116 116),(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z621,Z5444,Z621,Z621⟩,⟨Z1822,Z6172,Z1822,Z1822⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4989⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5568 u48 48) u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z6452,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5304,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1366 u28 28),Z5696,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3883⟩,⟨⟨Z440,(R Z5381 u90 90),Z440,Z440⟩,⟨(R u65 Z1700 65),Z5872,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2939 57),(R (R (R Z7680 u52 52) u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4930 u48 48)⟩,⟨⟨Z680,(R Z5505 u117 117),Z680,Z680⟩,⟨(R (R Z1870 u104 104) u116 116),Z6240,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R Z3232 u61 61) u64 64),(R Z5032 u117 117)⟩,⟨⟨Z1023,Z5589,Z1023,Z1023⟩,⟨Z2186,(R Z6516 u104 104),Z2186,Z2186⟩,Z3613,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5329 u90 90) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1453 30),Z5744,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2596,(R (R Z7020 u52 52) u116 116),Z2596,Z2596⟩,Z4251⟩,⟨⟨Z519,(R (R (R Z5399 u48 48) u90 90) u117 117),Z519,Z519⟩,⟨Z1749,(R Z6012 u104 104),Z1749,Z1749⟩,⟨(R u121 Z2958 121),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4950 u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5521 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z6308,Z1928,Z1928⟩,Z3335,(R Z5065 u84 84)⟩,⟨⟨Z1108,Z5611,Z1108,Z1108⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,Z3713,(R Z5196 u90 90)⟩⟩,⟨⟨⟨Z271,(R (R Z5345 u48 48) u90 90),Z271,Z271⟩,⟨Z1557,(R Z5799 u48 48),Z1557,Z1557⟩,⟨Z2732,(R (R Z7270 u52 52) u116 116),Z2732,Z2732⟩,(R Z4371 u93 93)⟩,⟨⟨(R u76 Z586 76),(R Z5416 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1773,(R Z6092 u111 111),Z1773,Z1773⟩,⟨(R u57 Z3030 57),(R (R Z7838 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4972 u48 48) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5546 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R (R Z6396 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3388,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5648 u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u76 Z2281 76),(R Z6656 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3786,(R Z5224 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5267,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5682,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2390 126),(R Z6796 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3859⟩,⟨⟨(R u7 Z343 7),(R (R Z5366 u48 48) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1653 u94 94),Z5854,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u87 Z2869 87),Z7518,(R u87 Z2869 87),(R u87 Z2869 87)⟩,(R Z4911 u84 84)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5450 u117 117),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1831,Z6188,Z1831,Z1831⟩,(R (R Z3118 u116 116) u128 128),(R Z4995 u48 48)⟩,⟨⟨(R Z938 u23 23),(R (R Z5573 u93 93) u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2123 121),Z6472,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3519,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5314 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1376,(R Z5702 u117 117),Z1376,Z1376⟩,⟨(R u57 Z2509 57),(R (R Z6879 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u76 Z467 76),(R Z5385 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1706,Z5968,Z1706,Z1706⟩,⟨(R u57 Z2946 57),(R (R Z7721 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R Z702 u94 94),(R Z5509 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1888,(R Z6256 u28 28),Z1888,Z1888⟩,(R Z3259 u128 128),(R Z5040 u48 48)⟩,⟨⟨(R Z1047 u23 23),Z5593,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2196,Z6532,Z2196,Z2196⟩,Z3649,(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5333 u48 48) u90 90) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5768 u48 48),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7116 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u76 Z573 76),(R (R Z5404 u90 90) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1754,Z6028,Z1754,Z1754⟩,⟨(R u121 Z2962 121),(R (R Z7780 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4956⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5525 u48 48) u93 93),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6332 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3352,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z5618 u48 48),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2256,Z6600,Z2256,Z2256⟩,Z3735,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5349 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1577 u23 23),(R Z5818 u48 48),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7288 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u76 Z590 76),(R Z5421 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1790,Z6108,Z1790,Z1790⟩,⟨(R u57 Z3034 57),(R (R Z7851 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4976 u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z5552 u48 48) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),(R Z6412 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z1201,Z5655,Z1201,Z1201⟩,⟨(R u76 Z2286 76),(R (R Z6668 u52 52) u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3801,(R Z5229 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5276,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5688 u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,Z6814,Z2413,Z2413⟩,Z3863⟩,⟨⟨(R u1 Z392 1),(R Z5370 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5859 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7584,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4920 u84 84)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5463,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1846,Z6208,Z1846,Z1846⟩,(R (R Z3123 u116 116) u128 128),Z5000⟩,⟨⟨Z958,(R Z5579 u93 93),Z958,Z958⟩,⟨Z2151,(R (R Z6488 u52 52) u116 116),Z2151,Z2151⟩,Z3546,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5319 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1393,Z5706,Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R Z6972 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u76 Z479 76),(R (R Z5390 u48 48) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1723,Z5984,Z1723,Z1723⟩,⟨(R u121 Z2950 121),(R Z7741 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4942 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5513 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1902,Z6272,Z1902,Z1902⟩,Z3319,Z5050⟩,⟨⟨Z1077,Z5599,Z1077,Z1077⟩,⟨Z2224,(R (R Z6560 u28 28) u111 111),Z2224,Z2224⟩,Z3663,(R (R (R Z5174 u48 48) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5337 u90 90) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5773 u48 48),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2635 u52 52),(R (R Z7156 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4285 u48 48) u90 90)⟩,⟨⟨(R u76 Z578 76),(R (R Z5408 u90 90) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1758,Z6050,Z1758,Z1758⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7801 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4961⟩,⟨⟨(R u76 Z803 76),(R Z5529 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6348,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3372,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5625 u48 48),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2271,(R Z6618 u111 111),Z2271,Z2271⟩,Z3757,(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5353 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1586,Z5829,Z1586,Z1586⟩,⟨Z2827,(R (R Z7375 u52 52) u116 116),Z2827,Z2827⟩,(R Z4415 u93 93)⟩,⟨⟨(R u76 Z594 76),(R (R Z5427 u93 93) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6124,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u121 Z3048 121),Z4980⟩,⟨⟨Z877,(R Z5560 u93 93),Z877,Z877⟩,⟨Z2053,Z6424,Z2053,Z2053⟩,Z3443,(R (R Z5106 u84 84) u93 93)⟩,⟨⟨(R Z1207 u23 23),(R Z5665 u48 48),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2310,(R (R (R Z6684 u52 52) u104 104) u116 116),Z2310,Z2310⟩,Z3823,(R Z5234 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5246,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5672,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2344 u111 111),Z6700,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3830⟩,⟨⟨(R u7 Z336 7),(R Z5358 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1609 30),(R Z5844 u48 48),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2837,(R (R Z7484 u52 52) u116 116),Z2837,Z2837⟩,Z4691⟩,⟨⟨Z599,Z5435,Z599,Z599⟩,⟨Z1818,(R (R Z6162 u52 52) u116 116),Z1818,Z1818⟩,(R u121 Z3059 121),Z4986⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5565 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R (R Z6442 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3498,(R (R Z5112 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5301,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1363 u28 28),Z5693,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2427,(R Z6840 u28 28),Z2427,Z2427⟩,Z3880⟩,⟨⟨(R u65 Z422 65),(R Z5377 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),Z5868,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7641 u52 52) u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,Z4926⟩,⟨⟨(R u30 Z664 30),Z5487,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1866 u104 104),(R (R Z6228 u52 52) u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z5017 u117 117)⟩,⟨⟨Z976,(R Z5586 u93 93),Z976,Z976⟩,⟨(R (R Z2162 u46 46) u58 58),Z6508,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3591,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5326 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5729,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6995 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4201⟩,⟨⟨(R Z514 u12 12),(R Z5396 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨(R u121 Z2955 121),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4947 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5518 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6296,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3324,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨Z1088,Z5607,Z1088,Z1088⟩,⟨Z2239,Z6576,Z2239,Z2239⟩,Z3691,(R Z5193 u90 90)⟩⟩,⟨⟨⟨Z268,(R Z5342 u90 90),Z268,Z268⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5785 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2661 u116 116),(R (R Z7246 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u76 Z583 76),(R (R Z5413 u90 90) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1763,Z6068,Z1763,Z1763⟩,⟨(R u57 Z3021 57),(R (R Z7828 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4969 u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5538 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z6368,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3384,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5636 u48 48),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u76 Z2277 76),(R Z6644 u111 111),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3780,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5252,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1251 57),Z5677,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2384 126),(R (R Z6710 u52 52) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3839⟩,⟨⟨(R u7 Z340 7),(R Z5362 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1638,(R Z5850 u48 48),Z1638,Z1638⟩,⟨Z2856,(R Z7502 u28 28),Z2856,Z2856⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z623,Z5445,Z623,Z623⟩,⟨Z1823,Z6176,Z1823,Z1823⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4990⟩,⟨⟨Z917,(R (R Z5569 u48 48) u93 93),Z917,Z917⟩,⟨(R u121 Z2117 121),(R Z6456 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505,(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5306,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R Z5698 u117 117),Z1369,Z1369⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z6861 u52 52) u116 116),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3884⟩,⟨⟨Z459,(R Z5382 u90 90),Z459,Z459⟩,⟨(R u65 Z1701 65),Z5956,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2940 57),(R (R Z7683 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4931⟩,⟨⟨Z683,Z5506,Z683,Z683⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,(R (R Z3233 u61 61) u64 64),(R Z5037 u48 48)⟩,⟨⟨Z1032,Z5590,Z1032,Z1032⟩,⟨Z2187,(R Z6524 u111 111),Z2187,Z2187⟩,Z3642,(R Z5154 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5330 u90 90) u93 93),Z141,Z141⟩,⟨(R u30 Z1455 30),Z5746,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7032 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u76 Z522 76),(R (R Z5400 u48 48) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1750,(R Z6020 u111 111),Z1750,Z1750⟩,⟨(R u121 Z2959 121),(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4951 u90 90)⟩,⟨⟨Z758,(R Z5522 u93 93),Z758,Z758⟩,⟨Z1931,Z6316,Z1931,Z1931⟩,Z3337,(R (R Z5066 u48 48) u84 84)⟩,⟨⟨Z1114,Z5612,Z1114,Z1114⟩,⟨Z2244,(R Z6592 u111 111),Z2244,Z2244⟩,Z3716,(R Z5197 u90 90)⟩⟩,⟨⟨⟨Z290,(R Z5346 u90 90),Z290,Z290⟩,⟨Z1560,(R Z5800 u48 48),Z1560,Z1560⟩,⟨Z2735,(R (R Z7276 u52 52) u116 116),Z2735,Z2735⟩,(R (R Z4393 u48 48) u93 93)⟩,⟨⟨(R u76 Z587 76),(R Z5418 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1779,(R (R Z6094 u52 52) u116 116),Z1779,Z1779⟩,⟨(R u57 Z3031 57),(R (R Z7842 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4973 u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z5547 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z6400,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z1182,(R Z5649 u117 117),Z1182,Z1182⟩,⟨Z2282,Z6660,Z2282,Z2282⟩,Z3787,(R Z5225 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5270 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1293 30),Z5684,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2391 126),Z6802,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3860⟩,⟨⟨(R u7 Z344 7),(R Z5367 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5855,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2872 u103 103) u117 117),(R (R Z7520 u52 52) u116 116),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,(R (R Z4914 u48 48) u84 84)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5452,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1836,Z6192,Z1836,Z1836⟩,(R (R Z3119 u116 116) u128 128),Z4996⟩,⟨⟨(R Z940 u23 23),(R Z5574 u93 93),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2125 121),(R Z6476 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3521,(R Z5124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5315 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1389,(R Z5703 u117 117),Z1389,Z1389⟩,⟨(R u57 Z2512 57),(R (R Z6899 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u76 Z470 76),(R (R Z5386 u90 90) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1712,Z5972,Z1712,Z1712⟩,⟨(R u57 Z2947 57),(R (R (R Z7725 u52 52) u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4939 u90 90)⟩,⟨⟨(R Z703 u94 94),(R Z5510 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1893,Z6260,Z1893,Z1893⟩,(R (R Z3260 u111 111) u128 128),Z5046⟩,⟨⟨(R Z1049 u23 23),(R Z5594 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2198,(R Z6534 u28 28),Z2198,Z2198⟩,Z3651,(R Z5169 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5334 u90 90) u93 93),Z164,Z164⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5770 u48 48) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2613,(R (R Z7126 u52 52) u116 116),Z2613,Z2613⟩,(R Z4271 u90 90)⟩,⟨⟨(R u76 Z574 76),(R Z5405 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1755,Z6036,Z1755,Z1755⟩,⟨(R u121 Z2963 121),(R (R Z7785 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4957⟩,⟨⟨(R u76 Z796 76),(R Z5526 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6336,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3353,(R Z5070 u84 84)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z5619,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6604,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3738,(R (R Z5201 u48 48) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5350 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1578 u23 23),(R (R Z5819 u48 48) u117 117),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7292 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u76 Z591 76),(R Z5423 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1793,Z6112,Z1793,Z1793⟩,(R u121 Z3045 121),(R Z4977 u93 93)⟩,⟨⟨Z859,(R Z5554 u93 93),Z859,Z859⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3427,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R Z1203 u23 23),(R Z5656 u48 48),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u76 Z2287 76),Z6672,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3803,(R Z5230 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5287,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1341,(R (R Z5689 u48 48) u117 117),Z1341,Z1341⟩,⟨Z2415,(R (R Z6816 u52 52) u116 116),Z2415,Z2415⟩,Z3864⟩,⟨⟨(R u1 Z398 1),(R Z5372 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,Z5861,Z1659,Z1659⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7586 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4921 u90 90)⟩,⟨⟨Z652,(R Z5466 u48 48),Z652,Z652⟩,⟨Z1848,Z6212,Z1848,Z1848⟩,(R u126 (R u121 Z3151 121) 126),Z5001⟩,⟨⟨(R u87 Z961 87),(R Z5580 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6492,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3550,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5320 u48 48) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z1426 76),(R Z5710 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2542 121),(R (R Z6980 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4145 u84 84)⟩,⟨⟨(R u76 Z481 76),(R Z5391 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1724,Z5986,Z1724,Z1724⟩,⟨(R u121 Z2951 121),(R Z7742 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4943 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5514 u48 48) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6276 u104 104),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3320,(R Z5051 u117 117)⟩,⟨⟨(R u30 Z1078 30),(R Z5601 u48 48),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2230,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2230,Z2230⟩,Z3671,(R (R Z5175 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5338 u90 90) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5779 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2637 u52 52),(R (R (R Z7165 u52 52) u104 104) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4287 u48 48) u90 90)⟩,⟨⟨(R u76 Z579 76),(R Z5409 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1759,Z6052,Z1759,Z1759⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7810 u52 52) u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4962 u117 117)⟩,⟨⟨Z811,(R Z5530 u93 93),Z811,Z811⟩,⟨(R (R Z1974 u104 104) u118 118),Z6352,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3373,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5629,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u76 Z2272 76),(R (R Z6622 u52 52) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3763,(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5354 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 Z1588 87),Z5831,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2828,(R (R Z7381 u52 52) u116 116),Z2828,Z2828⟩,(R Z4419 u93 93)⟩,⟨⟨(R u76 Z595 76),(R Z5429 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6128,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z3055 121),Z4981⟩,⟨⟨Z879,(R Z5561 u93 93),Z879,Z879⟩,⟨(R Z2055 u48 48),Z6428,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3469,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R u87 Z1210 87),Z5666,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6688 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3824,Z5237⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20958 ok20958)
