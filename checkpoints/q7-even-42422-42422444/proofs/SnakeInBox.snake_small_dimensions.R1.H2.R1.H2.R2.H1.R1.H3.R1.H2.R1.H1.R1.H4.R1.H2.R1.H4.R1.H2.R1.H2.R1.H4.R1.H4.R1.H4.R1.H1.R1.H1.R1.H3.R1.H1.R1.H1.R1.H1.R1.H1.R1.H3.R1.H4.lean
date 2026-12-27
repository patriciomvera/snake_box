import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s10070 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1794253) (lf 1117021365884239974) (lf 1204357)) (node (lf 120409073901723) (lf 9372026984762366017742) (lf 120409073901723) (lf 120409073901723)) (node (lf 792728653582860428) (lf 2031755) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13624729795) (lf 17047519358) (lf 13624729795) (lf 13624729795))) (node (node (lf 13221666949) (lf 1144036915530023070) (lf 999903583229689918) (lf 13221666949)) (node (lf 1008911880453079196) (lf 1859763) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953460909) (lf 136354072682586) (lf 12953460909) (lf 12953460909)) (node (lf 7822338331541218279556) (lf 123159530864736) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 7527046286980775231620) (lf 61029942616135) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517413499013) (lf 140204243271902) (lf 99517413499013) (lf 99517413499013)) (node (lf 99517749035156) (lf 2031796) (lf 99517749035156) (lf 99517749035156)) (node (lf 129206509461699) (lf 136354877718582) (lf 129206509461699) (lf 129206509461699))) (node (node (lf 11879587985) (lf 130857656139978) (lf 11879587985) (lf 11879587985)) (node (lf 96768164659336) (lf 3457393) (lf 96768164659336) (lf 96768164659336)) (node (lf 140200686117051) (lf 14631469146) (lf 140200686117051) (lf 140200686117051)) (node (lf 114912858317001) (lf 1144030867007455304) (lf 114912858317001) (lf 114912858317001)))) (node (node (node (lf 1597575) (lf 1843357) (lf 1144050660498456682) (lf 1597575)) (node (lf 10537361557) (lf 9372026984762097385646) (lf 10537361557) (lf 10537361557)) (node (lf 12819243183) (lf 1144000076588236828) (lf 12819243183) (lf 12819243183)) (node (lf 15235375299) (lf 17047683198) (lf 15235375299) (lf 15235375299))) (node (node (lf 1630343) (lf 15369789635) (lf 8781560015069509140550) (lf 1630343)) (node (lf 11476983971) (lf 16712130791) (lf 11476983971) (lf 11476983971)) (node (lf 16174817457) (lf 1144037459983581280) (lf 16174817457) (lf 16174817457)) (node (lf 127007083520195) (lf 131955623886960) (lf 127007083520195) (lf 127007083520195))) (node (node (lf 1302667) (lf 127008828350631) (lf 1302667) (lf 1302667)) (node (lf 15503515811) (lf 3383707) (lf 15503515811) (lf 15503515811)) (node (lf 16711622837) (lf 17046683702) (lf 16711622837) (lf 16711622837)) (node (lf 8634058123378647646346) (lf 1026932878112030784) (lf 8634058123378647646346) (lf 8634058123378647646346))) (node (node (lf 12013707411) (lf 1071985919098699946) (lf 12013707411) (lf 12013707411)) (node (lf 1400875) (lf 3383707) (lf 1400875) (lf 1400875)) (node (lf 1144019871287689374) (lf 15033172054) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 132506252353737) (lf 136354878619750) (lf 132506252353737) (lf 132506252353737)))) (node (node (node (lf 1597603) (lf 53332690034775) (lf 104465013653546) (lf 1597603)) (node (lf 14966595743) (lf 16175186128) (lf 14966595743) (lf 14966595743)) (node (lf 16040452267) (lf 119856096297014) (lf 16040452267) (lf 16040452267)) (node (lf 125907840311491) (lf 136353670332460) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 1155211) (lf 15504007331) (lf 1155211) (lf 1155211)) (node (lf 12148056227) (lf 16712122552) (lf 12148056227) (lf 12148056227)) (node (lf 12148170915) (lf 16644407340) (lf 12148170915) (lf 12148170915)) (node (lf 114912455614601) (lf 131956697628784) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 1695903) (lf 1071983720075411622) (lf 1695903) (lf 1695903)) (node (lf 12416589991) (lf 3522881) (lf 12416589991) (lf 12416589991)) (node (lf 104466155454618) (lf 15302393920) (lf 104466155454618) (lf 104466155454618)) (node (lf 14027448523) (lf 136354744238144) (lf 14027448523) (lf 14027448523))) (node (node (lf 99516339626117) (lf 69826438324327) (lf 99516339626117) (lf 99516339626117)) (node (lf 129205167038635) (lf 3539327) (lf 129205167038635) (lf 129205167038635)) (node (lf 175926223028256) (lf 15302606938) (lf 175926223028256) (lf 175926223028256)) (node (lf 14295916691) (lf 136354072313942) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 11074084997) (lf 1144037465621479630) (lf 999900282681540634) (lf 11074084997)) (node (lf 53330676293661) (lf 2023651) (lf 53330676293661) (lf 53330676293661)) (node (lf 62126769446957) (lf 16644735111) (lf 62126769446957) (lf 62126769446957)) (node (lf 117111478853765) (lf 1144050656337707052) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 42334217805837) (lf 15369781444) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148121765) (lf 210015244632158) (lf 12148121765) (lf 12148121765)) (node (lf 101716973740181) (lf 14631207002) (lf 101716973740181) (lf 101716973740181)) (node (lf 114362699792520) (lf 136352864206902) (lf 114362699792520) (lf 114362699792520))) (node (node (lf 11879456909) (lf 61030076604459) (lf 11879456909) (lf 11879456909)) (node (lf 11879620745) (lf 3514795) (lf 11879620745) (lf 11879620745)) (node (lf 69823350956091) (lf 14228750412) (lf 69823350956091) (lf 69823350956091)) (node (lf 14966972619) (lf 1144050657679884352) (lf 14966972619) (lf 14966972619))) (node (node (lf 954862087519248516) (lf 132507192058063) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8633859947400709554314) (lf 12483387450) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13356277955) (lf 16644833376) (lf 13356277955) (lf 13356277955)) (node (lf 190221820584010) (lf 136354744500320) (lf 190221820584010) (lf 190221820584010))))) (node (node (node (node (lf 1335429) (lf 1794205) (lf 1117024664419172454) (lf 1335429)) (node (lf 8043492070650799079562) (lf 9372026984762366017710) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95119165653132) (lf 17046790270) (lf 95119165653132) (lf 95119165653132)) (node (lf 14161600707) (lf 16644882534) (lf 14161600707) (lf 14161600707))) (node (node (lf 13221798021) (lf 123709957996704) (lf 999910180299456586) (lf 13221798021)) (node (lf 1008911880453062800) (lf 1728691) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11879686289) (lf 136354072715354) (lf 11879686289) (lf 11879686289)) (node (lf 8412670170696942895236) (lf 15302557876) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 1302673) (lf 61029942616103) (lf 1302673) (lf 1302673)) (node (lf 125906229502117) (lf 140204243271870) (lf 125906229502117) (lf 125906229502117)) (node (lf 101167217803412) (lf 12482723894) (lf 101167217803412) (lf 101167217803412)) (node (lf 8043708269824413548682) (lf 139654620758070) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 14027071633) (lf 130857656139946) (lf 14027071633) (lf 14027071633)) (node (lf 101166211170440) (lf 3482023) (lf 101166211170440) (lf 101166211170440)) (node (lf 140200686117039) (lf 15034122336) (lf 140200686117039) (lf 140200686117039)) (node (lf 132505178595529) (lf 1117012567777820744) (lf 132505178595529) (lf 132505178595529)))) (node (node (node (lf 1335435) (lf 1745101) (lf 1144050660901109872) (lf 1335435)) (node (lf 10805813397) (lf 9372022478413690945710) (lf 10805813397) (lf 10805813397)) (node (lf 16040468655) (lf 136350985707564) (lf 16040468655) (lf 16040468655)) (node (lf 8338874188302428700867) (lf 1116998272247398444) (lf 8338874188302428700867) (lf 8338874188302428700867))) (node (node (lf 13490004101) (lf 15369789603) (lf 13490004101) (lf 13490004101)) (node (lf 12013887651) (lf 17114783975) (lf 12013887651) (lf 12013887651)) (node (lf 16174686353) (lf 1144042957541720170) (lf 16174686353) (lf 16174686353)) (node (lf 127007486189767) (lf 16644735156) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 1433739) (lf 135805726941351) (lf 1433739) (lf 1433739)) (node (lf 15503581351) (lf 3359035) (lf 15503581351) (lf 15503581351)) (node (lf 16711688377) (lf 105565599039546) (lf 16711688377) (lf 16711688377)) (node (lf 8634058124478159274122) (lf 1026940574693539904) (lf 8634058124478159274122) (lf 8634058124478159274122))) (node (node (lf 14161191059) (lf 62129856929895) (lf 14161191059) (lf 14161191059)) (node (lf 58827831877675) (lf 3408255) (lf 58827831877675) (lf 58827831877675)) (node (lf 1144019871287591070) (lf 2031702) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 132505178546321) (lf 136355147055210) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 7158066364012550996100) (lf 69825498701915) (lf 122059347443786) (lf 7158066364012550996100)) (node (lf 12819095707) (lf 16175186096) (lf 12819095707) (lf 12819095707)) (node (lf 12819226791) (lf 123154631229494) (lf 12819226791) (lf 12819226791)) (node (lf 125908377182403) (lf 1117012565898772524) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 1269899) (lf 15772442819) (lf 1269899) (lf 1269899)) (node (lf 15369281699) (lf 16712122552) (lf 15369281699) (lf 15369281699)) (node (lf 12148170899) (lf 13423247432) (lf 12148170899) (lf 12148170899)) (node (lf 114362699792580) (lf 139653279023230) (lf 114362699792580) (lf 114362699792580))) (node (node (lf 1695919) (lf 1108012517094375590) (lf 1695919) (lf 1695919)) (node (lf 11879637129) (lf 3547567) (lf 11879637129) (lf 11879637129)) (node (lf 102816283967642) (lf 16644571200) (lf 102816283967642) (lf 102816283967642)) (node (lf 14027448519) (lf 1144039662563606592) (lf 14027448519) (lf 14027448519))) (node (node (lf 117110136348821) (lf 132507192090855) (lf 117110136348821) (lf 117110136348821)) (node (lf 102816082649251) (lf 10470121500) (lf 102816082649251) (lf 102816082649251)) (node (lf 106115624272048) (lf 16644784218) (lf 106115624272048) (lf 106115624272048)) (node (lf 117112082825364) (lf 136354475016278) (lf 117112082825364) (lf 117112082825364)))) (node (node (node (lf 10000375941) (lf 1008928926708908190) (lf 7453376409769309945894) (lf 10000375941)) (node (lf 123705863954589) (lf 2023635) (lf 123705863954589) (lf 123705863954589)) (node (lf 11879702701) (lf 16644735115) (lf 11879702701) (lf 11879702701)) (node (lf 125907571875973) (lf 116561924227148) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 6346382602072256233604) (lf 15369781412) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15369347237) (lf 210015244632126) (lf 15369347237) (lf 15369347237)) (node (lf 99517816152213) (lf 15033860192) (lf 99517816152213) (lf 99517816152213)) (node (lf 114362699776136) (lf 16644735030) (lf 114362699776136) (lf 114362699776136))) (node (node (lf 14026940557) (lf 199018987479114) (lf 14026940557) (lf 14026940557)) (node (lf 12416491657) (lf 3391851) (lf 12416491657) (lf 12416491657)) (node (lf 69823350956087) (lf 15302492236) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040714443) (lf 1117004871196311624) (lf 16040714443) (lf 16040714443))) (node (node (lf 50031738724379) (lf 132507192058031) (lf 50031738724379) (lf 50031738724379)) (node (lf 8633913990596238000266) (lf 1138774) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13624713411) (lf 139653010145376) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 136354878750822) (lf 999919527894007962) (lf 999919527894007962))))) (node (node (node (node (lf 1597573) (lf 1843413) (lf 1144050660230021222) (lf 1597573)) (node (lf 8043618172539877081226) (lf 8855513644349823500462) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96768634421388) (lf 85771235541020) (lf 96768634421388) (lf 96768634421388)) (node (lf 15235342531) (lf 16644915306) (lf 15235342531) (lf 15235342531))) (node (node (lf 1122439) (lf 15504023779) (lf 1071978769453793374) (lf 1122439)) (node (lf 11208532131) (lf 135255098540210) (lf 11208532131) (lf 11208532131)) (node (lf 16174686381) (lf 1144034161448697946) (lf 16174686381) (lf 16174686381)) (node (lf 8412670172895966150788) (lf 126458065748070) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 1433745) (lf 57731273252903) (lf 1433745) (lf 1433745)) (node (lf 125905692565637) (lf 140204243140798) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953526453) (lf 12885426230) (lf 12953526453) (lf 12953526453)) (node (lf 8634004080183119200394) (lf 1116998273186922554) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 14027202705) (lf 130857655943338) (lf 14027202705) (lf 14027202705)) (node (lf 101166882275464) (lf 3416479) (lf 101166882275464) (lf 101166882275464)) (node (lf 140200686117023) (lf 2031828) (lf 140200686117023) (lf 140200686117023)) (node (lf 132505178579145) (lf 1117021363870974024) (lf 132505178579145) (lf 132505178579145)))) (node (node (node (lf 1335443) (lf 1745053) (lf 87970325725196) (lf 1335443)) (node (lf 10805829787) (lf 1657386792662138960) (lf 10805829787) (lf 10805829787)) (node (lf 11745452199) (lf 14228217910) (lf 11745452199) (lf 11745452199)) (node (lf 117111478853827) (lf 1117002670293975084) (lf 117111478853827) (lf 117111478853827))) (node (node (lf 13490069641) (lf 15772475619) (lf 13490069641) (lf 13490069641)) (node (lf 15235113123) (lf 139654621749478) (lf 15235113123) (lf 15235113123)) (node (lf 8855301943827497320592) (lf 15302098972) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 927851487757353094) (lf 139652205281406) (lf 927851487757353094) (lf 927851487757353094))) (node (node (lf 1695883) (lf 135805189808295) (lf 1695883) (lf 1695883)) (node (lf 1035923583015338118) (lf 3391803) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 172627486793770) (lf 16644522042) (lf 172627486793770) (lf 172627486793770)) (node (lf 1679437) (lf 1035953271506518080) (lf 1679437) (lf 1679437))) (node (node (lf 99516339626131) (lf 69826572574827) (lf 99516339626131) (lf 99516339626131)) (node (lf 102815948431523) (lf 3473791) (lf 102815948431523) (lf 102815948431523)) (node (lf 1144019321196232862) (lf 17046683734) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8855446076609906966672) (lf 139654621462654) (lf 8855446076609906966672) (lf 8855446076609906966672)))) (node (node (node (lf 9463472261) (lf 69825498701911) (lf 828747003226963980) (lf 9463472261)) (node (lf 14966579355) (lf 132507124760752) (lf 14966579355) (lf 14966579355)) (node (lf 16040452263) (lf 116561655423048) (lf 16040452263) (lf 16040452263)) (node (lf 125907840344261) (lf 1117019162968637484) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 1400971) (lf 15772442787) (lf 1400971) (lf 1400971)) (node (lf 125905692565667) (lf 16712122552) (lf 125905692565667) (lf 125905692565667)) (node (lf 12550824099) (lf 1736884) (lf 12550824099) (lf 12550824099)) (node (lf 936859236700815496) (lf 136351924568118) (lf 936859236700815496) (lf 936859236700815496))) (node (node (lf 7600842271574581133446) (lf 1108016365720617126) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416508041) (lf 3473755) (lf 12416508041) (lf 12416508041)) (node (lf 1564735) (lf 139650862661696) (lf 1564735) (lf 1564735)) (node (lf 16040730831) (lf 1117019164310814784) (lf 16040730831) (lf 16040730831))) (node (node (lf 117110136283269) (lf 132507192090799) (lf 117110136283269) (lf 117110136283269)) (node (lf 129205167022243) (lf 11543863340) (lf 129205167022243) (lf 129205167022243)) (node (lf 106115624272032) (lf 139652607492186) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510272585) (lf 16644866134) (lf 6510272585) (lf 6510272585)))) (node (node (node (lf 11074117765) (lf 1144037465621479582) (lf 8781559997477323096102) (lf 11074117765)) (node (lf 106113677893777) (lf 2023603) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953460911) (lf 128652189450326) (lf 12953460911) (lf 12953460911)) (node (lf 125908377247941) (lf 125358017249356) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 7526974222789667537028) (lf 125909249589412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148056197) (lf 210015244501054) (lf 12148056197) (lf 12148056197)) (node (lf 101167217918116) (lf 1867956) (lf 101167217918116) (lf 101167217918116)) (node (lf 58829979623499) (lf 126459138850870) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 10805715081) (lf 199018987479082) (lf 10805715081) (lf 10805715081)) (node (lf 12416589961) (lf 3457387) (lf 12416589961) (lf 12416589961)) (node (lf 69823216705591) (lf 16644669516) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040845519) (lf 1035944475950366792) (lf 16040845519) (lf 16040845519))) (node (node (lf 102814874558611) (lf 140203773485263) (lf 102814874558611) (lf 102814874558611)) (node (lf 8633913991695749628042) (lf 14630871130) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161584323) (lf 15705342058) (lf 14161584323) (lf 14161584323)) (node (lf 1843419) (lf 136355147186282) (lf 1843419) (lf 1843419))))) (node (node (node (node (lf 1335431) (lf 1843405) (lf 1117024664687607914) (lf 1335431)) (node (lf 88521223397525) (lf 9372026984762365821102) (lf 88521223397525) (lf 88521223397525)) (node (lf 11879702699) (lf 136349911965724) (lf 11879702699) (lf 11879702699)) (node (lf 14161633475) (lf 16644964464) (lf 14161633475) (lf 14161633475))) (node (node (lf 1368199) (lf 15772459235) (lf 1071961172301643838) (lf 1368199)) (node (lf 11476967587) (lf 17114800375) (lf 11476967587) (lf 11476967587)) (node (lf 12953460881) (lf 136354475335776) (lf 12953460881) (lf 12953460881)) (node (lf 113812943986883) (lf 128657089003626) (lf 113812943986883) (lf 113812943986883))) (node (node (lf 1695889) (lf 131407143526567) (lf 1695889) (lf 1695889)) (node (lf 125906229436549) (lf 3482023) (lf 125906229436549) (lf 125906229436549)) (node (lf 136902151184565) (lf 2031670) (lf 136902151184565) (lf 136902151184565)) (node (lf 8634058124478226456714) (lf 1144050657277231162) (lf 8634058124478226456714) (lf 8634058124478226456714))) (node (node (lf 10403094675) (lf 129207784521898) (lf 10403094675) (lf 10403094675)) (node (lf 101166882259080) (lf 3359103) (lf 101166882259080) (lf 101166882259080)) (node (lf 1144019871287689390) (lf 14630469718) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 114912724066449) (lf 16644866260) (lf 114912724066449) (lf 114912724066449)))) (node (node (node (lf 1597587) (lf 1679517) (lf 122056126218266) (lf 1597587)) (node (lf 12819112095) (lf 1657386792662138928) (lf 12819112095) (lf 12819112095)) (node (lf 12819226795) (lf 9328836662) (lf 12819226795) (lf 12819226795)) (node (lf 125907571876035) (lf 1117004869317263404) (lf 125907571876035) (lf 125907571876035))) (node (node (lf 900799099506311300) (lf 15504007363) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8338730055520019054755) (lf 2040054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12550840499) (lf 16644276252) (lf 12550840499) (lf 12550840499)) (node (lf 1035941177349128326) (lf 128658162745450) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 1433759) (lf 1108016365720846534) (lf 1433759) (lf 1433759)) (node (lf 11208532105) (lf 3375425) (lf 11208532105) (lf 11208532105)) (node (lf 104466155454634) (lf 139650460008506) (lf 104466155454634) (lf 104466155454634)) (node (lf 114912724033677) (lf 1053967670016032832) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 117110136283283) (lf 69826572574823) (lf 117110136283283) (lf 117110136283283)) (node (lf 129204227498147) (lf 3506559) (lf 129204227498147) (lf 129204227498147)) (node (lf 175926223028272) (lf 123159932829786) (lf 175926223028272) (lf 175926223028272)) (node (lf 14295916739) (lf 125358956036182) (lf 14295916739) (lf 14295916739)))) (node (node (node (lf 10000343173) (lf 69825364451415) (lf 828755800259641370) (lf 10000343173)) (node (lf 14966841503) (lf 16174940336) (lf 14966841503) (lf 14966841503)) (node (lf 16040583343) (lf 136353133191244) (lf 16040583343) (lf 16040583343)) (node (lf 125908377215173) (lf 1117021361991925804) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1663115) (lf 8634112179769926238370) (lf 1663115) (lf 1663115)) (node (lf 125906229436579) (lf 2039992) (lf 125906229436579) (lf 125906229436579)) (node (lf 12550824083) (lf 1474646) (lf 12550824083) (lf 12550824083)) (node (lf 110514207752328) (lf 136352327270454) (lf 110514207752328) (lf 110514207752328))) (node (node (lf 9731940489) (lf 62129454243913) (lf 9731940489) (lf 9731940489)) (node (lf 12416589989) (lf 3490139) (lf 12416589989) (lf 12416589989)) (node (lf 35738356244535) (lf 16644636744) (lf 35738356244535) (lf 35738356244535)) (node (lf 13893198023) (lf 1117021363334103104) (lf 13893198023) (lf 13893198023))) (node (node (lf 954848892909928580) (lf 140203907735783) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6862972516324592599178) (lf 1474695) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115221553312) (lf 15302656096) (lf 106115221553312) (lf 106115221553312)) (node (lf 1794139) (lf 1117015867520712794) (lf 1794139) (lf 1794139)))) (node (node (node (lf 13221601413) (lf 1144037465621381278) (lf 999900283755282474) (lf 13221601413)) (node (lf 1008894837821505680) (lf 1859795) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16174686383) (lf 1008926172627337306) (lf 16174686383) (lf 16174686383)) (node (lf 125907840311429) (lf 119860995981402) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 7527046286980976582794) (lf 15369535652) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15369412773) (lf 140204310388927) (lf 15369412773) (lf 15369412773)) (node (lf 101167217918100) (lf 15704948842) (lf 101167217918100) (lf 101167217918100)) (node (lf 129206375243971) (lf 16644866102) (lf 129206375243971) (lf 129206375243971))) (node (node (lf 14026940553) (lf 131407411962027) (lf 14026940553) (lf 14026940553)) (node (lf 101166882275492) (lf 3375473) (lf 101166882275492) (lf 101166882275492)) (node (lf 106115691405471) (lf 1736790) (lf 106115691405471) (lf 106115691405471)) (node (lf 62127843418185) (lf 1053958874459881544) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 120409073885339) (lf 140203773452495) (lf 120409073885339) (lf 120409073885339)) (node (lf 96768634470564) (lf 2031751) (lf 96768634470564) (lf 96768634470564)) (node (lf 15235326147) (lf 2031844) (lf 15235326147) (lf 15235326147)) (node (lf 1794261) (lf 139654621593726) (lf 1794261) (lf 1794261))))))
set_option maxRecDepth 524288 in
private def p10070 : Prog := (q (q (ReplayFast.packedGroup 6 0x7dc011407d825e029c04483328047008c03e820d07d501f605b833e804702b401180af047a0c8403e40af816e0ce2056c0ad004602bc11e832700f902be10680b7074102b6107820d015a0fb410680b7075902b6011820d015a08f418c807c815b084c10680b7073602bc0de80ad0432104a05bc12f039901f60978337016e03cc09b823900fa08ea0e6c149088901f603e82cc818f07440e34023841a008c1b240af87360e7c1d381bd0609008e107820d06b208341b181cd041a0c7409780af00fa0cdc063802303ea0d7a011c1cd07be0f8418a81bd04260ae41ee82a90045031e1068360816f01c40638140804702240118141054a08a405b431d873e0e9c0de844106390ca60a382b6862f054c2288150851f04641474107820e053a11ec20d075504de0538317026a04dc03d40af815e10d408780030022068411e422b800600440d040f3845608a419440af854208ac0874007800e02bc0798054866f00cc005810e814f043c0538152866702fc0a0425d84d60972195c33303ea0cda194c329002601f40874329826a04dc009432582c205d20b7c11902dd0c8e08380f882e306f40b8431784720c5c11f4313844a08f2100c087010507160e2831304160802184c21306110c7e10b821307e5043e0a98151021e03e2189c1ff038902ce11580b3047502d611580b504750ad615a8250838b071405683a285b709c418982db05750c761cf83ad07420e9410982b8862305ac0a742b986260b6c13882b8849f03e40a742018622071a0e5c29d0542093a056c0ad0622072a0e2c2010389067e11f823b033e112a18dc12902e50c5e1508434822304440a742e182560b82148c1e5052107160e283a2803b00740204207830e081a0e2c0ad03890c4e138825a81a3034414941e983d20a420e2c1c5062307440ed8290861f015c08242d385a60bc2186c09906ed0c2e028816a861308541f74085801a02120f3c1e700a902b60c48308814f02b40534305873e0c141d3430982f608e2183c1db050d0c161d683a902e20e82181c2a9049d029e053823a85fb09bc15d42fb817608fa17cc0bb04750b2e16582ba857b056c15e42f5825e053a179c0dd05290a0e1508252846304bc0a8405780ae10da086c231002502a6054810c814b029401342818502014c14142dd81e203fa12cc4250846096420f42d984de0b560ad82ba84ab089411d425184aa0a6412842b382de0a9e16882f0843f0a7c15180ae802b005402b802e840f062415241fb85ba0b520fbc2a7055d06be0db82d90375063e047845a82e31164061414b844a08e2080c13300de0502061c21303f101ee0c7819b00250006000843c809b056c0b8404b80960122018c031006a030c081404b806200d409080b90201012617c804b03f60bd410482f3029601340248033040e07dc03d82b3054e06bc1108419043e03ac18e82170655087e01a8033082d081e0fe82fc835f00dc01a81ae83f7012c104814b06160c1c103803100660c5c01c81fd043e0c8a025c04b029607ec10581ff06460c2c17d820d060d0bee18b8031006600e410fc07b082907ee18d804b85f6052c0fd804b04060ba4187404b82960c14174814b009a012c024816d043e10840ae830283f70c140a5804d0096012401981fb04360c34153816d061e1064210815d08c201ec184430f861e0c7c10a8324861f084410b8328861b052c15841fb82960ac40268049006e00cc14d82a7043e07ea182c465060a0c440ff830c860b0c3c182820d06190c3e03d831303ee0134024803304360c3c108840e88cb081418642e785ce0aea231c0bf0475052e0a5830088c30c940ae8310815702ac05682a488bf0a94056815288bb01940f64091811e0152030c0610122015200cc019005d116e01a810f00a9116616a82dd04da096a22bc08b02e911560a582b688a702e409e4451821e05aa227c12f02a505f6061814080470a7c11d8239004605f40d0444d832e08e2225c22b002511260948176888f08ac114801280e701cc0a04445817e04f2113c2270475110e05380f8803f007c01e443f845a098221bc015007908d611a843e821304240964183830a060c152407980ee01e4034813c85c705e401442d983a600a2169c2d102e105fe0bf817d05490b4616982d085af0b6416b42dd85c60b72086c0350219072601a8436808300c402041c5806e0712066c0370391009e01380cc81fb00d407e40f7806a03da07cc03501f103ee01a80fa805f0094017403d806200f201fc031007d020e019808288830aa415742b583020ad2215c027085510fe1198012835f0a641334029805206ba21ec00f03490b96088828a85c3047c02a41c7806e071a0e5c037039500260e5800900a90b360c780b685970bac17282cc859305bc16482ca8077015c018801500750b6e17582cf85ca0b6a163c04502d905a616382e0810b00cc042416782d2013c0b342c985920b3a21dc06302ed10e6006800f046d10de08780f6821b043407c443582a2054c01a80a7021e03e20e1c181038510ce0a2813c808f011c028809e835b00a40d64431825e04f215ac02903ae06b2051c2a905690286051804301410ba615382b2838700dc0eb81c2843b02fc11f4219843a014410c40b7818e02dc00942e785d20b9a217c1ef03e2004a216c157029910ae054810d0199) (q (ReplayFast.packedGroup 6 0x12c13180c3033206a40da81cb031608e40ea81bf08b90576150829d04fa0b040ec826881c7076416040ad827a038c09880268157099405580ad02be0572132c12f021e0a340ae42638176081419481a5834a0d5a122c04702ed03ae0f380ea81a7034c122425383b6098a01bc26304ca00dc11a4147828e05da002c00f000a01da117c12f049a043c010809883eb0114027809e83c308bc1288307031500f601e804503c107c6072811302e502160bb808502e506961bc81f506d503ae08b813e81770ca41b2401f816e007c018c03101d602ea008c32d061a0d42005c00b0021001e00580068023000c008416183160a6c129410381260c4207ec1050206046c07e411f80420692031c27f0411017604f805d00c605840724019863604a408f801883df08141b240c3822e030c0a14187828a0a8c0f881ef030d096e06381b2812f09bc076809684730754143422d832e08fa034c2ad00d107360dc81bb0352069208ac125039a10ac05c822c80f70a84098813300f608e2052c12901ce03940528115052506660cc818d03cd01c603880bd016205b2038c13d028601c40f3416d83ee079c09f411f82520c6c0bb808f02da09ec065825b023d0a3602780f902bd0206098808082bf057c17a4091852605cc14b809102ed02de0e680b9024a10ac05b81048463030c126401982da01140658018845b0c3c070421f80d201da0f5c04500a607b20cfc45d087607b20c8c23f0322067a0f1c28901c101560f181eb00a9058611d8294822f01d40378012819300b408b409980ce01da042c08f058e027a01cc09900721032012c0850049025e064821e8103068c0a0402582c205140128097064a0204093809e83fb058409b8024810b07f4012c161046200940978145012e0c94229811d0109016602c803e841308b410440bb845a02ea048c22d012101861168060851308b41704011845a0042086c22d0219074611681d0847b08b411e417b845a05ea0f3c22d03cd029e11680a6818708b4061419f845a067a03dc22d00f501561168054802708b4009426f845a10ba11ac22d0469061e116818683ef08b403881f6804b04bc0124073817201ca135c0bf044d08b617f822d02920bda116c2b705fd04de09781368427065c10e4209847a01820c7c299089904d60d481ca811309ac044402582c2053a00bc025002e08b2062c213041102ee06280b500f5007e05d8125047e0a5c00f8104818b08e422380c5047d0246031809080b700940c7401f80b6007a003c135000d07160e280e4836306c4017409d824e02740bb426783760b8c0dc41dd83ba0a1a048c1d50121035e06b82928457044c215814e8427084c2018271080d084e136826f08010826202840b04d61022079c0f30519080603f810e8227044c013406180c20b120cac195047d01860ba817300c20b0a0d1c003001a01da008c00d002208ac0cf81a283a301c4036810c831f01740c7417d85ca08240a7415d80ce020a0a6c01b0079048e038824c822f048c07040eb826601b40be40c181d60532046c0c100ea0502042c08d010a084c03382008123045c048405f80be07440ad815d0695076e140828903b6099a126c12f02810926124824d054908ee123823a83c302ac07e41cd824a07320e8c05f03a20d520e2c0a501cd017e02f834882b307140f04081810208c2049c1530126053a02fc159068900be02f802e83f304a407341578232055a026c04d057901260198048811306f404481f8854f0494149404b8066012a145c14901450a0e0758410848b0a74141403582920ada019c0350066113a0e7c10300b200f20e6c0b901fd007e0e7801e815f02bc0e6837a8487051418d422d80d2004a04bc16102e501860ee8060812b025404b414d82ba053210bc22d042d0906139843e82af10b40ab82c8809b0a9c02641d783ae106c120841c83af091412184288303045c143402983ae0604014425b84a206c4072414b832e052a0d0c0bb04a900be00b802e821700840d040618216018211ec16502c60152112c22508c5047e08f827b052908ee12582a482b305641a14229841a0d920f0c1e107b1085e1398262810b021407b417b806e05ea04bc09702a1084e097813e82f705ec009420f863e0fc410a83f68413045c145420384060e620f0c3c702ae0f0a0e2c1c503c1080e20480eb078d07ee11d82a1027907de036801283cf04c4099801283c30f140ae83b683870b540e182ba83a3055c1a740af815e0dbc10b8368839b0dd4108836c838f0ab415241c582b6070e0ac83b480d301a403582a48137082401140878136021c18b416b808a010c0b5400983b6002200cc0e50032037a0c4c1450891061e061813c82e3056c16982d4821b08bc086413780fe0542011c20d0045030e05880bd0025008e061802307cd04ae09581eb0529030e061802306ed03ce17382de819b04641594009806e0022061c4550406008c10781f704320dc406183b306120e741d781bd02e2104c0e283b08187008c0fb8203041e08640798371025e0e04184835b06fa06f415c80c308260b5c066818703120bbc15282bd05520ef2079c3cf07a60f241e581bd0612104c15c81c7038603340ed818906060f3205bc01501c102be109821506cd02b622f810e814f07840f3408983f6096a03ec14905d1008e101807d047a) (ReplayFast.packedGroup 6 0x9cc12080d10569001e0048149070e0004043807b001205240038021005a084c012800b0045009605f819500620bec17c80b503360a7c14c80fd007a010a005c15900160e44012811905660bf2016c001010e00240a4807b017e00840038159062606840cb8023001600b41c880cd038500b613683ea80430004003816700120524043815901160a04062838306ae095c213400b87ae00b413682ca800f021c004814900f602fc0478021041a002c0ca8031000e03141f6812f07d2016c0ad83ba80b70aec17582f1059e0b440b78397071e097416d80e9037a054c03f8392800f01ec05f8031010e001a005c00902920e2400481490042022c03d80bf00660934097823f0016021403081f680170004004814900f602fc043808f0042022c11f80c505020094005815b068d002e05f812300660934036820d025e05240c8800b02160254115820102f605e412b81d707ca0f6c0de83e2804b0f04012839502b60332010c00902920e2403d80bf004208b4010805b00f602fc126812f010e00240a4809d0336024202dc07b017e09340978087000206840a5807100f90086047807b017e093409780870012052404580c50122008404e8193033a040402d80850706027c0ad83b904ae020a04fc09504ae0d5a042c0ed0109027604c815102a6055407483e905fa0bac167825d0709025617e80f305da05a4147838d03be0e3a048c21d00f5023e000800902920d4a045c22500f5021e135807a810b02e409780010206046c07f4083868e0b641768169051e0cc2031c12f000202e407882dd0236040a007c12f006601bc03a800f046a024c07a805f84de071a024c1a904a203540db402d87ae0edc1c580c1078900ae221810280470e641e3840b07b20f0c1018156802700ac0704007800204bc1268023010e01c4009802d000e0944024823903ba088a003c033049a074409781a9035606c40fb8223012a001a009c001025e093404380e100be018c00981b9044604dc0d5822080fb068c0878099005603841918063029d01ee004807982920dfa038c0cb0152040a035c00902920f9a033c18d022d019610283e680c705ac0844061855a05fa02fc0650212041c096404780a6011c127405d801205240d2405b8066045c11840558012012e0a483648093014c0c08110808f014c1854043839e03fa012c0c5080a0f5416a83c0803302fc0fd4009856e0d9400480bf056e0dfa004c2050011005e0ff800e8027013c021812c801f020c18b4009800210c40ff816700be086405784208003005c000807d03dd0006025801700fa051400480b1017a018c00b807d0452003c0a2801700020a7409f82ab001202f40258263004a01dc052818d041606ec02481b68003005c0a28009003202c405e80bf0096098c030816302ca011c00980eb02da079c012813f043e01ac21c8001014e06e40d58249047a049c0724001800207340db80550093074c0cf4047808e005c03e8228808f02ec0a28263002e012c0048019004a01840b28163030e0634023813f041607fc150805b0092091410d82c1014a0a12024c1270412069c024405b835201260da80c70315011e131818d0276060c0db402984fa07041304025805a0364122823d02e5006600480b90162012c00b814500520a7409f801900e207f404e8457057e0724024823c8033005c03e8365001202e400b8145017a00a414e813f004a02c4131804b003201bc10582ab008e0afc0e48036808f05d40b9804701b2117413340498382016a014c01700fa0d940a2804b001202c405e826301d6061c0c68233054a04ec0f940198252024200bc019002e08140a280bf056e0f9a00cc433002e05141028028802f051400b8009027e0a7415880bf06fd005e0a280170892022c0a28017063611240478129001202e4024813b017a02c4131801905360a7c137821e8033027c0fa805d005a071200bc145002e0064045817680b708cc1344017802e01e4004813b003202f403b806706ca00240588145028e05cc04281f1008e016c0a94079802e05140518364802f00640258009027602c405c8145030e01bc061801708aa07fc1568085054a08cc055401780de012c00480b1028a030c13181a9031a061c05e820b036e06cc01680cf03d6005a00cc019041a11541b240198012012c05880bd028a006407580ba80c703ac1b2401980120364025813b017a098c0078077030e063422a81b7035206140e34017801e043412881e102c207540df81ec801305141318431028604f4025829d054204c40318017001206240948243011e037c089801904ee04d2004c145028604f414e804b00c6098c016800900f208240bb808b048901e60a2807b041a01e203dc145001210c40424009801208340a28079827a00a614e82b106c900260a28431027a04c408e812101ee050c14e82a10096018c00b8263005600b41518079033200a403081650412069c0ae81ff031600240714029828a012c1318063005604f40a180790332048414e82a10262005c0568431023a03dc158807b041607fc10c825303b600a41ff83fd041e0962014c02904b502b60d480d280c705140fc814501ce051409e829d0562049c08e8145027a0a740258263015a04cc10480630356072a099c145027a098c025807b07ce051408e80ad027a04c409982a10546))) (q (q (ReplayFast.packedGroup 4 0x4405f823f044e08b4040822e8023002c004814900020054035820507fa00441fd83bf07fe0f441388170802b002400380d70012001c126800f002a0374149400f80160004004814903fe003a00ac24d000a004c0038291023e004c005824d000a06ba009c009000e0054009805d01ae001c005812f0066000401082050101008611580470046078a00ac0db05e600bc1264013800e002406b80090292002c0978033049a01540808075006e08d407a8261022e0ab4103400b801204bc0a482250026002c03983e68017004c005809a8027001c0048149025e00cc00a8013017204941268105003600841b28097047603841058056804304ac14a81e50299004e00a8007044a002c097800902920004038802d04f609e4081844300260814010402d802a001c11281e9000200240a4802180220fe41df83ff07a20fd410a804c8027093409780330102043c01180990512004a00ac007025e00cc010802d01720494082824d002a006c070824b0476091c04b821e805b0004097800b000e008413d81030012110c12a80788043001c153805d040a001c000812f001601c4128800901ae0082011c04f01f2024a010c12f049a020400280470359002e004800704e6035c00382730016002410b80f50066093402a80670092045a005c009000e) (ReplayFast.packedGroup 3 0xdfa000c04b000600040a4820501420d4c198835d065e00e41bc4003803a016401d803f008203840228003004d0016005807b017e001c1138225000a009405b400b800200240a4800500f602fc11381590166059c07d834d06620a0c1c24005800e002c006801f001a00240978149000a01cc1b24005801a001c00581150416003405c824d000e0494082801b010a018c00580090292001403b823700d10036006820d00a90036005800100220034135800e801b04bc0be805300a2011c015800d002e0202007c011025e001c00082750206097c0358001025e040c07a800b006600240a4800f049a02f402f40118026)) (q (ReplayFast.packedGroup 2 0xba41bf801900030524114814906ca07fc00081150292000c002838706ba0e0c1b5837306f20e141088088800b05240f740038006000405c81490602001c0d283650272045405c8005011a01bc021823501de10ac08b802900ce03240a681ed020a03740dd4007844e0192001c149000202e40a082a105f2) (ReplayFast.packedGroup 1 0x20cd4002800306810016195833b040a000419a4003867a063c157400180020a2c1bf8225000300d4000820b06c9000600080090002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10070 : (runProg 5 (evenMask 217) (s10070,get4 s10070 0) p10070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s10070 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u110 Z2382 110) 126),(R Z5864 u60 60),(R u65 Z21 65)⟩,⟨Z641,Z2872,Z641,Z641⟩,⟨(R Z1125 u118 118),(R (R (R Z4044 u12 12) u60 60) u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u65 Z1698 65),(R (R (R Z4893 u12 12) u50 50) u76 76),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z70 65),(R Z2453 u107 107),(R Z7738 u28 28),(R u65 Z70 65)⟩,⟨(R Z807 u76 76),(R u121 Z2962 121),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u84 Z1219 84),(R Z4642 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1760,(R (R Z5375 u26 26) u42 42),Z1760,Z1760⟩⟩,⟨⟨Z298,Z2619,Z298,Z298⟩,⟨Z907,(R (R Z3258 u125 125) u128 128),Z907,Z907⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R (R Z4797 u12 12) u26 26) u60 60) u76 76),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z1909,(R (R Z5501 u60 60) u91 91),Z1909,Z1909⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2766 u118 118) u125 125),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z3829,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1583,(R (R (R Z4860 u12 12) u42 42) u76 76),Z1583,Z1583⟩,⟨Z2057,(R Z5671 u42 42),Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 (R u110 Z2390 110) 126),(R Z5871 u60 60),(R u65 Z27 65)⟩,⟨(R u110 Z685 110),Z2876,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u71 Z1163 71),Z4120,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z4903 u12 12) u60 60) u76 76),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2541 121),Z7822,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R u121 Z3046 121),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u84 Z1226 84),Z4672,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1794,(R (R Z5379 u26 26) u42 42),Z1794,Z1794⟩⟩,⟨⟨(R u71 Z324 71),Z2655,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z947 84),Z3341,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u84 Z1435 84),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z1922,(R Z5602 u50 50),Z1922,Z1922⟩⟩,⟨⟨(R u65 Z421 65),(R Z2771 u125 125),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1023,Z3881,Z1023,Z1023⟩,⟨(R Z1602 u91 91),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2073,(R (R Z5781 u42 42) u60 60),Z2073,Z2073⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2402,(R u58 Z6457 58),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),(R (R (R Z2925 u116 116) u118 118) u128 128),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z1171 71),(R Z4340 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1744,(R (R Z5275 u42 42) u60 60),Z1744,Z1744⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z2548 121),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),(R (R (R Z3119 u116 116) u122 122) u128 128),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z1270 121),(R (R (R Z4782 u12 12) u60 60) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1851,(R (R Z5405 u26 26) u50 50),Z1851,Z1851⟩⟩,⟨⟨(R u71 Z331 71),(R Z2662 u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1001 84),Z3619,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z4832 u12 12) u50 50) u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u71 Z2007 71),(R (R Z5641 u50 50) u60 60),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨Z483,Z2836,Z483,Z483⟩,⟨Z1058,Z3886,Z1058,Z1058⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z4877 u12 12) u50 50) u76 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2119 121),(R (R Z5794 u60 60) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2448 u107 107),(R Z7359 u28 28),(R u65 Z64 65)⟩,⟨Z774,(R u121 Z2955 121),Z774,Z774⟩,⟨Z1197,(R (R Z4582 u42 42) u60 60),Z1197,Z1197⟩,⟨Z1753,(R Z5312 u60 60),Z1753,Z1753⟩⟩,⟨⟨Z267,(R (R (R Z2607 u116 116) u118 118) u122 122),Z267,Z267⟩,⟨(R u84 Z901 84),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1317,(R (R (R Z4791 u12 12) u26 26) u76 76),Z1317,Z1317⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5452 u60 60) u91 91),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z2735,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1008 84),Z3763,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1557,(R (R (R Z4849 u12 12) u42 42) u76 76),Z1557,Z1557⟩,⟨(R u71 Z2018 71),(R Z5652 u60 60),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R Z492 u76 76),Z2857,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1072,(R (R Z3996 u12 12) u76 76),Z1072,Z1072⟩,⟨(R u65 Z1689 65),(R (R (R Z4887 u12 12) u60 60) u76 76),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R Z5841 u50 50) u60 60),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R u110 Z2384 110) 126),(R Z5866 u60 60),(R u65 Z22 65)⟩,⟨Z647,Z2873,Z647,Z647⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4048 u12 12) u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u65 Z1700 65),(R (R (R Z4896 u12 12) u60 60) u76 76),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z2505 u108 108) u128 128),(R Z7756 u28 28),(R u65 Z71 65)⟩,⟨(R Z810 u76 76),(R u121 Z2963 121),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u84 Z1220 84),(R Z4644 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1762,(R (R (R Z5376 u26 26) u42 42) u50 50),Z1762,Z1762⟩⟩,⟨⟨(R u71 Z320 71),Z2620,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z908,(R (R Z3259 u125 125) u128 128),Z908,Z908⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z4799 u12 12) u76 76) u91 91),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z1919,(R (R Z5508 u60 60) u91 91),Z1919,Z1919⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z2767 u118 118) u125 125),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z3830,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1588,(R (R (R Z4861 u12 12) u42 42) u76 76),Z1588,Z1588⟩,⟨Z2062,(R Z5685 u60 60),Z2062,Z2062⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R u110 Z2391 110) 126),(R Z5872 u60 60),(R u65 Z29 65)⟩,⟨(R u110 Z691 110),Z2877,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u71 Z1165 71),(R Z4248 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1706,(R Z5245 u60 60),Z1706,Z1706⟩⟩,⟨⟨(R u84 Z183 84),(R u121 Z2542 121),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z854 65),(R u121 Z3055 121),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u84 Z1227 84),Z4720,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1797,(R (R (R Z5380 u26 26) u42 42) u60 60),Z1797,Z1797⟩⟩,⟨⟨(R u71 Z325 71),Z2657,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z950 84),Z3589,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u84 Z1438 84),(R (R Z4813 u12 12) u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z1923,(R Z5626 u50 50),Z1923,Z1923⟩⟩,⟨⟨(R u65 Z422 65),Z2826,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1032,Z3882,Z1032,Z1032⟩,⟨(R Z1604 u91 91),(R (R (R (R Z4874 u12 12) u60 60) u76 76) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2075,(R (R Z5784 u42 42) u60 60),Z2075,Z2075⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2404,(R u58 Z6661 58),(R u65 Z34 65)⟩,⟨(R u71 Z745 71),(R (R (R Z2926 u116 116) u118 118) u128 128),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z1172 71),(R Z4344 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1746,(R Z5290 u60 60),Z1746,Z1746⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 Z2550 121),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z894 84),(R (R (R Z3120 u108 108) u122 122) u128 128),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z1271 121),(R (R (R Z4787 u12 12) u26 26) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5407 u26 26) u50 50),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z2663 u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1002 84),Z3620,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z4836 u12 12) u60 60) u76 76),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u71 Z2010 71),(R Z5642 u50 50),(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩,⟨⟨Z485,Z2852,Z485,Z485⟩,⟨Z1060,(R (R Z3976 u12 12) u76 76),Z1060,Z1060⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z4881 u12 12) u60 60) u76 76),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5800 u60 60) u107 107),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2449 u107 107),Z7612,(R u65 Z66 65)⟩,⟨Z788,(R u121 Z2956 121),Z788,Z788⟩,⟨(R u84 Z1209 84),(R (R Z4584 u42 42) u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1754,(R (R Z5363 u26 26) u42 42),Z1754,Z1754⟩⟩,⟨⟨Z294,(R (R (R Z2608 u116 116) u118 118) u122 122),Z294,Z294⟩,⟨(R u84 Z903 84),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1322,(R (R (R Z4792 u12 12) u26 26) u76 76),Z1322,Z1322⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R (R Z5471 u42 42) u60 60) u91 91),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z2740 u49 49) u54 54) u61 61),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1010 84),Z3803,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1560,(R (R (R Z4853 u12 12) u50 50) u76 76),Z1560,Z1560⟩,⟨(R u71 Z2019 71),(R Z5661 u60 60),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨Z609,Z2858,Z609,Z609⟩,⟨Z1074,(R (R (R Z4016 u12 12) u76 76) u107 107),Z1074,Z1074⟩,⟨(R u65 Z1692 65),(R (R Z4888 u12 12) u76 76),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),(R (R Z5855 u50 50) u60 60),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 (R u110 Z2386 110) 126),(R Z5868 u60 60),(R u65 Z23 65)⟩,⟨Z651,Z2874,Z651,Z651⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4064 u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u65 Z1701 65),(R (R (R Z4899 u12 12) u60 60) u76 76),(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2535 121),(R Z7767 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u84 Z1221 84),Z4648,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1763,(R (R Z5377 u26 26) u42 42),Z1763,Z1763⟩⟩,⟨⟨(R u71 Z321 71),Z2623,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z909,(R (R Z3260 u125 125) u128 128),Z909,Z909⟩,⟨(R u84 Z1431 84),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z1920,(R Z5519 u60 60),Z1920,Z1920⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2769 u118 118) u125 125),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z3875,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1589,(R (R (R (R Z4866 u12 12) u42 42) u60 60) u76 76),Z1589,Z1589⟩,⟨Z2068,(R Z5703 u60 60),Z2068,Z2068⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R u110 Z2393 110) 126),(R u58 Z6041 58),(R u65 Z31 65)⟩,⟨(R u71 Z733 71),(R (R Z2899 u54 54) u64 64),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z1167 71),(R (R Z4332 u42 42) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1740,(R Z5256 u60 60),Z1740,Z1740⟩⟩,⟨⟨(R u84 Z186 84),(R u121 Z2544 121),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z856 65),(R (R Z3069 u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1232,(R (R (R Z4745 u12 12) u50 50) u76 76),Z1232,Z1232⟩,⟨(R Z1813 u107 107),(R (R Z5381 u26 26) u42 42),(R Z1813 u107 107),(R Z1813 u107 107)⟩⟩,⟨⟨(R u71 Z326 71),Z2659,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z969 u91 91),Z3591,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z4824 u12 12) u60 60) u76 76),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z1924,(R Z5638 u50 50),Z1924,Z1924⟩⟩,⟨⟨Z472,Z2827,Z472,Z472⟩,⟨Z1054,Z3884,Z1054,Z1054⟩,⟨(R Z1605 u91 91),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2080,(R (R Z5788 u42 42) u60 60),Z2080,Z2080⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2407,(R Z6922 u28 28),(R u65 Z62 65)⟩,⟨(R u71 Z746 71),(R (R Z2929 u116 116) u128 128),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z1174 71),(R Z4474 u42 42),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1750,(R Z5305 u60 60),Z1750,Z1750⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z2551 121),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z897,(R (R (R Z3121 u108 108) u116 116) u122 122),Z897,Z897⟩,⟨(R u121 Z1279 121),(R (R (R (R Z4789 u12 12) u26 26) u42 42) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1867 u116 116),(R (R Z5429 u60 60) u91 91),(R Z1867 u116 116),(R Z1867 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z2664 u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1004 84),Z3738,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1553,(R (R Z4837 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u71 Z2013 71),(R Z5645 u60 60),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩,⟨⟨Z486,Z2855,Z486,Z486⟩,⟨Z1067,(R (R Z3984 u12 12) u76 76),Z1067,Z1067⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z4882 u12 12) u76 76),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u44 Z2247 44),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2450 u107 107),Z7622,(R u65 Z67 65)⟩,⟨Z798,(R u121 Z2957 121),Z798,Z798⟩,⟨(R u84 Z1213 84),(R Z4608 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1755,(R (R Z5367 u26 26) u50 50),Z1755,Z1755⟩⟩,⟨⟨Z295,(R (R Z2610 u116 116) u122 122),Z295,Z295⟩,⟨(R u84 Z904 84),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R (R Z4793 u12 12) u26 26) u50 50) u76 76),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z1879,(R (R Z5494 u50 50) u91 91),Z1879,Z1879⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z2741 u49 49) u54 54) u61 61),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1013 84),Z3806,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1566,(R (R (R Z4857 u12 12) u60 60) u76 76),Z1566,Z1566⟩,⟨(R u71 Z2023 71),(R Z5667 u42 42),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨Z631,Z2865,Z631,Z631⟩,⟨Z1075,(R (R Z4020 u12 12) u76 76),Z1075,Z1075⟩,⟨(R u65 Z1694 65),(R (R (R Z4890 u12 12) u50 50) u76 76),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z5858 u50 50) u60 60),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R u110 Z2388 110) 126),(R Z5869 u60 60),(R u65 Z26 65)⟩,⟨Z679,Z2875,Z679,Z679⟩,⟨(R u71 Z1158 71),(R Z4116 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z4901 u12 12) u60 60) u76 76),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2538 121),(R Z7796 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),(R u121 Z3045 121),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u84 Z1225 84),(R Z4666 u60 60),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1792,(R (R Z5378 u26 26) u42 42),Z1792,Z1792⟩⟩,⟨⟨(R u71 Z322 71),Z2652,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z910,Z3335,Z910,Z910⟩,⟨Z1433,(R (R (R (R Z4811 u12 12) u60 60) u76 76) u91 91),Z1433,Z1433⟩,⟨Z1921,(R Z5586 u60 60),Z1921,Z1921⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2770 u118 118) u125 125),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z3880,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1601 u91 91),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2069,(R (R (R Z5777 u42 42) u50 50) u60 60),Z2069,Z2069⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R u110 Z2394 110) 126),(R u58 Z6281 58),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),(R (R Z2900 u54 54) u64 64),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z1169 71),(R (R Z4336 u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1741,(R Z5266 u60 60),Z1741,Z1741⟩⟩,⟨⟨(R Z189 u76 76),(R u121 Z2547 121),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z859,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z859,Z859⟩,⟨(R u121 Z1268 121),(R (R (R Z4749 u12 12) u60 60) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1817 u107 107),(R (R Z5404 u26 26) u50 50),(R Z1817 u107 107),(R Z1817 u107 107)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2660 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z999 84),Z3614,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4825 u12 12) u76 76),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z1963,(R Z5639 u50 50),Z1963,Z1963⟩⟩,⟨⟨Z476,Z2830,Z476,Z476⟩,⟨Z1056,Z3885,Z1056,Z1056⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z4876 u12 12) u76 76),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2117 121),(R (R Z5790 u50 50) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2413,(R Z7333 u28 28),(R u65 Z63 65)⟩,⟨(R u71 Z751 71),(R (R (R Z2930 u116 116) u118 118) u128 128),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z1175 71),(R Z4548 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1752,(R Z5308 u60 60),Z1752,Z1752⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2556,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z899,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z899,Z899⟩,⟨(R u121 Z1280 121),(R (R (R (R Z4790 u12 12) u26 26) u76 76) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5441 u60 60) u91 91),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z2672,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1007 84),Z3739,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1554,(R (R (R Z4847 u12 12) u60 60) u76 76),Z1554,Z1554⟩,⟨(R u71 Z2016 71),(R Z5648 u60 60),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R Z488 u76 76),Z2856,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1070,(R (R (R Z3986 u12 12) u26 26) u76 76),Z1070,Z1070⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z4883 u12 12) u50 50) u76 76),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2295,(R Z5821 u60 60),Z2295,Z2295⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2452 u107 107),(R Z7649 u28 28),(R u65 Z68 65)⟩,⟨(R Z806 u76 76),(R u121 Z2961 121),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u84 Z1215 84),Z4624,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1757,(R (R Z5374 u26 26) u42 42),Z1757,Z1757⟩⟩,⟨⟨Z297,(R (R (R Z2612 u116 116) u118 118) u122 122),Z297,Z297⟩,⟨(R u84 Z905 84),Z3255,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z4795 u12 12) u26 26) u76 76),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z1903,(R (R (R Z5497 u50 50) u60 60) u91 91),Z1903,Z1903⟩⟩,⟨⟨(R u71 Z367 71),Z2758,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z3826,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1582,(R (R (R (R Z4859 u12 12) u42 42) u76 76) u107 107),Z1582,Z1582⟩,⟨Z2042,(R Z5668 u42 42),Z2042,Z2042⟩⟩,⟨⟨Z635,Z2868,Z635,Z635⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z4042 u12 12) u60 60) u76 76),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z4892 u12 12) u50 50) u60 60) u76 76),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z5862 u50 50) u60 60),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10070 ok10070)
