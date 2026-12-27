import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s17870 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139653009899548) (lf 90117) (lf 90117)) (node (lf 11879637129) (lf 8634085152666482901082) (lf 11879637129) (lf 11879637129)) (lf 112713499443340) (lf 94568201674796)) (node (node (lf 1155211) (lf 8043645206227906461748) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 5682272796012252938260) (lf 12953460911) (lf 12953460911)) (lf 14966907031) (lf 112162400985164)) (node (node (lf 29139004465171) (lf 1008918478931624012) (lf 29139004465171) (lf 29139004465171)) (lf 1564735) (lf 15369789605) (lf 126458870366219)) (node (node (lf 10805829783) (lf 8412697187890150195264) (lf 10805829783) (lf 10805829783)) (lf 125908377182341) (lf 132507124760752) (lf 139651399745608))) (node (node (node (lf 1335431) (lf 1026920782142144556) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 139654084739184) (lf 58827831894059) (lf 58827831894059)) (lf 16040714439) (lf 131951596986480)) (node (node (lf 647179) (lf 8412634130898297126964) (lf 647179) (lf 647179)) (node (lf 12282388627) (lf 6125057704176870785044) (lf 12282388627) (lf 12282388627)) (lf 122060489244874) (lf 17047142539)) (node (node (lf 954862087250813060) (lf 1080983769551077466) (lf 954862087250813060) (lf 954862087250813060)) (lf 7084410014100092207262) (lf 1974501) (lf 125354526933020)) (node (node (lf 123708011454623) (lf 8043735289215570313288) (lf 123708011454623) (lf 123708011454623)) (lf 1646665) (lf 3211529) (lf 139653278793828))) (node (node (node (lf 11074084997) (lf 1035944474071171116) (lf 11074084997) (lf 11074084997)) (node (lf 26391299309604) (lf 7010456377123196321800) (lf 26391299309604) (lf 26391299309604)) (lf 114912724066449) (lf 864785690750451723)) (node (node (lf 1695919) (lf 8412724202890844700724) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 6272631657866327261206) (lf 105015777091735) (lf 105015777091735)) (lf 140202699612367) (lf 139650862735424)) (node (node (lf 101715631349897) (lf 7822284280641524072506) (lf 101715631349897) (lf 101715631349897)) (lf 869299194036617376) (lf 1957999) (lf 981883685014552628)) (node (node (lf 15235080355) (lf 1144037464076976200) (lf 15235080355) (lf 15235080355)) (lf 14027399305) (lf 3227941) (lf 109963377180700))) (node (node (node (lf 1368199) (lf 1026920782679015476) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 7305577262904345001996) (lf 11879702695) (lf 11879702695)) (lf 1794259) (lf 918833289358835764)) (node (node (lf 11879587985) (lf 1080966177365033018) (lf 11879587985) (lf 11879587985)) (node (lf 12953526453) (lf 7231889373497756303386) (lf 12953526453) (lf 12953526453)) (lf 15504023779) (lf 1008922873824018516)) (node (node (lf 18143888236565) (lf 8265123232001670463546) (lf 18143888236565) (lf 18143888236565)) (lf 55531042054213) (lf 140203773452495) (lf 900822190256619578)) (node (node (lf 15369347237) (lf 139653413437516) (lf 15369347237) (lf 15369347237)) (lf 8634058123378647646346) (lf 3342663) (lf 981894675969933340)))) (node (node (node (node (lf 155659) (lf 17047535644) (lf 155659) (lf 155659)) (node (lf 1368201) (lf 1144039664308224090) (lf 1368201) (lf 1368201)) (lf 7449747535) (lf 102264783069242)) (node (node (lf 1155085) (lf 1144019870548492340) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 6272586620770541846548) (lf 16174686381) (lf 16174686381)) (lf 14899789974) (lf 119858982379610)) (node (node (lf 99516071190675) (lf 1080976072969683020) (lf 99516071190675) (lf 99516071190675)) (lf 140200686117051) (lf 16040911047) (lf 139653278367755)) (node (node (lf 12819095707) (lf 1035951072483213376) (lf 12819095707) (lf 12819095707)) (lf 8412670170696942895236) (lf 15168323762) (lf 1008922874964869204))) (node (node (node (lf 1597579) (lf 7379535393577343860780) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 6493884492663606050824) (lf 129204361732267) (lf 129204361732267)) (lf 62127843418185) (lf 98965106622492)) (node (node (lf 1187975) (lf 1144026467618357300) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 828755799856988180) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 981886979388424203)) (node (node (lf 100615985504407) (lf 1053965470321688672) (lf 100615985504407) (lf 100615985504407)) (lf 1581121) (lf 1925227) (lf 837764098891923500)) (node (node (lf 123708011454609) (lf 8634031099575349706824) (lf 123708011454609) (lf 123708011454609)) (lf 5436416071) (lf 3195149) (lf 900814488306286620))) (node (node (node (lf 13221601413) (lf 1035951071141036076) (lf 13221601413) (lf 13221601413)) (node (lf 11611234469) (lf 882806691161735176) (lf 11611234469) (lf 11611234469)) (lf 132506252353737) (lf 954857684640038923)) (node (node (lf 2214731789) (lf 1144037462734798900) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 6272613645666841002010) (lf 100617327796375) (lf 100617327796375)) (lf 9371954918371161129118) (lf 918844284475113544)) (node (node (lf 828746454143238280) (lf 7527172404258653405242) (lf 828746454143238280) (lf 828746454143238280)) (lf 13624713411) (lf 132507192090855) (lf 1053941279052611636)) (node (node (lf 1351717) (lf 1144039663100264520) (lf 1351717) (lf 1351717)) (lf 58829979623499) (lf 3309863) (lf 15436529692))) (node (node (node (lf 9740205138888510980100) (lf 139650192015412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 6493929530858903093260) (lf 12819226795) (lf 12819226795)) (lf 14698569875) (lf 1026919680415924276)) (node (node (lf 1543675923) (lf 126456723587136) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 7010555466210603302938) (lf 1531963) (lf 1531963)) (lf 15772475619) (lf 139652204912724)) (node (node (lf 17594132414484) (lf 7822320312737077985344) (lf 17594132414484) (lf 17594132414484)) (lf 117111478853827) (lf 8855513644349823500462) (lf 1026922979823222842)) (node (node (lf 8412526040113556504708) (lf 1144034166347350100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 42336231399437) (lf 3318163) (lf 1053952271081603100)))) (node (node (node (node (lf 548899) (lf 8264952087519248678956) (lf 548899) (lf 548899)) (node (lf 1351817) (lf 1035953273653985376) (lf 1351817) (lf 1351817)) (lf 14027448523) (lf 116558434197588)) (node (node (lf 112709673787525) (lf 8265042163909842763828) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686353) (lf 7231817312605183361044) (lf 16174686353) (lf 16174686353)) (lf 794697) (lf 15436529803)) (node (node (lf 117108257235077) (lf 1026937275487649876) (lf 117108257235077) (lf 117108257235077)) (lf 140200686117039) (lf 131407143297191) (lf 17047535755)) (node (node (lf 14966841503) (lf 7822338331533634011208) (lf 14966841503) (lf 14966841503)) (lf 12027628456416746422278) (lf 17114579134) (lf 1080980469002928212))) (node (node (node (lf 7158066364012550996100) (lf 7822320301741961707564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 6124985639985762959368) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 101553310987325458780586000) (lf 109960491499548)) (node (node (lf 1302667) (lf 1035944474608042036) (lf 1302667) (lf 1302667)) (node (lf 3557064724) (lf 909828289731313684) (lf 3557064724) (lf 3557064724)) (lf 140202833862875) (lf 1080966174479351866)) (node (node (lf 12282224791) (lf 1080989267109216356) (lf 12282224791) (lf 12282224791)) (lf 4362469408) (lf 7181254698) (lf 126455381164076)) (node (node (lf 2617548835) (lf 8412697192288196706376) (lf 2617548835) (lf 2617548835)) (lf 44535120437257) (lf 3244303) (lf 918833285130780700))) (node (node (node (lf 7231862348606289805445) (lf 139653413175340) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 7674728314962298044424) (lf 792728653582860428) (lf 792728653582860428)) (lf 8855446076609906966728) (lf 1053936877918584843)) (node (node (lf 5436088337) (lf 1053968768722354228) (lf 5436088337) (lf 5436088337)) (node (lf 828762948696850582) (lf 6493992588950267789338) (lf 828762948696850582) (lf 828762948696850582)) (lf 6510223393) (lf 1008916276754251848)) (node (node (lf 50031738724379) (lf 8412616119798322495546) (lf 50031738724379) (lf 50031738724379)) (lf 14161600707) (lf 140203907735783) (lf 116560447602772)) (node (node (lf 10773348927599370608674) (lf 8265096220299510841420) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 120410282221763) (lf 3244331) (lf 900825483422728220))) (node (node (node (lf 10268844169) (lf 7822257255745224917044) (lf 10268844169) (lf 10268844169)) (node (lf 16040583343) (lf 828747003226963980) (lf 16040583343) (lf 16040583343)) (lf 14295908548) (lf 139650056749063)) (node (node (lf 12013707411) (lf 981894682144096328) (lf 12013707411) (lf 12013707411)) (node (lf 3959767066) (lf 828755800930730020) (lf 3959767066) (lf 3959767066)) (lf 15772442787) (lf 126458468065370)) (node (node (lf 2214846491) (lf 1035937878343483456) (lf 2214846491) (lf 2214846491)) (lf 117111747322053) (lf 1974385) (lf 954868684320047168)) (node (node (lf 12282290339) (lf 1144037464882282580) (lf 12282290339) (lf 12282290339)) (lf 43985633050636) (lf 3187075) (lf 1026932871938015260)))) (node (node (node (node (lf 1204357) (lf 900819992575541292) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 1080990369707851876) (lf 828759099600830600) (lf 828759099600830600)) (lf 13893198023) (lf 125354526933003)) (node (node (lf 918828891447050372) (lf 8855337974269622157364) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170915) (lf 8781343814799604269076) (lf 12148170915) (lf 12148170915)) (lf 6107512858) (lf 131953610063883)) (node (node (lf 954846693886673028) (lf 139652205297748) (lf 954846693886673028) (lf 954846693886673028)) (lf 140200551866543) (lf 16175128777) (lf 105563317338140)) (node (node (lf 53330676293661) (lf 1035940077903642696) (lf 53330676293661) (lf 53330676293661)) (lf 15503794375) (lf 3195139) (lf 1026943870544150624))) (node (node (node (lf 2483134469) (lf 1035937877001306156) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 7305577260705321746440) (lf 26941055131685) (lf 26941055131685)) (lf 132505178595529) (lf 17046790172)) (node (node (lf 1433735) (lf 8265123228703135580212) (lf 1433735) (lf 1433735)) (node (lf 12416622741) (lf 7674737328758622568468) (lf 12416622741) (lf 12416622741)) (lf 140202833862863) (lf 954868683179196480)) (node (node (lf 88520954929289) (lf 1080992565644099690) (lf 88520954929289) (lf 88520954929289)) (lf 106115691323553) (lf 130857656139978) (lf 864790094702706740)) (node (node (lf 12013838499) (lf 1144034165542043720) (lf 12013838499) (lf 12013838499)) (lf 13490512069) (lf 3293463) (lf 126455917215772))) (node (node (node (lf 319495) (lf 918834391621926964) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 6124985642184786214924) (lf 7449485359) (lf 7449485359)) (lf 1745107) (lf 837768496066019380)) (node (node (lf 11879456909) (lf 1144042960293019700) (lf 11879456909) (lf 11879456909)) (node (lf 101717107974297) (lf 7010510430214329516058) (lf 101717107974297) (lf 101717107974297)) (lf 15101313184) (lf 954875280517398604)) (node (node (lf 981871590588432522) (lf 1144024268997722170) (lf 981871590588432522) (lf 981871590588432522)) (lf 1613893) (lf 131407411994831) (lf 128655075508330)) (node (node (lf 11611185315) (lf 8265123241897275113548) (lf 11611185315) (lf 11611185315)) (lf 129207314768067) (lf 3350935) (lf 1026926274868150300))) (node (node (node (lf 106507) (lf 8633913994989921583156) (lf 106507) (lf 106507)) (node (lf 62126769446929) (lf 828752500785184780) (lf 62126769446929) (lf 62126769446929)) (lf 14295793812) (lf 102266796335162)) (node (node (lf 12013756563) (lf 1053952276182155336) (lf 12013756563) (lf 12013756563)) (node (lf 1581237) (lf 999907981276201030) (lf 1581237) (lf 1581237)) (lf 827428) (lf 139652607598682)) (node (node (lf 2080595991) (lf 8412670166292385923136) (lf 2080595991) (lf 2080595991)) (lf 117111478853765) (lf 7583957040) (lf 981894680130830408)) (node (node (lf 8486322024707295297670) (lf 1080990368634110036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912724033677) (lf 10201653276) (lf 139652204494876))))) (node (node (node (node (node (lf 155653) (lf 1053967664244621340) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 8855446081551400173658) (lf 1450151) (lf 1450151)) (lf 114362968211596) (lf 98966248153140)) (node (node (lf 1269899) (lf 8265006135112823734324) (lf 1269899) (lf 1269899)) (node (lf 16174686383) (lf 5903651739295679725588) (lf 16174686383) (lf 16174686383)) (lf 14899888326) (lf 116560447463508)) (node (node (lf 46731190509587) (lf 1026932877441138764) (lf 46731190509587) (lf 46731190509587)) (lf 35738356244511) (lf 15369543845) (lf 126458870718560)) (node (node (lf 12819112095) (lf 1035947773948280896) (lf 12819112095) (lf 12819112095)) (lf 8412670172896167502018) (lf 1859795) (lf 954875281389813836))) (node (node (node (lf 1597575) (lf 126456052416556) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 5460866824533992112136) (lf 58827831861283) (lf 58827831861283)) (lf 16040845519) (lf 131951597019248)) (node (node (lf 385031) (lf 1035940076561465396) (lf 385031) (lf 385031)) (node (lf 12550824099) (lf 6493992585651732906004) (lf 12550824099) (lf 12550824099)) (lf 122060489244826) (lf 864793387331960843)) (node (node (lf 1252017190627065862) (lf 139652607950938) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 9371810785588751548590) (lf 1876169) (lf 128653061865500)) (node (node (lf 106113677861009) (lf 8265096218100487585864) (lf 106113677861009) (lf 106113677861009)) (lf 44535120453701) (lf 3227913) (lf 131956831617136))) (node (node (node (lf 13221568645) (lf 1144030865128063020) (lf 13221568645) (lf 13221568645)) (node (lf 26391299309580) (lf 6272631650169745866760) (lf 26391299309580) (lf 26391299309580)) (lf 132506252353741) (lf 900814488306286603)) (node (node (lf 7600842271574581133446) (lf 1035951071677906996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 6493992586751244533782) (lf 101717107859607) (lf 101717107859607)) (lf 140202699612319) (lf 139650862153739)) (node (node (lf 6789122479188201341064) (lf 8412580091001303466042) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4765294659) (lf 62129856929871) (lf 1008905282778824756)) (node (node (lf 12013887651) (lf 1035953272043372616) (lf 12013887651) (lf 12013887651)) (lf 936859236700815496) (lf 3162407) (lf 116560447045660))) (node (node (node (lf 1630343) (lf 126456052482100) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 5682272791614206427148) (lf 12819243183) (lf 12819243183)) (lf 1728707) (lf 981883683873701940)) (node (node (lf 14027071633) (lf 900825490804768832) (lf 14027071633) (lf 14027071633)) (node (lf 12416622745) (lf 7305676349792728727578) (lf 12416622745) (lf 12416622745)) (lf 15772459235) (lf 1008922874092453972)) (node (node (lf 18143888236557) (lf 8412724206189379584058) (lf 18143888236557) (lf 18143888236557)) (lf 55531042086981) (lf 140203773452463) (lf 954865385785163834)) (node (node (lf 12148056197) (lf 8265123246295321624660) (lf 12148056197) (lf 12148056197)) (lf 8634058124478159274122) (lf 3178833) (lf 1008916274136809500)))) (node (node (node (node (lf 286731) (lf 1080992560946429980) (lf 286731) (lf 286731)) (node (lf 12416589989) (lf 1080990369036763226) (lf 12416589989) (lf 12416589989)) (lf 5302214727) (lf 109961364430920)) (node (node (lf 42334217805837) (lf 7527172400960118521908) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 6493947549655459119124) (lf 132503030833297) (lf 132503030833297)) (lf 122059885166742) (lf 123157517262944)) (node (node (lf 117108257235091) (lf 139651668426828) (lf 117108257235091) (lf 117108257235091)) (lf 106115691372719) (lf 16040911015) (lf 131956831289355)) (node (node (lf 14966579355) (lf 1144037463540105280) (lf 14966579355) (lf 14966579355)) (lf 8412670172895966150788) (lf 140203773386943) (lf 1026937273474383956))) (node (node (node (lf 1335443) (lf 8264979109117012951084) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 5682263782215928414216) (lf 129205167038635) (lf 129205167038635)) (lf 62128917192781) (lf 98965375057948)) (node (node (lf 1302673) (lf 8043735278220454035508) (lf 1302673) (lf 1302673)) (node (lf 434212) (lf 828759098391920660) (lf 434212) (lf 434212)) (lf 1576312652513787934) (lf 1008908580441292858)) (node (node (lf 10671562903) (lf 1080987068085960800) (lf 10671562903) (lf 10671562903)) (lf 4362584112) (lf 61030076604459) (lf 900814493675225132)) (node (node (lf 864779649745617040) (lf 8855392028460266979400) (lf 864779649745617040) (lf 864779649745617040)) (lf 44535120453641) (lf 3244301) (lf 139649519812636))) (node (node (node (lf 11074183301) (lf 1144037462197927980) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 891813890416492552) (lf 95119232770189) (lf 95119232770189)) (lf 123709085524113) (lf 1008900880973791243)) (node (node (lf 3288473613) (lf 1035953270701195316) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 6493974574551758274586) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 954873077803057159)) (node (node (lf 828750302635278472) (lf 7822320309438543102010) (lf 828750302635278472) (lf 828750302635278472)) (lf 14161584323) (lf 140203907735787) (lf 1080962876816883764)) (node (node (lf 55528894275619) (lf 1080990367828803656) (lf 55528894275619) (lf 55528894275619)) (lf 58829979639883) (lf 3326247) (lf 131953610063900))) (node (node (node (lf 10268778629) (lf 7084387492795500675124) (lf 10268778629) (lf 10268778629)) (node (lf 16040452267) (lf 6051225687487578062860) (lf 16040452267) (lf 16040452267)) (lf 1744981) (lf 126455917895732)) (node (node (lf 1812127763) (lf 1080969475899916352) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 7231979445490303877146) (lf 34638576050203) (lf 34638576050203)) (lf 15504007363) (lf 139652204945492)) (node (node (lf 17594132414476) (lf 8043681241621995257920) (lf 17594132414476) (lf 17594132414476)) (lf 117111747289283) (lf 9372026984762365821102) (lf 126456320688186)) (node (node (lf 1324083581831888902) (lf 8412724220483030745172) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 43985633099844) (lf 3285391) (lf 1080973869248479260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926881884864556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515697) (lf 8634103170363527299168) (lf 1515697) (lf 1515697)) (lf 14027448519) (lf 119856969113690)) (node (node (lf 112711552868493) (lf 8412616116499787612212) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 7305604288900155785236) (lf 132504104607889) (lf 132504104607889)) (lf 189122443116616) (lf 128655075369066)) (node (node (lf 117110136316053) (lf 126458065764436) (lf 117110136316053) (lf 117110136316053)) (lf 140200686117023) (lf 1071983720075411622) (lf 94568200896540)) (node (node (lf 8191210140627843104918) (lf 8043699260418551283784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1468216364241534982) (lf 140203706269886) (lf 139652205051988))) (node (node (node (lf 872488965) (lf 8043681230626878980140) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 6493920521460625080328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 123709085573325) (lf 123154631229468)) (node (node (lf 1433739) (lf 8634031088580233429044) (lf 1433739) (lf 1433739)) (node (lf 101716973740181) (lf 936849887495585812) (lf 101716973740181) (lf 101716973740181)) (lf 15101321423) (lf 139650459451403)) (node (node (lf 6715326495144419672198) (lf 139653279039588) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953575609) (lf 131407411962059) (lf 139649520697388)) (node (node (lf 2885984291) (lf 1035947774485151816) (lf 2885984291) (lf 2885984291)) (lf 4899512329) (lf 3293455) (lf 954862082686615580))) (node (node (node (lf 1105927) (lf 837769598329110580) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 7674737322161552801800) (lf 3288719403) (lf 3288719403)) (lf 8855378520966094717072) (lf 139649519812619)) (node (node (lf 5436219409) (lf 1080990366486626356) (lf 5436219409) (lf 5436219409)) (node (lf 855785096552431766) (lf 828752501724708890) (lf 855785096552431766) (lf 855785096552431766)) (lf 53332622835744) (lf 1026930675532202056)) (node (node (lf 50031738740763) (lf 1035937877940830266) (lf 50031738740763) (lf 50031738740763)) (lf 15235342531) (lf 140203907735759) (lf 123157517369440)) (node (node (lf 10773348923200854310916) (lf 8412670172889455689804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 129206375243971) (lf 3178801) (lf 954868679756480540))) (node (node (node (lf 13490135177) (lf 8264979113515059462196) (lf 13490135177) (lf 13490135177)) (node (lf 1450033) (lf 7453178237092054122508) (lf 1450033) (lf 1450033)) (lf 14295908500) (lf 139650056749067)) (node (node (lf 14161191059) (lf 1008916279908368456) (lf 14161191059) (lf 14161191059)) (node (lf 1581243) (lf 891820490707484740) (lf 1581243) (lf 1581243)) (lf 8634112179769926238370) (lf 1080983766396960858)) (node (node (lf 2214846487) (lf 8412634137495366893632) (lf 2214846487) (lf 2214846487)) (lf 125907840344261) (lf 62129856716849) (lf 1026926278358106176)) (node (node (lf 12282355879) (lf 1035953272848678996) (lf 12282355879) (lf 12282355879)) (lf 114912724082885) (lf 3219847) (lf 1008922871206674460)))) (node (node (node (node (lf 1335429) (lf 918834391085056044) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 139653413634148) (lf 1400875) (lf 1400875)) (lf 14966972619) (lf 125354527252580)) (node (node (lf 139275) (lf 1144024268595068980) (lf 139275) (lf 139275)) (node (lf 12148170899) (lf 6272613642368306118676) (lf 12148170899) (lf 12148170899)) (lf 51683154018330) (lf 131953610285168)) (node (node (lf 954862087250813074) (lf 1008926175513018458) (lf 954862087250813074) (lf 954862087250813074)) (lf 140200551866527) (lf 1974503) (lf 109961363914780)) (node (node (lf 10625756950164884652048) (lf 8633995070778330677320) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15503777987) (lf 3260675) (lf 126458870825056))) (node (node (node (lf 4630814725) (lf 8855337969871575646252) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 7453151213295266594824) (lf 26941055131661) (lf 26941055131661)) (lf 132506252353743) (lf 100067101958188)) (node (node (lf 1695879) (lf 1035947773142974516) (lf 1695879) (lf 1695879)) (node (lf 12148056213) (lf 8191246162823429537812) (lf 12148056213) (lf 12148056213)) (lf 140202833862815) (lf 954868683447631936)) (node (node (lf 101715631349911) (lf 139653681692778) (lf 101715631349911) (lf 101715631349911)) (lf 12953526433) (lf 130857656139946) (lf 900818891721736244)) (node (node (lf 15235063971) (lf 8412724213885960978504) (lf 15235063971) (lf 15235063971)) (lf 14027399367) (lf 3178785) (lf 1053941275965161500))) (node (node (node (lf 581639) (lf 954863188640956468) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 6272559594774731063308) (lf 3154468903) (lf 3154468903)) (lf 14698586323) (lf 864790093561856052)) (node (node (lf 14026940557) (lf 1144046258827952180) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 7231871359099246788634) (lf 12953526455) (lf 12953526455)) (lf 123709957996704) (lf 1008918476045942860)) (node (node (lf 981886983952621706) (lf 8265096210403906191418) (lf 981886983952621706) (lf 981886983952621706)) (lf 55530505150531) (lf 131407411994799) (lf 131953610391664)) (node (node (lf 12148056227) (lf 1144037464345411660) (lf 12148056227) (lf 12148056227)) (lf 8043708269824413548682) (lf 3162439) (lf 139650862153756))) (node (node (node (lf 221195) (lf 7379562419573154644020) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 7453250294686092181516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14967005383) (lf 105565330604043)) (node (node (lf 14161240211) (lf 1080973873946427464) (lf 14161240211) (lf 14161240211)) (node (lf 1581229) (lf 7674737355146901635140) (lf 1581229) (lf 1581229)) (lf 6778552356) (lf 1026943867054456843)) (node (node (lf 4228112411) (lf 1035944475413348416) (lf 4228112411) (lf 4228112411)) (lf 125908377247941) (lf 16175194321) (lf 1008916277895102536)) (node (node (lf 12416508069) (lf 139653413503060) (lf 12416508069) (lf 12416508069)) (lf 114362968260804) (lf 10201686044) (lf 126458467663900))))) (node (node (node (node (node (lf 286725) (lf 139653278367772) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 1144037465284935770) (lf 12416508041) (lf 12416508041)) (lf 5436465227) (lf 98966248185908)) (node (node (lf 1400971) (lf 1035933479491600436) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 6051225691885624573972) (lf 132504104607919) (lf 132504104607919)) (lf 14899888278) (lf 116560447496276)) (node (node (lf 46731190509573) (lf 126457528893516) (lf 46731190509573) (lf 46731190509573)) (lf 1432179320012783646) (lf 125909249589412) (lf 126459139154020)) (node (node (lf 14966595743) (lf 1144034165005172800) (lf 14966595743) (lf 14966595743)) (lf 7822338331541218279556) (lf 1859763) (lf 126457528647756))) (node (node (node (lf 1204363) (lf 1080963977670688812) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 6051162634893771505672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1712209) (lf 17046896775)) (node (node (lf 81605370723245044590002182) (lf 8633995059783214399540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 828752501322055700) (lf 12550824083) (lf 12550824083)) (lf 122060489179290) (lf 900822189384204346)) (node (node (lf 100615582834835) (lf 1026943872557416544) (lf 100615582834835) (lf 100615582834835)) (lf 9371810785588751548574) (lf 1974473) (lf 17046896668)) (node (node (lf 123705863905425) (lf 8412670170690432434248) (lf 123705863905425) (lf 123705863905425)) (lf 4899528773) (lf 3293449) (lf 17047535768))) (node (node (node (lf 10000375941) (lf 8265123224305089069100) (lf 10000375941) (lf 10000375941)) (node (lf 24741830492172) (lf 6493992579054663139336) (lf 24741830492172) (lf 24741830492172)) (lf 123709085556881) (lf 900814492802809900)) (node (node (lf 1187857) (lf 8634085131775761973300) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 6494019608349008805910) (lf 105015642841255) (lf 105015642841255)) (lf 17114587343) (lf 918844280247222279)) (node (node (lf 720660063086346376) (lf 1035933479894253626) (lf 720660063086346376) (lf 720660063086346376)) (lf 5033730115) (lf 62129856929839) (lf 1026919681288339508)) (node (node (lf 15235113123) (lf 8634103157169387765832) (lf 15235113123) (lf 15235113123)) (lf 1663051) (lf 3211559) (lf 123157516910620))) (node (node (node (lf 1188959098322862084) (lf 1053942380443287604) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040468655) (lf 6051207673089068548108) (lf 16040468655) (lf 16040468655)) (lf 1728659) (lf 981883684142137396)) (node (node (lf 14027202705) (lf 954868686333313088) (lf 14027202705) (lf 14027202705)) (node (lf 12953526425) (lf 7453250302382673575962) (lf 12953526425) (lf 12953526425)) (lf 15369789635) (lf 1026937269984591883)) (node (node (lf 15944730714125) (lf 1144037463137452090) (lf 15944730714125) (lf 15944730714125)) (lf 55530505150469) (lf 9372026984762366017742) (lf 981886983549435962)) (node (node (lf 15369412773) (lf 8412697198885266473044) (lf 15369412773) (lf 15369412773)) (lf 1679437) (lf 3211609) (lf 1026930672914726940)))) (node (node (node (node (lf 548875) (lf 819754099771080748) (lf 548875) (lf 548875)) (node (lf 1450149) (lf 139653413552218) (lf 1450149) (lf 1450149)) (lf 6375989323) (lf 109961364463688)) (node (node (lf 81000833945388945089052676) (lf 7822320306140008218676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460881) (lf 828747003763834900) (lf 12953460881) (lf 12953460881)) (lf 794709) (lf 125356540485732)) (node (node (lf 117110136283283) (lf 981901279213862996) (lf 117110136283283) (lf 117110136283283)) (lf 106115691372703) (lf 131407143526599) (lf 17047535623)) (node (node (lf 12819095703) (lf 1035953271506501696) (lf 12819095703) (lf 12819095703)) (lf 8412670172896167501956) (lf 17114710238) (lf 126458065518676))) (node (node (node (lf 1597587) (lf 8412580083304722071596) (lf 1597587) (lf 1597587)) (node (lf 129204361715875) (lf 5903624711100845686792) (lf 129204361715875) (lf 129204361715875)) (lf 62127843418129) (lf 12214951964)) (node (node (lf 1433745) (lf 8265096207105371308084) (lf 1433745) (lf 1433745)) (node (lf 434196) (lf 855785094202769428) (lf 434196) (lf 434196)) (lf 15101321435) (lf 126456319918091)) (node (node (lf 12282175639) (lf 126459139506276) (lf 12282175639) (lf 12282175639)) (lf 4362584096) (lf 7382851658) (lf 954857689203769388)) (node (node (lf 1008911880453079184) (lf 1144030867007111240) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 4899528713) (lf 3162383) (lf 100067638149148))) (node (node (node (lf 13221666949) (lf 1035953270164324396) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 936849886690279432) (lf 11611234445) (lf 11611234445)) (lf 132505178546321) (lf 1008900883859898412)) (node (node (lf 3288473609) (lf 8855464075059188760628) (lf 3288473609) (lf 3288473609)) (node (lf 855785096552530086) (lf 828750302701420570) (lf 855785096552530086) (lf 855785096552530086)) (lf 6510338129) (lf 954873077803057163)) (node (node (lf 1269787) (lf 8043681238323460374586) (lf 1269787) (lf 1269787)) (lf 15235326147) (lf 132507192090831) (lf 139650057568308)) (node (node (lf 55528894341157) (lf 139653413404744) (lf 55528894341157) (lf 55528894341157)) (lf 113813212455107) (lf 3162411) (lf 17047142428))) (node (node (node (lf 110511187370117) (lf 7379535397975390371892) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819226791) (lf 6272586616372495335436) (lf 12819226791) (lf 12819226791)) (lf 5704818709) (lf 1053941277911760948)) (node (node (lf 10134659219) (lf 918844287360794696) (lf 10134659219) (lf 10134659219)) (node (lf 4161232938) (lf 7674701303260138422298) (lf 4161232938) (lf 4161232938)) (lf 15504007331) (lf 1008926172627337306)) (node (node (lf 15944663597068) (lf 8265042170506912530496) (lf 15944663597068) (lf 15944663597068)) (lf 125907840311491) (lf 9372026984762097385646) (lf 139650460221498)) (node (node (lf 1324083581831888902) (lf 1035951073825390676) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 43985633099788) (lf 3342703) (lf 139651399090204)))) (node (node (node (node (lf 1106053) (lf 1144013272941756460) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 1144039664710877280) (lf 1450121) (lf 1450121)) (lf 14966989007) (lf 123155503964256)) (node (node (lf 774698310208405636) (lf 1035937877538177076) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8855301943827497320592) (lf 7453178241490100633620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6308978762) (lf 128655075401834)) (node (node (lf 117110136283269) (lf 1053958873251922004) (lf 117110136283269) (lf 117110136283269)) (lf 105015911309487) (lf 15504023753) (lf 98966247473180)) (node (node (lf 1318945) (lf 8265060189303468556360) (lf 1318945) (lf 1318945)) (lf 13490512067) (lf 140203706269886) (lf 1080983767537811546))) (node (node (node (lf 2483101701) (lf 8265042159511796252716) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 828743704423596040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 132505178595533) (lf 125353654517788)) (node (node (lf 1695883) (lf 8855392017465150701620) (lf 1695883) (lf 1695883)) (node (lf 12148170917) (lf 1071957876316946452) (lf 12148170917) (lf 12148170917)) (lf 17114603743) (lf 139650460115002)) (node (node (lf 88520954929301) (lf 131956831862896) (lf 88520954929301) (lf 88520954929301)) (lf 12953575601) (lf 131407411962027) (lf 100067638968372)) (node (node (lf 2886000675) (lf 8634058121173113978952) (lf 2886000675) (lf 2886000675)) (lf 5436416009) (lf 3162391) (lf 1008905279020367900))) (node (node (node (lf 73735) (lf 864791196093382708) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 5682263784414951669772) (lf 3288719399) (lf 3288719399)) (lf 8855446076609906933904) (lf 100067638861876)) (node (node (lf 9731940489) (lf 139653413240884) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 7453223280784909303834) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025113761) (lf 1053952273296474184)) (node (node (lf 50031738707987) (lf 8633977048683239768122) (lf 50031738707987) (lf 50031738707987)) (lf 14161633475) (lf 140203907735727) (lf 125356540624996)) (node (node (lf 10773348927598900822020) (lf 1035944476218654796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 129207314784459) (lf 3244337) (lf 981890277923356700))) (node (node (node (lf 7379382255801213173892) (lf 8412553066105004310580) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446957) (lf 6272613637970259607564) (lf 62126769446957) (lf 62126769446957)) (lf 117112082825364) (lf 139650057461812)) (node (node (lf 10403111059) (lf 1026930678417883208) (lf 10403111059) (lf 10403111059)) (node (lf 1532085) (lf 936856486981271620) (lf 1532085) (lf 1532085)) (lf 1876069) (lf 1080983766665396314)) (node (node (lf 4228128799) (lf 8043735284817523802176) (lf 4228128799) (lf 4228128799)) (lf 112713432342661) (lf 7584202832) (lf 918844285347528776)) (node (node (lf 15503646887) (lf 8634103163766457532500) (lf 15503646887) (lf 15503646887)) (lf 114912724082829) (lf 12214951943) (lf 1026937269984591900)))) (node (node (node (node (lf 1597573) (lf 954863188104085548) (lf 1597573) (lf 1597573)) (node (lf 32438613270563) (lf 1144046262049177700) (lf 32438613270563) (lf 32438613270563)) (lf 16040714443) (lf 15436284039)) (node (node (lf 253963) (lf 7822338320538517733428) (lf 253963) (lf 253963)) (node (lf 12550856883) (lf 828750302298767380) (lf 12550856883) (lf 12550856883)) (lf 122610245066955) (lf 17047142535)) (node (node (lf 7822230218758660702340) (lf 1026940574022533210) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 140200551833775) (lf 1892553) (lf 116558433779740)) (node (node (lf 106113677910169) (lf 8855355999663247949896) (lf 106113677910169) (lf 106113677910169)) (lf 15503843527) (lf 3318163) (lf 1080987066072694880))) (node (node (node (lf 9463472261) (lf 1144024268058198060) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 7674512142180183867400) (lf 24741897609229) (lf 24741897609229)) (lf 123709085556937) (lf 100067101212683)) (node (node (lf 1433759) (lf 8634058110177997701172) (lf 1433759) (lf 1433759)) (node (lf 828761849185206420) (lf 7231817313704694988822) (lf 828761849185206420) (lf 828761849185206420)) (lf 17114587355) (lf 1026926274868150283)) (node (node (lf 88520954912905) (lf 139654084345968) (lf 88520954912905) (lf 88520954912905)) (lf 12953460897) (lf 130857655943338) (lf 918833290231250996)) (node (node (lf 11476983971) (lf 1035951073020084296) (lf 11476983971) (lf 11476983971)) (lf 13490512009) (lf 3178789) (lf 139650056749084))) (node (node (node (lf 1122439) (lf 981884786405228596) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 6493920523659648335884) (lf 4228243495) (lf 4228243495)) (lf 14295916739) (lf 864790088797028363)) (node (node (lf 10805715081) (lf 900822192269885498) (lf 10805715081) (lf 10805715081)) (node (lf 106115288719513) (lf 7453232287984164061210) (lf 106115288719513) (lf 106115288719513)) (lf 123709957996704) (lf 1080976069815566412)) (node (node (lf 981886983751221386) (lf 8855392020763685584954) (lf 981886983751221386) (lf 981886983751221386)) (lf 55531042021443) (lf 140203773485263) (lf 17047142552)) (node (node (lf 15369281699) (lf 1035953272311808076) (lf 15369281699) (lf 15369281699)) (lf 8634004080183119200394) (lf 3227975) (lf 918844280247222300))) (node (node (node (lf 352267) (lf 7527136372163099492404) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 7305703363693911605260) (lf 11879702701) (lf 11879702701)) (lf 14967005335) (lf 105565331218496)) (node (node (lf 7748434236364146507923) (lf 139651399991368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482925) (lf 6778552356) (lf 1026943869671735392)) (node (node (lf 4228112407) (lf 1144030866470240320) (lf 4228112407) (lf 4228112407)) (lf 117111747289221) (lf 16175194289) (lf 1026930676404617288)) (node (node (lf 11208532105) (lf 8412724223781565628506) (lf 11208532105) (lf 11208532105)) (lf 936861435992506508) (lf 94568201642028) (lf 1026943867054456860))))) (node (node (node (node (node (lf 548869) (lf 131956831289372) (lf 548869) (lf 548869)) (node (lf 1515687) (lf 1035953273251332186) (lf 1515687) (lf 1515687)) (lf 5436465223) (lf 12215058571)) (node (node (lf 1663115) (lf 8633941016587685855284) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 6125012668180596998164) (lf 12953460909) (lf 12953460909)) (lf 14094483606) (lf 119858981978123)) (node (node (lf 46732801187861) (lf 1053954475205410892) (lf 46732801187861) (lf 46732801187861)) (lf 106115691405495) (lf 15504007367) (lf 1080989264223535204)) (node (node (lf 10671579287) (lf 8412724209487914467392) (lf 10671579287) (lf 10671579287)) (lf 8412634141899923931268) (lf 1728691) (lf 981901277200597076))) (node (node (node (lf 1335435) (lf 139650191949868) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 6272523563778688778248) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 53331750395977) (lf 17046896779)) (node (node (lf 1187979) (lf 8855355988668131672116) (lf 1187979) (lf 1187979)) (node (lf 6863008549520194945170) (lf 7305649324896429572116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410617757850) (lf 954865384912748602)) (node (node (lf 10268893331) (lf 126458871070816) (lf 10268893331) (lf 10268893331)) (lf 9371810785588751483038) (lf 131956832239816) (lf 810742501127651372)) (node (node (lf 123708011454617) (lf 1035944475950219336) (lf 123708011454617) (lf 123708011454617)) (lf 40136939708425) (lf 3178765) (lf 100067101212700))) (node (node (node (lf 11074117765) (lf 1035947772606103596) (lf 11074117765) (lf 11074117765)) (node (lf 26391299260428) (lf 6494019600652427411464) (lf 26391299260428) (lf 26391299260428)) (lf 132505178579089) (lf 918828891312324652)) (node (node (lf 1140957193) (lf 8855446060660679245876) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 6051252716781923729434) (lf 105015642841239) (lf 105015642841239)) (lf 17114587295) (lf 918844280247222283)) (node (node (lf 828750302635278484) (lf 1144019870951145530) (lf 828750302635278484) (lf 828750302635278484)) (lf 13356277955) (lf 13503521126143666798638) (lf 126455918034996)) (node (node (lf 8338730055520019054755) (lf 8855464086054305038408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 50032947060803) (lf 3260711) (lf 125356540198940))) (node (node (node (lf 9740205138888510980100) (lf 1080963978207559732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 6272568601973985820684) (lf 11745452199) (lf 11745452199)) (lf 14698569923) (lf 1008905281906409524)) (node (node (lf 7674638256168252833928) (lf 1026926280371372096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864792845495992472) (lf 7674611231267590848538) (lf 864792845495992472) (lf 864792845495992472)) (lf 15369789603) (lf 1080980468130512980)) (node (node (lf 18143888187405) (lf 7527172407557188288576) (lf 18143888187405) (lf 18143888187405)) (lf 55531042021381) (lf 9372026984762366017710) (lf 1008908581313708090)) (node (node (lf 15369281669) (lf 1035947775290458196) (lf 15369281669) (lf 15369281669)) (lf 44535388921869) (lf 3277151) (lf 126457259556892)))) (node (node (node (node (lf 286739) (lf 7379508371979579588652) (lf 286739) (lf 286739)) (node (lf 1515685) (lf 8855491117547673960538) (lf 1515685) (lf 1515685)) (lf 7449731143) (lf 112160387686476)) (node (node (lf 81000834017446539126980612) (lf 8043681235024925491252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817457) (lf 7010456383720266088468) (lf 16174817457) (lf 16174817457)) (lf 696393) (lf 15436529799)) (node (node (lf 99516071190661) (lf 1008922876978135124) (lf 99516071190661) (lf 99516071190661)) (lf 140200686117047) (lf 127008828350631) (lf 17047535627)) (node (node (lf 14966579351) (lf 139653413339200) (lf 14966579351) (lf 14966579351)) (lf 12027628456416746422278) (lf 17114710206) (lf 1053958871238656084))) (node (node (node (lf 1597603) (lf 7527172396562072010796) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 6051198663690790535176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 62128917192777) (lf 102263909990428)) (node (node (lf 1695889) (lf 8412670159695316156468) (lf 1695889) (lf 1695889)) (node (lf 3557064724) (lf 882806691967041556) (lf 3557064724) (lf 3557064724)) (lf 123710025195727) (lf 1053944576715079738)) (node (node (lf 12282159251) (lf 1053967669344944228) (lf 12282159251) (lf 12282159251)) (lf 35738289045536) (lf 7382851626) (lf 1008900884732313644)) (node (node (lf 1335331) (lf 8265123239698251857992) (lf 1335331) (lf 1335331)) (lf 5436416069) (lf 3211535) (lf 900818886352863260))) (node (node (node (lf 13221798021) (lf 1080990365949755436) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 7305793433487435923464) (lf 11611185293) (lf 11611185293)) (lf 132506252353681) (lf 126455381057580)) (node (node (lf 5435957257) (lf 1144039661758087220) (lf 5435957257) (lf 5435957257)) (node (lf 855785096552530070) (lf 6272631660065350516762) (lf 855785096552530070) (lf 855785096552530070)) (lf 53332689952801) (lf 981894679258415176)) (node (node (lf 50029725442067) (lf 8265042167208377647162) (lf 50029725442067) (lf 50029725442067)) (lf 13624729795) (lf 132507192090799) (lf 109963377836104)) (node (node (lf 55528894275589) (lf 8855491107652069310536) (lf 55528894275589) (lf 55528894275589)) (lf 129206509478091) (lf 3195179) (lf 1008908577555300380))) (node (node (node (lf 13490004101) (lf 7527109350565335220276) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 6493947545257412608012) (lf 16040452263) (lf 16040452263)) (lf 117112149942421) (lf 1053941278180196404)) (node (node (lf 10403094675) (lf 954873084379824200) (lf 10403094675) (lf 10403094675)) (node (lf 4161232922) (lf 7453376403172240179226) (lf 4161232922) (lf 4161232922)) (lf 15772442819) (lf 126458467663883)) (node (node (lf 17594132365324) (lf 8412616123096857378880) (lf 17594132365324) (lf 17594132365324)) (lf 125908377182403) (lf 9372022478413690945710) (lf 900825488791502912)) (node (node (lf 11745419427) (lf 8855446078252865290324) (lf 11745419427) (lf 11745419427)) (lf 42336164282380) (lf 3252619) (lf 954875276826345500)))) (node (node (node (node (lf 1138821) (lf 864791195556511788) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 139653413601376) (lf 1515657) (lf 1515657)) (lf 16040730831) (lf 123155503997024)) (node (node (lf 918813498284261508) (lf 8633977045384704884788) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 7674539170375017906196) (lf 12282405043) (lf 12282405043)) (lf 6308978714) (lf 131953610252400)) (node (node (lf 810731505810817156) (lf 1080980471016194132) (lf 810731505810817156) (lf 810731505810817156)) (lf 140200551866551) (lf 1892581) (lf 102264782405660)) (node (node (lf 35736342732817) (lf 8412634141893413404744) (lf 35736342732817) (lf 35736342732817)) (lf 13893181639) (lf 3187075) (lf 139652607705178))) (node (node (node (lf 4630585349) (lf 8412616112101741101100) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7231790284410349322248) (lf 1417261) (lf 1417261)) (lf 123709085573321) (lf 15435268107)) (node (node (lf 1302663) (lf 1144030865664933940) (lf 1302663) (lf 1302663)) (node (lf 12148170901) (lf 7305793440084505690132) (lf 12148170901) (lf 12148170901)) (lf 15101321375) (lf 900825487919087680)) (node (node (lf 84122774184073) (lf 17047535798) (lf 84122774184073) (lf 84122774184073)) (lf 12953575585) (lf 131407411765419) (lf 837768496938434612)) (node (node (lf 11476967587) (lf 8855419050058031251528) (lf 11476967587) (lf 11476967587)) (lf 114912455614661) (lf 3277079) (lf 1026919677798285340))) (node (node (node (lf 188423) (lf 900819993112412212) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 6051198665889813790732) (lf 4228259887) (lf 4228259887)) (lf 8855446076609772716176) (lf 837768495797583924)) (node (node (lf 10805715085) (lf 8855491096656953032756) (lf 10805715085) (lf 10805715085)) (node (lf 12416639157) (lf 6272640667264605274138) (lf 12416639157) (lf 12416639157)) (lf 15101313232) (lf 1080973871060746312)) (node (node (lf 837756402512576650) (lf 8855337977568157040698) (lf 837756402512576650) (lf 837756402512576650)) (lf 15235375299) (lf 140203773485287) (lf 15436529816)) (node (node (lf 10773348927599370608644) (lf 1144030867275546700) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 129207314800843) (lf 3309887) (lf 1008911876090232860))) (node (node (node (lf 1138699) (lf 1035930180956667956) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 828750301761896460) (lf 62125695672337) (lf 62125695672337)) (lf 117112082825364) (lf 102266795671563)) (node (node (lf 12013723795) (lf 126457260458056) (lf 12013723795) (lf 12013723795)) (node (lf 1532077) (lf 936857586492899398) (lf 1532077) (lf 1532077)) (lf 827460) (lf 139652607565914)) (node (node (lf 6375612447) (lf 8265096213702441074752) (lf 6375612447) (lf 6375612447)) (lf 125908377215173) (lf 7584202800) (lf 954873082366558280)) (node (node (lf 127005875364007) (lf 1144039663905570900) (lf 127005875364007) (lf 127005875364007)) (lf 112713566560397) (lf 15436144651) (lf 126458064961564)))) (node (node (node (node (lf 1204359) (lf 1008906383632629804) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 139653682085994) (lf 58827831877675) (lf 58827831877675)) (lf 14966972615) (lf 128653062135914)) (node (node (lf 385035) (lf 8265060178308352278580) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 7305631310497920057364) (lf 12282388643) (lf 12282388643)) (lf 122610245066907) (lf 17047142411)) (node (node (lf 954862087049461892) (lf 126458468417626) (lf 954862087049461892) (lf 954862087049461892)) (lf 140200551833759) (lf 16175112393) (lf 123155503644700)) (node (node (lf 123705863954585) (lf 1144026468960534600) (lf 123705863954585) (lf 123705863954585)) (lf 8486430125394151096454) (lf 3178761) (lf 139653010358368))) (node (node (node (lf 10000343173) (lf 8265096202707324796972) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 8191020976244990836744) (lf 26941055082509) (lf 26941055082509)) (lf 132505178579145) (lf 100067101990956)) (node (node (lf 1695903) (lf 1144034164199866420) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 7453178242589612261398) (lf 101717107957911) (lf 101717107957911)) (lf 14967070879) (lf 126456722620427)) (node (node (lf 101715631349909) (lf 7379562422871689527354) (lf 101715631349909) (lf 101715631349909)) (lf 106115288670369) (lf 129207784521898) (lf 954862087250280500)) (node (node (lf 12013854883) (lf 8855446071655795523656) (lf 12013854883) (lf 12013854883)) (lf 13490495625) (lf 3195173) (lf 102266795671580))) (node (node (node (lf 1237127) (lf 1008906384169500724) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 828743704692031500) (lf 11879702699) (lf 11879702699)) (lf 14295916691) (lf 864790093830291508)) (node (node (lf 14026940553) (lf 954865387798429754) (lf 14026940553) (lf 14026940553)) (node (lf 12416639129) (lf 828755800259641370) (lf 12416639129) (lf 12416639129)) (lf 15101198496) (lf 1080976070084001868)) (node (node (lf 8043618172539877081226) (lf 1144030866067587130) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 55530505183301) (lf 140203773485231) (lf 864793393237590074)) (node (node (lf 11611185285) (lf 1144039663368699980) (lf 11611185285) (lf 11611185285)) (lf 8634058124478226456714) (lf 3293511) (lf 954873077803057180))) (node (node (node (lf 614411) (lf 7822284277342989189172) (lf 614411) (lf 614411)) (node (lf 132503030849709) (lf 7674638245168773726220) (lf 132503030849709) (lf 132503030849709)) (lf 14161600663) (lf 109963377729608)) (node (node (lf 1220629) (lf 954875283403079756) (lf 1220629) (lf 1220629)) (lf 105565599989932) (lf 15369789637) (lf 126458870685792)) (node (node (lf 10805829787) (lf 8265123235300205346880) (lf 10805829787) (lf 10805829787)) (lf 125907840311429) (lf 16174948529) (lf 1053952274168889416)) (node (node (lf 1368229) (lf 1035951074228043866) (lf 1368229) (lf 1368229)) (lf 114362968260748) (lf 94568200896523) (lf 126458870366236))))))
set_option maxRecDepth 524288 in
private def p17870 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12225dac4210b192ece025811c9763021413480c2975f16642d04bad809e00c25d5c4eb0b112ea612981b3047208925d2c4191749048607781568237048400c811a974f116c2384ba5869e0e7a1c6c1cd04890e0e1c1801d07192e8e22d8472971f01e403e8b8e9743079415e4b9f825a122a5cec45908e92e6e1bb8478973311642394b97852e0af25cac37b0a091c3e09682ce8bbf177c3874b9389c614e21eac3d509412e460968484968309a4193470189ce139401846ef88b61282356c46109450a2e25a84da84ff09fc14545df80f601fc2ef84990ddd177e23085de8bef155406145df8bbe1c0425a84d70d5a177c38084b50b1a154c2aa85910bee01dc22780c30312128c5a086ee971f09d4121470b84e215a2356cb410dde1c2c2ef8701096216342a086ad0ae92e3620b84d68d7f0d641fd46ad884a135a115c22b0a75177e35685df0d7d1ab603d807d171a0bc43564b8d96821bbc5c5c309097a16425a0c07b00fe126231bc07f00fa14c22efc07b00f218dc2eec19902d501a620a844f0185016602c85df0bba2d04034800b03d92e260248096970f0f7c1f1834908052da60718b68970b033c06380cd14fd16ee2dd838e970713a429c45bb8b76019a5c0c03d012d2dfe00f815896fb061c07a8156893f127c580457d8afa0a525bdc461095a12825bcc0ef16ef05fc0ab40fb82ae056c07d84a096bb13c45ae450d8a1a16225bac0bd03550d4625a84d682f30d4c1a8858881d303a402b817896e70d2c1c24b7188260e7a5a1c45908e106c62a9858c801f06c40078b4303d92cee1dc839e81b3036459d4b6f896a16420c7c18f02652db62ae858c96d7152c29e4065818e01925b4c4d503592d9e0c8832096cb15b42b58b6389d214fa5b0c45903812d7e2a680c296af063402f8b5e96430d2c1c445f1884617c22f9c4e30a7d17c62c585f080cb00cc03245b78b6e004a0cdc0a5033517c6138856c8bdf00ac0f445ed8a7e138c27881e88bd706ec0f445a38b46019a2f3c421068e0e7a2f1c32104e21632218c5e30861171e180832c8b73140c1c4434b869a0d2c2c445a5896a163202bc5c70b6e015a2cec0790b39032602c85a4811b0324046405b80c62c82003c05b000d16c60b98b56872701e42dc425b84b616c2032c05500c9019e02a8066811f01e4047422580fa08921c7c05b071d048e02d839280af015c09145d988560faa113c07d044d17062f785c0814b17c405245c98bb217b22dfc5eb0bcd16662f985988b3717cc2df40138b36004a2ccc599002505e602c85c881d703ac02b8178965302145944b25810a2c921edc08707b50266040809887bb021c1ee43e1810e0f820fcc06103f108d60428234845f02141174231810a08c2585c085161508ce0428232873f018c1cf413380be04ca03ac05d00e9025e0408096812b020404a4b0181062c020acc08302b1055e041815682bb020c0ae4afd80c22bf25afc2710b9d2d1e0c0805f026a2d1a5aec4ef00612d6e15c811696b30bec0d545e988c2129a2ebc5e90bad2d5e0748122968b04dc24340fd824a03f259fc399090d07b602c81ec878301741e0459d8b3a023a59ec2810185175614180c28b7716ec2cf45c984b62cf21efc08707bd0a2e14580c287c7021c1f145b98066023a2d6c2030b0102962d680a48b4b2cfc0f6400f80aa003a0f5c5a30ba9003e01a80648007015400185e90b9207ac00780051689000e02a85a50b72000a2d7c013014a16bc2cc4b55831a0b322edc0850bb517862ec85e08b3b16740524b538b4616aa5a8c263064d2d3e0d384de8e471e3c08387228b6716cc0524b4d888616025a5c2cf0ba7081c16a45cf882e030a2cbc0d50b2d17362f885cc8b4717bc2d1413d807e04f22d4c5f30b51170e2e9827a8b6301f402c81b5167a08942e285a78be6173a0b8c35f09f902360b88163014a02342cec5ad0be2169a2cbc081007a0252003c5c30b92165c2ce859f0bbe001a034c5b10149001e00380688bbb17bc2ee43c1878201d2001c0650006048a1c8c0870822030a003c00707212cee0408b3a8b6b17c42da4b439686170a0bcc17902452d2613682d08bb706dc11a45bb8be2176a2d7c5f30b5d0ce619c8326833716ec0cd415b8106056a5a3c0ed02652d1609180650b6a2d0e2f8859e963b021c58e4b418b3a172259fc5c9014a16742d9415f8106057a59ec1b503d5057e07a815e8ba702942e985f10b592cee0228094967310941fd4b378106057a192c41f09ad0c8e19280bd06452cd62a8858e86e30b74096829f059d07061b88470837f06fc0e08588966701c40a54b31825a0b42597c15102d12cb60dd803085270664196428585260a140614b2b805600b42794b2984d208ba22bc37b07f5114622880af08ad2c9e00c802d07092c960db8249045d2c561a78b149647021c20c834f07c504f602e80dd027a01d22dbc5eb0b6d2c861cf85070b112c7e05a80bb006106ee0dc81bb0b112c7620d83e29637160c2424b19815202dc0d64b1781c20a5258ac08708320f6a588c08706922c421dbc41300c60edc1a3839e9627061426a841509912c461f9841107b52c3e23e8146961b0f2424a4b0b837a08ba584c58705be2c1e0fa82d0960b0f2424c4b03886e112c0614b0181f6056222fc45d08be00c257fc2750af12bf60de826703f1) (ReplayFast.packedGroup 6 0x28fe187858e8b77161c16840078b76001a51ec4230322162c2644a3b88c212f42414a39897a1ab251bc04b023d28ce0838a31891e1cea4f0c9cd06be278206ac0d5170128b601f80ed026e0462507c45b094525760c58120926b16241a588eb89da00c2284c5090b910f0606f83c0900f1634193456789de0f4c29c411d803a0d2412d8297023915962b280c10acd17162cd85c48dd3012404a46e18b5617040e9405381fe2e62011c02301fe014c01180ff00c6017c2478489173212d437440539732014a30ac2f302ad0e8613a8330871f160c23b42b1847e023a011c02309522eda011c615075a008a046c1cd0561008e011808d0c2a018c1c783b511d62bda1c7c08d00461b8426a805f00ba0e840a586e7071d1b860318af9100e136230ac08d0046185437088eb89be201e09f801f002a2d6a370c06300ba292c1d48a4c8c2b02345db805f00ba13541d0814b081712d431243a180460ae615c86e7020b007c00a811e811b1b9c029c491091e1b82011c05300c6017451c8023076a2ae2011c05d00c6014c51c8abb074202341d98ab700ba018c02f84d5028a2a7c0118015173212b41c2880707f22a4c0828a60811b12441d0808c80a70eb4029410582c617e2029c49100ba28fc029810507420234475410580be017449a8144811b0184031805f020a1bfc470851280a7017451a83a9074a28f451b895d0c2a01741d08053004600542568b99126a2c442dc8385145a28ec51783e507f2201c03f840b14460234515495d80ba01845188255042628ca49ac4d511d70ea451e408d80720232470c583090d202e03d808c874f0e9c57a45b9804600542dc4807816e2dfa37ac27b149516ee00880050b7509ee1d583b115e507ae0f5827a8d2f02ec05b806300be1a5c26446e780c6017c358c459090d1a5e2308486871f007c00a811880af015c0f64105817602a40824007800e07b21a1c343074a0e3a08ec471023919fe58f839e8b9310841cf454786920f6a13bc0d70129096e23183570b1106d603f852b036a03240f6825b0b9609dc2e485468a1b2dbc2d284b504e219fc163850d0d6223844ae831f0dba123c4ab450d96de169433f84b50dce0c5c138869b06361a5c49a8561018623ac180850d1212111426d8195065914362d2850d0a8229ac52d46e78c5a0c2447046dd89ae2edc581467f8dba201c5b786dd0cfe282c1808bcc8dbb2dbc2d286dd0cfe0c042ab8a0f179a202a36ec67f05d22dbc2d282710a8212d436e89350d361a5c490856114d62424373818309b11b9e19080c30dbf06a422284da8dbb169425a8b8d058e19fc2d28541096a1b7437a86e714d61b7c26b843d091e1b5a36ecb6f096a1694138867f063e298c26b8b6f0b4a09c42a086dd018612d4379c0e309b11b7636e8a6b0de5298e26b8445176e030a33fcb6f060212d453186ac8a1b24d42ab8938858f12d42d28b6f17322f2433f84d7168e0b1c22c848308e214341db4a6b879214b2531c14d05dd296e2d28541126a24842ab8b7b12720f14296468b8e8a1c84083878a8d1317e430881070c051a162a8858c8d0311642c4467986c213da316c30f0b2117d623084a1174a122a2dbc35f09ed16c60c18bb087e3022c1f843c7810e02145b14103820619e210ec4a909a5082e180858e838310a42ba41058af61152081c20b0caa021c31f81c10c5a1a2c52d810316f61a22081c6850bea020403b80850106054424c8a6b0d02022c1e38a6d14c605b40b5821d020a040c2db85b094d7054419d8bcf0d29296e5eb868902a2021c0408017010a020c56f8a71043e08f434a8ad305f217b252ac1a7028d19fe22c84b50909187e21e84de8c2701cc0a5433b810e02142f980810052005c19d460986c613da0e0c62d0c7e082c32a848d0d0a2f5c344815108b21244303867f03821a04045816d02d603fc0ca81468c032c6c29f45fb953a2a340b18a5e8417082c17d82e50c010cee20083ff087a0e22105c20b05ca1822105c33b05ca082c2fd42e1839a0aaa105c02505ca005c1708117046e021c0408085004e020c52d821f0c262954105861f0c0a17cc0f4861b039a29aa309c2e516a60544309420b847608f40b38acb04162b1a52ac0810106295411d823d1516082c5424a9b810e020422183fe94eb021c04184b10949296e0428ac914b6058c0b28a9a94b72b24040808514b6058453a4a6f81020214041815101162b3c537823914d92f5e043808317ad2b3e0408085010629ac567823b15a12f5e22d84a697ab10942ba4bcf843e0bc2564c081010a020c5368ac902ce2a225e5c087010a2daa32acb530caa1a22350c1a7179119560588655173202cc5e7832117962dbc3504bcf8162009433c8133179e069c26c84a90c5a2f4e0a88496979f19545cc8bca979b0544177465596a61a2407f86790c5a05445e7863f179a0be432a816d055e08f41784bcf85fa2f3a5e8c45507fd2f3e1568654979b2d4c3448b4701fe19e4316867d02a205a424b8199095213643454b53810e020c2f443938066019c5a9839297971a14246868a979312d426c4bc7825a11642388485090e107c2064b3b843e0bb20e1c1c3038a1622206c3471675029603f840d01492f160708bc38306030a5e0c0e1177f06140614bbd836e08ba5ddc39500612ede02f8bb6977309d41954bb780c6)) (q (ReplayFast.packedGroup 6 0x337a655c2df195533864dd848d1349337e24889ea99bb12cc36e4cdb891a1e6a3cec48d0f3901ce16f807299b313a429d4cd589d2155c29d4ccd8a2e1e646668cd509ee0d6433c87890d02160c2384ccd89ee0d642c3851d0ef619e46664cd7894e2574250420b8a82082a66ac51d0ef5334e2a085748133011404c4cd18aae28fa667c37b08e133362388788993f327c0184ccb898e1642664c461185517de0ce830f0b1e0d040d185f6998f1164662c12d090d322622c8b908dc32e64026847082cf13a4644416182ce1b840b04cc38a922e0a566c08504d6173a0b3c16702c1001e207800694ef15942b484230b2129c613582348de71bcc26b46a78d4e041c32c416194ee058453846e182ca2b32065c039047e1b840654cc1838608ba65fc41b0a8d32f60e18b28997702ac05f84528587062c0ab40c985960b0c1a04011942212344f9400d801a00440644bef8962128a257c4af17de128265cc12d02950d5e2c184a3094e0d5c61d4cb788360f6a65ac58709091cbe397848d0e592ebe22f8470833b067429bc30d0681101e23284868673060c19c4343880e0d0a133c08504ce030a0e2c231045e071429c42538a6e094a04bc0db08220fd404b801d07b52d8e271853a8dff152c29d422b89d208aa368c2df05a515f637f80230a3a1b421aacbaf00cd0ac629b8b628197032c158411d86aa04721d8c2650af900de1d8803700cd32ce0268b27023132c601f8074971b158c2c746938d262f223acc1c90436094234ac04d0709173e07185ce8d2712d42c881830b1a09c434a86930eb206945c680c2995f06a465645f78aa617da656c3130622030a039c073195704b40a44ca98a762a7c2894ca78102021c2004ca58106021c2534ca3825e121c63c848499430b3c0fd82d4993f31ac5794c9d824a0b4230bc587059d183630b84910c19326e2c282ce99330b4416781f3064d325e16f8c64992b06441934c9385422cda648c29d1661323e2a78c830b0132362a7853a991712b43564c898a9214ea639c08718e5321e6358c8484bf097c1184c8588c21622641c25f04ca14ea640c25f045d31fe0db823298fb062459b4c73869200c24adcc73129e123c4ad4c73891a31ca405c3e7101531ee134823498570d541ed48ef985612444774c79883e0e7a479c2970b1123be477848d11e531de635858898eb0d1c6364c738922252a638c0ad01560c9a637c53f0a9e08ba636c299053600c2635c29f18d5316603080b918b1049e093814298d70a840184c698eee12343bd4c6188ca0a842c44bfb98c22fea633c12d17221224231839e98cb04b41694c63890625de2c382cc92db25dc247848d12d93186247848d1381317e098848a81e303c4079858898bb060c1934c5b81ee121a62cc05f016e0c9c16948a7891e22da213c8a7084e22623c7c46707b9184e09682df0c250f361ff8b87079a2c72395c72d091e1caa3bfc78f091e1dfa0c7c487031e120a62bc31716dd31562a085a498a712d43424c5186122dba627c1ff05a131361b183611325111622284330185312e2c488eb89d623aa624c36b08ed311e0ed81e3006131161ce85129757118c5d54c43839213e2620c4c50b19170e27c8577047214ba12cc0d30ae609642e1499586c60d844ca44cd898a0e5c24443eb899a0faa264c485090e107c2644b39878a2ce261fc4630b1130f61e286be9877106c1ee4c3988562bfa5f3c4a917cd30de16f8b30986b04b416a4c33803600bc1c24c31891a123c3bd4c2d968e12124bbcc2d12ed30be617848d09222232617c891091e22b2616c49112d130ae487848f11e52f460408087014e02d45e84c298046182a2ecc4e703ba1412217c42b085e222a152c3c90bb10a8e15182a500612f865f08400984f0dec1a483dc984b0a8c2738588984710ac2ba467f89ce138433f4c218a460e1260fc42b01160fb260ec3010655306e13a85769833066419843e186920f8260bc8c516c230562488896982711642414c1185060862607c4ed0b11301622c8c04981b116c2388ba30692302e026838698130b7c52d4c07808a100a602cb7f08e1300e1ac80ff08ed296e0fa8a5a980312344d743ef82ca0fba5ffc1950b8d2ff624688c297f727c424889ac931712344c545d5891a2492148c2910ba92fe61cc848297ef06643a14be797ce1632023c047013113ee0d384d8811b0734046846d09f52fd62468a1497e710740614245811609125f8c08b07dd2fbe20884d697db07241554ad388222b4a5f5c3170b212fa61a7841907b92f9e2a0852c97cb09c42c045dd811217725f1c1990f312f861f1841108052f7e3cc8bdd89221df25edc2db05a52de65bc84d897b306241934bcd88c600c25e2c44309ad2e06096848896ff0d6427b4b7b86ae0f8a5b4c57511ad2d8e20e826b046a00bc1f149bf891a123c4df41598b06120a07ac18701ea05625adc41d1617096c1f14af9820e1c9257ac031054a2bce23285888e33041c38c4ad3883a1602567c39914752b2e21e84d695930dcc2824ac7820e0ab255dc1070e3d15ae0de82670469094e135856a836b094c0da417d88c22e42074c17d01d10ac601c82b09573098c5e24ab781b6025a0c2c18516d1127e0c5849e953f099c5854a858a3629ae292839e94c701ec03e82f094c309ac0614a5b853a0b32525c3090b1d) (ReplayFast.packedGroup 6 0x139433f4897853e303a443c5390a7e1084530487980962cb2432c26117810eb608b811b009a2e9a1d4c04b00622ecc0f4836f175d0e9643283ad07520e94528486590ca0ecc1d78a5290cb2bec1da8a4e8deb1bd457b47bb89ee1d2660182ac8bc3044c5cc44d396be231460a8b5f118a178426988d916c2116451d88bd0f7621943a48b91062e12a45e9887889a7134c46b88d9166a2342269cb5f118a134c2f0c48d1165134e5af88c50bc2221c22c87490f76066444b88a50856134c2548b9110c928ee25e8a3b17d21bba44bcb5f182d17865af88c517e6235c2f0889717fe22cc5b088a508562f342a08b6897ff2d7c24688c497e723645e6855111a12f3646c8a3f10c9130626081b08bc32d7c24888c4868717841a1437982220de423a4bc383e607d42b44b5f96be173a5bac4e1172919be0fa8bda8cdb0e6460945cf91b219b43378b750b9e221a5bac4d7084a2dd45e68bc297ab105c1f04bcd97fe13625e1c8d719a6164a5dfcb6f07c216925ddc08902dd2dd63a48b75112e2d7c24788b319122b065cc845915812dd62248b5f09ad2d9e1ac83f096bf12d446c4169820e05a21c1c383071201241ff4b3392fa041c3ed42478116091a276c4e909da08d207bc0f7054d299629f853904d615b211fc23f14ca299a562c2df05ae046a560cc2d09b12ae624380ed031d283613681f894170c1c14e870e908b12345054573860221120bec4bd02f908762a0857304390f5625e846107a9282e24888310a3a210210ec21d0b29282625c85618ac21632502c485090604bc5dd4a0380c631d211fc08914ca2b0411f8ac49403006c015811893ff09b45b349fd815a2dd24f4c0491641279e2a58a3e8b6303742d845e38bc616424ecc41107b526be05380b1035925fe0f88b3092c303cc5e645098a122f6a49ac1a31665107e16f81f3061631921cdc4b309ba104c244419183ea2cc4632812d1922161c2c28485090e31c420f81910736030c63b826300d6010410c4233805e08bc119826b0acd153e2a5858e85b3153c5af410f852e0b6408782bc92470a5c16c870e8de311645cc8cc708e20444085839b18d624d2049c6f10126163c37b86f10126246c51f897f06020cb40ca86f7123627fc28e89af03ea1bb42be848f13c6333409682df198e052c598839b00d631aa422c21b05d91bde37880930b491bc637b8a051246283437c8797025a07d458482df1722121c59882d309660e6c635806b0082052c55c82188083012c020814886570a5c16c8b308127024c0e0c92303820b7c3cb41c1941a248c0fa81c1141214744dc832b0b0e13dc1ac836108e227a2195c92316621e5a0e0c5171419024e2a0832b0de2158c2b0855114061fec50089e7135e2584376891b0afa0c7c18780c312fe15dc1398275108a145c4fe81c113b2024c27c81c904a2086c29749618de2158c195855114061fec376857d0ac2332c06189e7135e28042a0896112fe15d42bb8425085209cc13a89d9108a024c28b89fd1886094417b82b107fd258629782f312c2087c17d884493cf147437849b397aa13724c1c1a509b91fee2a08bd506a11bc637889fe8dbb2dbc18f84b50db91bc648f84b516de0c7c13882c713ce1bc424789b28de31bc436e432b8aae152c505891f13fe12d41638b6f0c5a279c1808983065609d442382fd0ff62b1c45d4a038a1a280a52fc02d003a045a52ec08700c209bc5f943f588220fd41ef478d99b61e3252cc08708362efa0c5c18b166d0e3614e8c92855f13a4271852682cb07345e7821f071a05941574a5788b2333a511c3fb080310044c3c0db012912ae2c282cc87c309c45e143ab87ee0f8210bc5650ada107429f4213879e2e0a0bbc4cf0955019e1d580668247018c0618029073d02962718504801f297c52c821314ba297c4c38255042e083c511800f14ad01660bb80a4801b016400681228a1f143c2c44bad838608d24c3c0cd130e288a52cc20714b1142610083408427084c52f405784e21424210802901850026004800b00ad2b0e1a58bac80cf033c0334987842e297a2fdcc69186212443c4456f8bf633fc288826f08422e941cf802f06a607e429f831f0add1c7e38e848d0e3d25e64c3848d12f117ee2108395150905860b085fa9317262c4be4a69909612344214a6594ca08f411c8a6894cb299411d8ac299ff33fc1a7842115091f5e2468883091a041c3eb4af995f21e4a680cc6b059d1cb609884848e271cb438981070e4d33fe288826f0842332c2b7853f06a62a121c9c4b90361031e063839299fb011408f4cfb809a047a0cfc19f09b12be657c874c99f3037c6584cf783322cba53dc1f5052e2cc2357c1c905b22e5a041c21f010e02040428083011629ec53683c902a21aba67ac37b194d33ce254862c97a30ddc5a14a45843e14ba513c30f16dd0dce5e88373194d28965138a45144a08e45144a45847608f45224cf1816602c4081832099d3021c042853e94870bcc6744a27944e290c11f8a46894f00bc01682a6871f0dec1c78b94894300b423382c3894e0b0c2504cef810a021c2f94ced897a1632675c1f50a4d33a617d810299cf060c1674b89999a1e6a2e7cb6f0b4a0d445e483110626173a4d1c9a3020e1f8a1fcc3f9171100de067803699cb067c25b84d8828b051410b814699c713140d84cdf891e))) (q (q (ReplayFast.packedGroup 6 0x32d458d84130452053c04b812d01660c9c0b1c5d30e1d053e09685910b4a0c745d880e18a7e2c242b440db855a2cbc45f409785be0eea028c2fd05f6025c08d80b701ae135c37984d9176e257c0ca80b1017e04c40c1872d177e122465a82d508ca118c30b8205194207c40fa8031076e0144044816f1269035e25a82be816f0bf405b84b515f1033e0a88786816f0bec26c895f0262060c65a8b4a812f11640c38b991686045c0768c610d6205fc242403d8236061c08b403b85fa0bdc01d862f0cb21ad416386a7055900ee01d82df00790156016801d023d00f601e84b505ee1db201ec03d00760bec16f895e807b00ec17e82f7016e12dc0cf813109ae13642428cb5091225740ca818308ca118c16a81d9158a1c5c10281f103ea167401883b71776014201dc03b096e04c426c8cb519cd00ee17382fd05ee0bec4af84b518b200ec0c38b9914be045c63580ed193100ee17d82e712be12cc25a82f7029a056c09d82fd046e046c38b859d151a01ec01e8a3500aa00ec26f8ab316b2033c1da8c7101ae0384556800f155605ec12b803307ce2ac45c38529012e092455482270b46174204bcaab00aa08dc12882b104b22ad201dc05500f60bdc17e87170b3a046c26a8a9d032e058c3b18765001e123c0a78097049a093c06d8ab115522a945578345036600ec1aa403d85fa046c17b814d02b6167454680dd078200f4007816315390f061e084de81bb03745ac42e782760bf417b82fb19ca04b428382e706460eec1508cb50b9e12cc0ca80c303e6171c6324323802a007c02e83228b9f04b40a38cb9007e047a283c1a509be037c65c43bb8e1e2cc413683270dee1692173c12d030e2e641638b430dce2cb40b4cc610d02045c0b48c6a830331e4470413b827606040efcb9901fe0ab20c0c2fd05f604ec163888882ff12cc2834169868e331a09dc2f705f605a44a0814d12ea1f4c0a882fd10fe261426c86f309ae1dc4672815b02fe12240968b470276077c5468b6f166505fe17d8169130a135c37984d9176e1aec2098bbf12f905a64c28bb709b21bcc26b814d05fa0bdc17d87d50776046c0bf895f016202fc0c08183177e122465a8b1b0ebe0b9c224843d07322c540b442e78fa2054451982e7187e0b540fa8b7085cf0b9c54643bb85f60bdc17e814d130a1f5426c819507761f44247893f11be21ea1ddcce505f60bdc17e814d130a1f5456585cf025a14741dd43df8ab62e0a1ddc4d708920bec5db84d9086e1bcc17b82fd029a1f542e78655177e0f7c1dd8cc9162a120a1ddc3bb14c90f7e26b82fb176e136421b86f3177e0bf40a687d507be1f6c1ddc3bb02b11f6e26b8449086e0bf417b82fb02d1173e26b8449086e2edc379848916360e6458a81690b2216945d882710a7e15a20b4c4d9032a29944a387db02a205a424c88010b9d1f5644087d4930b12d4254814d05ee0bec4c24881958e22023e8c48f0fa126163ed894717a6261246fc15102d10ce658a8c2b090d09f6096806100c602e424383270b0e30d20fbc4870c2e09b42dd406d84fa08441284041825a0bdc17d8865008201b401e8c7903ee0b4c19c8b5e90cb02cc635898a827f0bec17b813f18b20bf44328339064e2d041368b31054233f451b825090cb04fc09682fd193631946308267023e33f451b801710ca09423dfc8530f7e041c46f4a4f90d227c63e6810712310c8e08f814883bf04b432a8b570b4a0c8a0ecc1d903be00c2114c391069e2c545918acb045214ec2ad8b7093172d24680496581660c9a3c3c787020e1d022cecaf70e6d0f9e1f3859c8f2f05443cb459d880a16724afc6f303561362283c5070819257622c848490fb164437bc3510dee2f22400c3c910f905fe37984d902fe2d620a6c2f7029a322c5be86ef895a118424244bf8dde2e620a6c2f705fa053451c84bf1002232424688b6900325744008ac713e1257624682ad12322fec34bc0ff00e512fe51c84bf0bd32be415644bf94721d320a6c2f705fa053451c8ba301fe0afe156874c829b0bec17b82fd029a17a423084a314722e6434b80ff057e12fa49ac2ad0f7912fe17e83ad855a21a215fc3ad09022e8c2308471009a0d246528c6b190e12fc51c8a4f14a213c45b082bf1931053617b893512ba28e40a689651746257a0a6c2f7126a257417d8a39029a2e8c4c5414d85ee28e449a895d05fa0534464848d174622da0a6c2f714720aac0e4814d05e2086c49a895d17462bec400848d0ff12bee5638afb02d60cc45b4c08904e6094249ac46105ee24d25afcb4104a12cb62c28c98857f30ec5f4825b057e121a1abc505014a0d5a57dc9f103321fe24afc48d12bd2bde38b81070ec529862568bc49473118425e89351471294e5a0856b05a529462308b99149e331c66b889717490eb65d18461198e121c07683ac949f11846528b9913071b9c452493596fa121246ccafd03f209bc5b148d7991612b45bb84da8ddf322c2568b788beb118425e8ced14721bbc5be848b0bea155c5f448d18a9633b2462c587175922f62628bb4916703e40ae48a58216044401846f781c62f52250c2e512690f461e884a08b63112c4c1440f80ba16c21fcc4cb0ded0ce6131833884a71074129426780c2099a0cec2dd0339061e22c86e082bf061c0af40db81b60fe212cc40904b106d620781b48cff) (ReplayFast.packedGroup 6 0x33020e1cc2515e906d618f8cca8367106466441b1937e27ba0cfc07900fe29ca0cbc49d083630aa02cc4cf00b102c6058818985ea0c9a0c0c48711c2161c0b9417b88be11da0b9cc3f193d05be2348467006105a651b8cfb0a09058e227858082b707c410c4059880a034402c8430829f060458d41418282123c2468834829b0b2c5064141908a20fa09fc3ff0dd20fea09dc4b10b21048e2548b0c81d3333c2c18b9481c32c341e483ea81bb2ce42ba40db88b211c466380db1911010609681628007000c02082ac81b70d1c63c40038082000c17e82f705f6036c06e80e110e621ac32b86590332123443884591732042c238849110da0da4452833102de21e40e18b6881c30bf40a6800301b6037407080e91172054424b84a910be30bc5c08399118503a600182fd01c2199c2be80dd08b22e640858471022203a40b4885e81d3199c2be88eb1185038606e814d05fa038407481230922223a091c45908e22e64332866306d2229445d889710b903a60a682fd01c2123445540e181b60bf417d8041165e0664070848d10fd038602080db165e066422c80dd08e22e6408882fb05fa197c32d80e1090e0d1c45281bf10aa31ac61b40e1825a215206ec0db0006053417e82fb00820bdc39b87410e8633dc39c40db80060bf43da862b0c52124424687150f5e1ecc5cc8b4306d2229422c87b9112e1eb2067ccc707722d0a029c55717050106067804105fa000c0298c2e81af22cc0ad81890e1d033e06b82fd0082014c067873e81af010417e8003019e03562468742819f1a5c17e80410006217c02980b9891a216a04bc51710c501b6635803109e21a02020c0ff1732000c17d804101fe01b4472877100e625b2036c2fb0082000c17e87d68083010407f8003029a0bf40368b990172041c04b878900e6243a04bc097019e0544039890c817303fc5cc806d017212343e180730e3902e600180ff173201b43e287f300e62aea05bc5570b1e15cc66c406d816e03fc0368b990006268c247804111de04b405c80c7832a0b7c0a340b9829a000c4f187f302a205ac044833100061fcc0a689e302a209cc155875905e102de07f8b99029a010424684910fbe26840a8809798320aac17882730392086c2ee825080db03fc0018b990bf501a6180854e80830bdc17e800301fe2e643df895b0082015e438807315ed010624687cf020e21ca001c2fd00060bdc17d804100a312d42c88bc90306178a020c3ad01fe2e6452740038082146c001403d896e1cb201dc12d1611000e00182fd025a0bec098895f01ae0bf4096812f007a2e6405b403789fe1622001c003006e1ac2001c2fb05ee0104028805713fa025c5b7800300760534034405180ae136417e805080d31e5c392405780d2010402b843b0892319c67282fb05ee0bf40308185029d015e672804109be015c144806d04de1602034cce500820bdc17d806900ae036c25a818500aa1b4202bc04105f6122424384b5030a015a034cce505fa0bdc17d8bc904fa053a001c04105fa0bdc17d80030d62122424384b7096a161c02b84d5018e01a416a83270172053c00184870b0e0bec17b8489096e12d4063806905aa0c9c138826316820534259804100ae110c19c84d5093e1ac417e811b01aa2a2c54c8a8115062a1c5498a89152a05cc0da40d580061ac405b40c7890e185c0fb832680d301040018489096e12cc24384b500ae113c144826703e6018403481fb0102094202bc58705ee0bec02a82d5040e185a02ac32704c62f92001c003006f03540208b43068e29aa001c04101b612d417e800315f2000c02a804101b612d425b82f705f6015c2c0803704e20c9a01bc0d500820154206858109be06940ca80e105ee053406d84b702b612d4031857100760bf411b8c65028200dc0bd80c304d627ec2368abd15c203a456d403795da2bac5208ae9006e2b6202bc2890081000e02a84df032a038417b814d0082036c25b815b096a0354031803b02760bf411b8003034a04fc2068a9100ae05ec13f4057950e2a5c03185710b022a2c01b8a2b02820ef402b82d2806f095406981eb006d000e17e82f705f606ac06e811b018a31c45158a81150e2a3c12e83030005015617b814d0082036c25b815b01aa018c17e82fb046e1354221844f076e112419c8b4316e2007402a8ab7029e01d405b8a95152228ac00783b307d2031a070c1f300db010406d84b5096e035417b82fb064e038426f820700d9038622784490245036e26b84850892118c5b840d588260c9204bc183064e12d41a881b112be1124633406d80820bf417d8617090a12dc2598185051214942c081230bce06945a18051816e035a020c05100822f1c0288041198e2d0c1a38b9902161b9c163818708b20bdc67282fb112e00c4059832703ea325a020c05119ca04b402084b50b2216941a88bc9063a1bcc5db8b9109122c6c566842107220382020c2fb05ee0144672827d012e03fc17e814d025a00ec06d81470a0e05240ca817b0776161c2c28cb5090e12cc0c280c300820d3c1a3888707f6294c06a806c81b70b7c028409785f60bdc0288ce5012e12d413e82fd029e025c17e814d007612d40ca80db126905fe3fc848f0fd905ee31c86eb0df2237c33a414f85be173c01282a10775025e17b814d00a2339409682fb09ae1bcc5db8b910912)) (q (ReplayFast.packedGroup 6 0x1c380425d800e2cf212cc0070bed095e0038cac84ab001c6574251800e31ca127c00718d9093600384448493001c635422b800e311a114c0070545089e0038bc08447001c14240c3800e030a110c007160500c60038030841b001c22f4207891a268c156405380b207ec0298ac718a62252102c20d0b01016602c89a500260bd444682e105ee20c20fdc2f5002507de083873a83d70d8c3ba405980b207ac0fb801280b307ac02c41f782aa17ec61788ef062e248a0f5c007096a16940f586b710f907ae25a85a5000e15040098beb03d61b5c43e41eb98360bdc40c417789622fbc3c784a4802728e4009416d8a961632066c0cd147d03ee07d84a482d70bec41440dd897a18b205bc5850532153c59486fe80a7314c3f3404999e62f4a009c049002626844a587df134e054459a830105dd004e024801300a602dc60040d388f6330205bcce30bf612343f18bd3095223bc3428c66811b04fc04a801d163902262748ca88027004c044804880a7004c02980488113014c246894e80a7110c1a8404980a601244d282f9111a0bec17088308093004c0298089016e0be402489b711f618b42548bd30fd50126024888f05f60b844194049811a0c3c3168a3f0952150424a85750aee0f14212827305f6289c069834107f60ffc024827681a70b742fd408d85f620640468856819b15042e140b791ba0c3c5b7895a8113014c47a862d096a016624689ba80a7004c02989ab12d2252c4d28059135213dc1ac8003011220c202cc0b7134d014e009805301a601644d889b712d626d40aa84f7111e0d6417e8833011309d410f8aff048614c42128089078a0ff202cc0590a1a26fa02cc0d30026014c02c80cd02aa03740b585a5185d05ae24685a50bf6248c3f1831d063e2f4c254880681bb05542a08575084a037426984f7187a14b20aac15309ed03762a08575084a0a5c5ad86bf09ed033647c80cd0a8203720a9c46d055903762c687c109522f4a066c4f706b2033202cc9c712de03742a0805881bb306c001883681a7014c009895112ae255427b8359040a033606e852c80a7014c246809280a7004c066805301a625c42ab815312d9034e0698153091a26f40fb81510fc5054e00385670676163c2c6831d063e12a42228495078a0e0c1fd40d38a82155c4e58c1b10720bf444a8ac70fcd014e02988f6819b254c2ab816c80a7014c1e281eb092902ee13481c5019a32f200fcb6b003e1bfa009c0130176146c4cc40bb817626c44d08c4d09ed02ee00980d3017618244d483c9134e1a1425484948177004c0a980bb134d054e30480d38026034c4e28b0d09521a144e140d3938602ee3428cc309520f1424a4059891a16944dd4013817607ec4c98949133a266c4c889970026259c02c81510fb9016624b84a90c5a23b2009c01301a6016429582f080b3034c24b80130d8a13e40e485c30a5e15d42bb882f0436088402c827304a202240b587dc81a7004c1e584f706ce0d7436386c502a6055406985410b4a12344ca40d38a5e15d42bb82230442034c2d7401389ee0d9c1ae86c70d8a14b42988499092a150c2a2822302a605541758227002609e42df857902ee0cba0fdc0bb03f626844a586cd135226ac36589a50792081c4b48531043e0bec4184207879213dc298852d06b60d9411182210a86081c582822782a605542d74207885a09e42bc41fb8176081c30489c5136207ec58242078c122542102c54102d907ee0a887e483ef125c0f5c4a9002905b62d2895a820b022c0b640cd9856065c5b640bb81762c542938cd509d2155c2898003153d02ee029852681530c5c60440638b1201860038b5c80bf001c2588a7510fa008a02ec5570455008e258858c80430d8c4b4401f89de32da00ac5570b19003e1b58470800f07dc17c86e7004230a400381f7050e180c2fc8023002a007c08b80a9012a1844344848d001e089c2be808b067e187c30740238042001c0fb82870bf900860fb82e5040a1b9c1144007820a001c01081f7017602a429182e50a4207ec22a4021800e081401085230c22123c305400783ee018402e80070392086412482db040d008600f80150045001e102801f002a001c0108023822e2e62010c20503ee018402e80150042008c15c821905f607a2011c1eb03ed001e1028015003e047c082842503ee018c030805d00be0924172820f004614943448a2f15462a8455380cd04aa001c2ba862080bf017c1918603044e1842082c2050209081e28e868e820b0414103851d0cd5081e082820705f607da103c1f7040e0b6c31d852305c21a32103c06100ba005401082190a4607a2082c6e703ee092410382f9020909260fb82e51851081e02f805d0292018c030805d0c1608642dc83a4840b0be40fb41fb83ee017c02e81a7029507de0fb81fb0a3a30a20fdc61d03ef07ec16f820503ee1a72102c57d0dce123434141fb849207ec373861083f7081c10281fa840f2c641034249891a0934124857c849b12342be824d03f7017402f814b03f60c045b7869c83f7065419681fa849b1234102857c8493102c5db422980be0c8a113cbb700be0aa4235848d0afa12d41918624840f017c02e814a840b017c03085bb00c632445cf84b518b107ee3608bb7096a15f4373848d0d7107de25a8bb683d70b9402e805f0291076629c853f04d6) (q (ReplayFast.packedGroup 6 0xb1c25d874f06ee12da2d7c7550eae1d7416384bb0e9e2dfc25b45a389ee24ca06ac0d50e7d167627086808b230dbc127457d8e321dc2082c7d9105a04144b94323898e0c8a2b9c85b12220b8440e4571802626b22b7cbf70e29158627b892c87c32e5467a83e1071d10b63908be30ee5096616e8258829f13840a74009813e00221e5c3cb0859155600989c8833f01ec0cf445d88ba312208ec02d0239143e05a86dc8a130b6c284450788c2335a004c09d0011074e2e281d2850b0bf414243b587660f7405f812107690e2e026838a88970d841af8782850b145c14244358b120d2c2378694850b146c1424327891e1e4a142c32705c629ec14284350895130628e816488971304142844a89831784193c2f90a1e0c9c14284c10a0e13ae28e80128983143c142829705ae07d4168868109d604bc26043278a3a0c9a260c6230981143e142893d0a3a059414284c5058e141e2478790898b12ec0b24285850a0a5c0fa82d716621312058c0b30161131614284c50a3a0be4193c2f5052e0b5c0fa82cd05a206345a88c71064e02cc283829705ae07d4168812f175608aa283c2d7172e32c410c42858a3a05942628285091e178448c42858a3a05942628285091e1d42142c4591732061c238810d1572189c501828489cf12443cf44c5898a133e3fd85a4898b147400984c505ae07d414b8b310975130611584c0898b0bd417c84c516de33c416c44c58a3a13142f0801312da123c248883f13d613dc1d78afe898b131428e85fb0b4a1504009872b0826170c3bf44c58a3a004c16384ba898311643408c0f057a13ac1a844bb8922333225bc39908b22ae45ce42578b1e131412b44ad88c212b45fc430986121642252c753091a1d42225c92b091a245a123c275048d02e605c885e886f10dc225849e82c30584390449f96de1c2c2d2444b88960e645b784b50b4a2d5c244449d918e123445a4499898e163224bc8c1091a22ba24ac9f5091a284a23dcbf513ed11ae4fd848d142d11a65fe88b088cf249c246891288bf0e6422c8ab9173111362568ac0888b206447d8bb911c510ee1d98ba288732e6452f8366886b143449e443186de0a641a8442d896e2b02210cb6f096a1b7c12b4413891e1e2a1c6c38d05a910365b185f30aba0f6a205c0f1023110162328ca287fb0c742aa858e875b0dbc1d643eb8f3a1e421f4c1e703ba00c21f3c43309b50f8627284e706a10eb62708381075906c624881b0867b0cf426d43cb88b200f21e2c4e318c104a616e830d02520b4a0a7c4e5029d0f062238435018506b605780bf03590c0e18f8302877b2cac63043bb8f3212343c543b78ade317a1daca0f08360eca0e2c1c50a790ece22d8cd6832704c40c943ad841a099a1d4c439089a030a1c8c31d01850b262c382c909150d4608a835086fb0df4239847106d6260a1bec45d041a260c1be847887070fec4f483fe86cf061c1c38b4283230b7c0c843658442016406140ef81de05721aec62d084628fa138c1a504e10d56097818085b312d416c4351821a00c219fc1a905b60a341a0433985423272183c30705b6296a177c1e3021d0b961cc8cc68447118c142420784e615e20fdc4e90d0105ae22184de82cb004c47e40698ab2156c061401f8a96007c2a7401383ee0bcc03481f7002605ac0fd89e70c5a0bec17c8223040e0b9425e888f02ca26d2172c62d097a20ca103c6a5129a081c3b04223802607dc31887e1040e1c6a0b5c1f702d607ec31684a917a6004c0fb82fb147e15044f387a9148a1fa20fdc06903f6088c42b82e11031088e17d81f682d701a40fb82f910da0b840b5406992a21b4c0fb801305f620dc3f2877d00d226c447a82078c5a0b7426084c304460962034c01302a22f3c03482ee826b0d6405dc0ff173901a603489c4803f02ec00f404982a22372009c01311f607dc17c801311321fac1728a3f05e6255c17d883b02ca273c2ab89ca8027004c0fb804905f20b9427b820706b20c3c51f82dd0a8215dc139847108f20d0409a861680930b940fb80130e3607ec27b8359174e1de402482f306710126024874e86730d14436432f94ee163a172c3390ef907ee17c81f7867e07ec0fb832f0026081c14e831708b230d46448cc702f2143c63c4207868a215a0fdc33f03f507de00981f705ca0cfc22c8206867f0bd4197c33f065e25bc00985e110f60d1622c87ba867f1dbc197c33f065e07dc009834508b21eec27b8359173a2e9c07f8113112221b467b888e868b11643dd87c10f5e13e408986ae867f0cbc19cc8f50da6004c15180da85b30b642c6432f83ee004c22c82e50e3613dc1ac8475174e03fc3b0877b19ee1de2192c1511609060e2c98183100d06ae05780bf03550c8e26280c2860712ec2c842eb898a1582173cc7d19962cda172cbdd1375097618e8b8c840f1eec39d41fb8026077c44941f7858e004a029c1f70e35004e00982f300a505ee146825c80b306a426f405380a6016428d89a680a7014c0fd8207185d001e003817a8303001c0c0416f800e05ba16cc00710f905ce00381728387001c0e1406d800e01b215fc00710c90ae600383a88523001c14842a3800e1bc2144c00714b10a1e0038960850b001c625427f800e28120c8c007032109f600382d884f3001c1c84277800e2b0a138c00707c1099e0038c7684c7) (ReplayFast.packedGroup 6 0x12fe25a895e82930adc03185cf097d0496092833903fa052225fc2ef052e2e5c0848923065604b40f88a9f097e0e9c043858b0c01131616884c1945a086225fc0610062096c29c853f0abe08ba0fdc1fb0509129607e84f3006216242378ca688bf2c5c10c443b96c2149a07ec36b04b6288a06bc0610d0102ce17782970656035c0f885bf0166160c08480fc88230be4491832b03e632545ec86ac856f0bd417c813d00a20ada1efc91309ee0d8c48242b787be147415b88ee87bf119c15bc5e10eae117c26242b391a204f2031c2b705ae04f416382d705f20b8c15b806309761302031c0970d222e6422c86e10566043403143778a96234400f858c856f0adc1bb82e3073f14942fd42b785f20b5c04b813d056e0dde16b82f9027a0b8c1bb875b012e12d42d280150a8223a460d882286ef0b5c17184a486930f5404b42b78a961692157c5570b490a6e2fd8299981a10ea132c4110a71003e22c800f06a22e62129c4e3038e0f72111cba50bce14e209ec13d05c61d720b3c2f9057a161c2c28299053608cc67481d900620f3c03581670522086457e8c8d03f1085e5d2839f005e17220f5c77703d61df20ebc2a506ed04f649b851b027a24da0e8c4f1016504f628e813d03ca0aba09ec2f907be04f404b41bd8702164209ec2fd05ea0abc271813d057a161c14c829b0bed04f615784e30446075c17e82f505f206f45c985f314ca14d41328a9f082e108c10c813d09b506f602682b7055e074411181d705fa0bd417c8349070a0fcc0de813d09bd06f627184bf042e14ec0de822d04322c5c26f421784a6085c0f781c6897f138c46c85dd0b890abe111852683a3088c0eb82fd05ea0be4157852719d20dec1c0836f049e0af40e883510ae612fc1fc43df85f2025c11185650a4d0f6615d8b9883a3044c09e81d08447145c11183d902c9088e1118b98856b13a41ef8bbd0a7d088e17c85f883af17f40eb822303ca149a111c2b503c6076c11145fd85f2025a201c59719f2100a06cc0d9052a039420145f9856e07ec04b40b380c202cc04283a68bef145c05288d904a2171402185dd990608620ebc1d7057a161c23988ee8ae7030405783cd052a06f410c41d78b46044c3ae41d199f2137a002c1d1000a075a2b2c1e501490f4e277823384660f4a29ac0ad015e15b2059c56500c214d405985728b9313bc1d8426584ca0a5227eccdf19c10f6624789188587278427e416f87b205bc1614251814a09440ec439f873e17245d280c103890ec66378538815702f4055829482cf02f4055822f02ce14ec0fc83b10431174e1ec83b28ba3157462045cf83fe0caa2e3c48d13ed171611783cc8b8708441e145bf99d205ca2b9c4ef074e2c7c2b643d387a614fa1b0c35f06c227421b3cb4306960d9a111c3c7044515860968c4e8a5b105422944b18b4a105c24f422389d22bcc1118030888b2e942e48b9287f3151c53243ef8a1608621eec0a504a217ca1e6c2170a7509ae135822e874f14ec29e808700c10e8e026840a86ef01341c440838daa1b2435286450c62020c36742a5805a007408c427b8dea09ec1d38a4c84f709ec1d18a48836326fc0d84249825a1bba0d8c1b1135505de13180fb84921a02011c303054a12c401180fb083a0f740bb802d02ad0a9618b813a843b1f640a8898081c3004c44d4097843a025c0708929091a24542488b6111f1025e070892906ee0a9404b83cd091a24521e6c1131736124447c409781c20a94494848d122a025c24880ff173623e2152c0e106ee24bc15289070c122454089845916fe11d2152c0e1120e24bc3048915068a134a10ec0e10d2624ea070c0e1043a0a942b085a301c20a942b085c2854b15cc10e83cd01c2000c1f785bf054a16945b7805f0a820c041fc852d088a0f2424788fe8b7f14542df45c3879a145449b45bf854a169402f85410a5a24141e4891e8b77145c49b45a39232123c47e45738a420f32137c26f0b1d0f361e680e10ac20a1449b456185ea01421e6c0e1043a0f341f7c2a501c20ddc0018bc905b202340ca867d0c7e0e8434d43cd800615cc1e685a500be15041fc852d0792240c42c82e110350f362d1893306c6242a152c7cd10d22b1c48c421d86ee178407081df058e21a2088ccf5071e2e54085811104c5038610e85c301c108761e680e1843a0384152421d81c223bc05c82ad0b76147448940e181c2295c070821d180a249210ec4910b8a2d8400940e1843a0384152c8ef0a2a119a070c21d06ee0a9408982fd17462e6c5ce835901c223b4248890081c303843e2881f12360f245f842a5843a0a941f7890109222e6c47643ef9746025c5cd8b9d06b203843e2891b07920fbc58240e18922038447842a581fe025e1568096843b08742e185bf043a0ddc0898ba3173a0d6427b82a50ac2146447a45c3850a119a10ec21d0b7323bc149c51d08cd08762dc85bf0b8a170c51d82a506b22e7407f82ad0f5a217c42c886703320a4c611821d06610a9627b8925120624c4152891c843b0c0410e45c590d2168c22c87488b8714940fb45bf892224942dbc5b7120116ee246846d09ee24922dcc8e710aa0b840018816879b17841bb41a5891a25ea046c16b088629845e281a5011a0f32010c35f004116be1718ba0896f0a442c0437786ee129430382d90eb90dde2d7875d0eae))))) (q (q (q (ReplayFast.packedGroup 6 0x1540658065148d015653680eb14cd00a62908253043208b4055802908fa178a019cb85006601942cf85a10b6a16a4047823f047603ac568400583aa001401a8a248053117c0a5401f800e0be400781e507c2148c09e80510bf5003e17a800705f2025c27185230aca088c677813d001e0b8c00f8c33164e00a429d8539045e063c0608cc880532c9c619855f0aba08bc2f98cc9031d007e0de8680801f001c17c809709c60794291856519de04f4007801f086211bc2c4401f809a138c6778c33164e0a1c128400f857a161c51c81d90ba2151a003c0070a360bd400f800f052e001c031808100520154013810480ab17845b08297017e0454086805519f2035c018822b03e202c202ac0bf021a0454048829700aa035e01780d680ab0a5c17c803103e20b3402a82d0817f11740934091852e0ff467181b514720ef458580c305220f041ff83fb0b2e02441b580310456056a014c0070102007c0078063017e03f42928029052e0be40b38b97024e058c0f1825b069610020b3c2a51402075c0c0827f17c2011408c4163852e049c12d8382824f2e5c1de822a81fb0a5c1fe8ce3036a28e4585852507060f04014c017005102fe00f800f00c60cac0f881f301fa02fc5cb8109013103f60078297003e020419581f103020bbc0038ce3036a2c2c2928b21005207cc1e083fa81af045408684a4816315fc10c4081801e0a5c00380b1010101560988054816314941b34081801e007c05880810392018c05f84f90f4102fe0ed82f912460cac09681f303fa31740a183bd013102de25a8c668163003c0318297010207fc59880070a4a06d417c84bf0bf50206040800f00c62e5c14b801f000e0be429283bd024a07c40f98099054a13cc47985fb02f2325423e82ce81330a5c17c82ef124604b40588c9502e60a1c0188353091502060038525002602042d284b50af6135a040c4fd09220d8427b401f8102007c00780630132078c0ed829705f216fc16882cd09de04bc058822a813307fc040c01f000e003c14b8063172e02fc04c80b7022a043407e806d010a020404383a70af60ffa05bc29705ea2e5c5008125016e049c2bd8a0101ae021c29981730746301a093c1f30a7614f42d68447087e09e410b813111c1035e1ff83fb008a14945904099801e018c5cb8297000e026408a84590d0213bc2388525070d026600780bf052e018c17a8b97003e001c17c8a01054a02dc09280d7024e058c2bd854d0b0607cc152838b140202dc04c80ff02ce0b3c5168131025e046400b827d0522039c2928a85032a0e940bf8959165e26e20b3c055192a0eda0b1c53d13b216b2093c8f3076214ec2a68cc881af3214283853301ad049614b82d116aa049206bcb5308c207cc2d680b3059e2df40988c8b07520a6a05fc00f00c62e5c00f8109017d00a60148087014e329c09f843f071101860308233006102fe177829705f2248c19580b103e201840b940b7953e2ca464084c105a502ce5ec8c950945007e003800f05ea0ff42a58bcb0a9e0c7c00f820507820dda00fc0071796018c00782f5052e2e5c00f80b3022a043406b40b38a9e0c7c2a5858d17960ff4500822f16d6106c061829102c60e7a00fcb970a960bd414b82ef02120e9c54f8b30801f0bd417c8097000e04f42a5800f040a078c0ed8bcb0566007c10682bb0b1e11dc65e8b1116d5007e00382f9012e007c007813d0a9608140598525088617ea059c3770279003e00f8007027a0be404b8bcb0a96018c17a80b7057a02cc08a810d074e018454f8539017e003c29283cf024e1264148400f953e152c292812705063204017800e824f160467c8218817f152c5e58115021a018429c83a705ea174c0b683d706a2130c11682910186160406f82188167025c2a5858f09320ddc2c689ff0642149460881d70805007e003813d05f2025c5e5854b00c6338c46884990b1a0bd4148801f0b02159c0c280b3042208ac15d8126816704f42a5858f05f2126419082690dfe160c67188d10b1a007c2b38bcb05222a144ff8219168a059a007ccb707b6164c05f8806800f0adc14b80b303f60adc059800700c60f640074105805213cc340400f88b211cc0868115052e0be417a868108e207441a684f303e2097c29383bf0431001e0c482b700c602cc14b82f9058e08740e481db03c60a14007818d14760ef417a8277000e07fc07f84f9059a10b41808104850b13e430d421d81660adc14b845905f20b1c031814903122e5c17a80ff022a043451c847106b20a1421d80d7065e0c0427b842d020b0cb44a1821d02090a1627b861a831b0a5c06b820d021a11ca0c4c5e101670adc14b806305f202cc0fa82d1050a0b340c684e90b1211fc28985570ab60622092c297059a0be45cb82f516a21312059c0b3024a1e920c0c3d109e632120bcc95f09b204c46734125856e0bbc059829700c60be4491832b025a049405881f1030205e4018425f8156097c5a884ab038d02ce2788063056e02cc17c8411016a0cac24f89af041232e2208c2b700c60a5c4bf82b700c60a5c2b082b7052e018c09282ef006205e45cb82871989049614b8109024a0af20a4c31d03e60b32059c2f5029202cc3d2427f804a0064079812f194609fc16782bf192902ce20882b70292018c0594411856e10440a4c14909e30adc17c878d0606) (ReplayFast.packedGroup 6 0x55c64540eb8092020c0758521014a138c62b829d190a0fe40d584df082e0992075c005010603ac17f40f585be00d463240eb8092010614e804081cf057c1c640838a46012404180e7061e28fc1ae80eb0a4203f400280f505ba331c077851118c903f62fd82dd17863192075c049144e039e024800501ce03ac07a40fb88b20dbc651838106de05da075c0eb01cd03be22c8c89198e31e41b7847081cf023c5fd80e70092069c16e82151971039e0738049000a03bc07ac517019503ce165821881df039c075c0eb0091029e16e80a681d7145c06d40e797f61484024808f01930b6c0d384df09b2105422980df0942032410c40e581e205a206cc4fb169e039429640d788b204b426440cb9732061c22c8a5f1946045a062c14304320b1421a40a7814e0862058c1a7025a051a053c2dd068204e45ed40838092138c04180a506de33bc1c080fa8107020c27180a50092148c28b82db044617ec0968cc50912118430b8197147a2e4a041c08309c602941c08cef00920dbc07d408385f6138c0528cef00921484291851705e6020c18780958276003a041cc3305b600d401b85c5014e0a0402182188093020c17d85210091022e4f882ac8093148c04588ef0116012448b848f11f5012604a808b0106168c02f804911fe123c476404981621a4c47887c1160a0bcc02440b1885231542ba408b8a42148c058808b1256124447d4099918e124444c408b8162148c04a80830196242449c87cb104a23ec490809901160f241d783ec8163148c05880c51215032e22d8ba3095e2e9c61382f30765031647e84290f9a209c05fcb67168502c629182c7016102ce44f8491111502c628b8927092223da055c8950922230a04ccbf107e20f242128b4f0f290256291809911de148c04a80830b760bcc2fa4095814a0dbc1c085bb08b2138c67786810386025204cc5170a461484052808301562c9c04c8c8b05e6235c65d8614813300140418523014a148428b80ab013230cc27182f3006d02660528b271866138c6288099001d02ae163844d06de138c1fc80ab17262c4465b84d68157105c21184d68107000c04140a7964e30cc0b78384812311940484099854e3212048cc5b0b11020e28b8521126e02440028097014a33bc041836d06fe08a417f4083810624dc04b809109c602941c08cef06de08a45ca8a39012b161c27181d9081a0f6c0608cc0812324dc048809719de0b6423340838a4623bc04b80a509c633bc1118b2700be003c28685a516de12d42e885410636122409982711365003e05284e318662c9c041855f001e08bc1ee4091812e138c340408f864e1e02041cb63172608bc0608546808b12d4258804509b902062ab8b6280eb2c0407a848480cf157c2ae80c280cb087c59d820b0a5d018e1888b8c80ab10f44ec40518a962f2c1e084b6809b030c191831f032501160d589fd0ad2060a01bc5c501820fe201ac1f103e61712014c5250025007e0fc8a0d04dd003e00e801b0abe157411783db0a7d001617e8004800f00c414380ed090900160038517000e079417c800505ae0a5c5cb82f5001e007c29183e1005200d42828ca70b061394019812503e602cc1678b7d01da098c0878c8b0bf500d6014800703ca007c00282d705ea2e5c026836d006a042416b812d06560afc0f88098806b001c27f800703ca001416b8b97003e0f84026811901e623ca014c00703ca007c1f08523001e001414b82d7172e0be40a480290a4214142ec80d9065e13140a6814e80672f840228987012a0fec0578b7a8053001c290800703ca001416b8b97001e007c014836d009a079416b8b9702120cac0f88031163e127c1b9402983ca0b5c5cb83e109fe0e8a00fc00f000e00140f282d705ea2e5c00f80330a42148c28285d90b06139401482ef0226042401881250cfe2c7c0538ca50412114c1d280828053001c0f2800505ae0bd400780330bb214142918521003e2e5c0148327139900a62728115021a0ed40144033800e079400282d7172e0a5c01981130a4601345b94033800e079400282d7172e00cc2918cb28067001c002829709fe1a0200fc00f000e079400282d7172e0a5c17a82f90292007c29085230a0a176419784e5063e04841ab803305de044c0848263163e19fc0538083052a114c2628209074900ce007800703ca001416b82f5003e2e5c14b81490a420cbc18f812106ae1764282852305f200cc0a782cb098a0a5458b80e5051617ea019c4e5022a0434014c3510cfe2c7c053808300ea114c13d401f800a001c0f282d7172e0a5c026834b003e044c610401f800a0a5c00381e505ae2e5c026801f0232009416c878c803f11bc01b400f800e079400282d7172e0a5c17a8cef0aca138c00783e1009a102c078897f00c1003e14b81e505ae2e5c2b2852309c610d2002c2f5000e0be404b8cef0aca003c1b6837f049e07941f084e30a46088c09e82a9003e0b8c2d7810900c20f542c485d101de01440028071026e08242448253098e08b40614005812e0dfc6778061035e0f942718523044614a427a802915fa07bc1018b630be60fcc1fb8005168e04ac0738a5c800b12240a58289018a01540028a79006628940a04005800a16f42e0859b0b9a16ac2d08ba9006a08f401c808e806b29fc5148a7d006a019a02acaf1000a16f42cd85b50b42)) (q (ReplayFast.packedGroup 6 0x8602b83450041015e01080b30176017c15684f701fe0d8c0558057019e024c0518acf01c20c9407f80730f0d0386039871e8127132c011809307922f9c58640cf81fe01cc391405f8176008406784f706c60d7c1ad8345008201140fb80b3055a03fc27c81cb039e08dc294805714c60384080805f0a3a028e039878c80bf132c02f8493012617940a885a70b320bc4051822481c314743fb4057855a03fc02b40bb804202ec05940d989d2099a05dc4f7055a0d6407f847901fe13dc055807315f100860228041004202ec05f80d909ee0d641af81f7058e14745d387b9118622ec5ce80ff19ed036627b835f03ee147443b40d781fe01cc38940cf80820bfa05fc4f70156147407540bb89ee0d7c46a851d01c10086010804109ee0d641af80bf01760ab205fc0bf10f5008602080b309ee0d8c010887f055a03fc039857c817f147444240b3817e02cc00288591202123427b82ad026a23fa05fc04509ee0d7c0b2836306b202fc15680ff0a3a2e7448940bf800a147443140b389ee0d645a180b3008202fc0208097055e022a05fc005012e0abc43440b382260f7a053c0b3091a0b9444e4041819e03640318045017e146c06b804103ea0c3c51f835d0252029c2a08273051a15dc38380c28083033c06c8045017e010428e80f5802603ce248892481af011402080cf01ae03660208045017e033c07a80d9021a011451f854101e50436147852504b2004c24886fc81eb010402280bf019e036451f854117be149407940d9808a24b405fc0cf0082011405f80d905b607d41878c6501ad036602280cf017e14740098491008216dc00940d7897613aa05fc2fb019e036406b80f5017e043409582e10c5a191c092412b947e150427c81cd1846213a086c0bf05c2208a05fc0d7019e03d406c8005017e18b451f8541021a1984092c41f025a1284191410d9846234a05fc005008203d406c88a3000a203400284690f72234c21580be81af036406780d7147e150407a878518461e8a07ac04101ea0b8442440f58082001446140d781ae0b8439840d9819e0104022828f01ea149417980130922123c06c82590c9a18cc36d86ab14de1bb45eb86e281eb001402080d90a4a032c2fd40d9819e011406c84910051036606b804105c2207a06bc00510c5033e0208045019e036450a84910f42155402289df142a149450e842b040e24cc0ce810d01e9033e02080cf01ae276c248851d133d035e17d80cf0a3a0104067812501b20014022812b0266124406b4133909627040e6817082572324248889a824b139c28e8780819f0bec093812509221e9406c812b019e24da095c2c3039a20f2093c00511a904960208a1681af05940fa830702520a6406b40f5974e035a06cc0d90082011423d40d985f603d400280d8821f147423440d9916e182445440c994621cfa048c44b03d501060488041021e069c30980d90191048619c811e821f043c04882db05f20484003cb430796061c5cc8369022e00ac01280ed000e0afc25983648243043c17c80450871043e0488a27021e14743d2410f812202c6513808e80d733ac10c404181220be428d81210a4a010429281a705b602c465c810f00d6047a090c2f9008a04842928438824302445138525011d02460488b9901fe0b1c156800510d103161f887bc8123011404880c50d4224ca062c0450122031417d86a101eb0b841568843020e1eaa062c2fb000a031435088ce818b1a8406288148123001402280910232001407a82e1000a0ab417d871281eb132c269874d00be024c62880f50f5a0c9442c41198d160ab43a2409181220abc08c80050bd104660028091022b0abc3a64113858e24da048c2fb126e044c02285270d4212d45b78c5106220c4c081822109ba09541cb84cd02b2024409941138a360bec49b81130af6154c25a8b6f18a233c412a84da8227169449b40ab89ea02aa087c02d080904361dc8cc6821300142f54105889210da07ec0c10a1d03ee0d1834081eb21c443a860910dd03ce5088a1918462772077c805158e27da075c8a306c622c2062c2e110d102ae1b1835f0ae10256253825a81070b1c306404997ae116c5d388970759011628b800e808709d4156833101fe06540a2400f8086003c0248523058e0014077860d01f62e7407f82ad0155010e0078049000a010c5cd80ff055a2352021c00501de032a020c0db0195003e0018043001e020c0028049012a1e340208c570089025604a80430f19025600780050086012428f872b0efe01045b78c5706022cec3b54043818a010c0078083000a012428f809501d611a407989f913aa27b461c884081e7123456387fe81d706944c440c58086003c04180050092148404a812d185e06c44b68141055a0e8407f80c6812b127c25a88bd1701010e00280419012235401bcac713f5003e29180370bf6020c0248005001e010418b82fe8083148c0078037014a138c04180490446148409680410b0e0a742458cbd0be22d8a020c12d05be30dc642820304120fe40d680c4801f148c0208049014a138c11182df18ca1c3c14e82c9097a003a020c4e30092148402080f4806f148c0418005006e0bfc2908049062a0c5c14e80a51866138c1118cef190a05cc1fc8043015e12cc14a8489058203ca01bc4e3014a14840758095164e30cc2e28037017a) (q (ReplayFast.packedGroup 6 0x13e4466406180ba01142818b4280bf0dbc1f4405d91b6017416388c680bb132c5b0809880af0174302805700be15443a3405f87fa160402f858e80af015c02ec0510a421d1202bc0570e86124402cc0d516c21cea02bc60506060e4c14840538e72014c39b403180620e8202ac08101a60222029c2e90652013201cc039000620fa01cc005115a0b844f5851713d900d613a821f0aee09042bc85430a8a0e84298824305e200e4405403189a215e2017c2570b19009e012802b06a900760be8acf0bf5006e0968092802f014c3bb400f9106231c13a8810800f0bec2918017078a003c6778017078a001c00d802f02ee17ea00bc4e319de0b6c1798521083e022c03685170b89003e1798cef0062148c28b800f07d20f142718cef000e0014179802f003a118c17d82510a060ae423b85fa800f00d419a8017004e00d4185830f05b60bcc003805500ae138c291851705f60f340538bbd0149015e17d8027006a0c3418580570186016427481f500d1016601a830b061a009c02a80b900af015416d8027006a0c34185830f05e606a426f80af000a093411080df00d62c9402b85ed1992042202bc019003a055c64580ab13b20ad202ac2fb004e0bcc01a830d0616028c2278058804f03ac00bc03506160c3c00282f305f601546778027002e07a405a8087010a07145b28a9b004101560d382fb006a0c34185830f05b60bcc02a805709be071420b80c300e2113c29a82b507dd015e19a803480ab04b401a830d034e0c2c26f84a104f100d619f82db01da03ac0708035034201545ed8617090e07cc20c80c280ab0b6c1798b7d191600d40d080ed01d603840038a27067e01740f9897700ae2c4c241834f00aa023a02bc12f01da0b6c01a81a105e60cfc17d80eb01c201740f982cd053e2df464584d7090202c4077806100de015a077ccbf0b860082058c2db01da001c058405d851209e426b403585b60bec07680eb00ba0384513833f06820a0401a813104f2030c20d833c806b0b6c1798bdb193619bc01a40ed85b604b40d38509029503ae002802705b60bec677801703d2001c19d802081c30bec17980e10b0e16140ec40e185b60bec02e833f05e60b3c166813103ea07cc54f85f3017302e429340db837203da06bc38f001d033e015801903d1032e20084508177331c1ca89828173337406140a589c602ec05240a785e6289c27183c5014e00d41e9803114ca02e41f4829f0bb2071c0bd8219059a0fcc20784de817f0444022403187a600c41f4837f014902ee61985c481730c3409882d280bb146c29282f3042e0a3c02e833f068209f4051858103e6135463140b394be1172055c56d038a0f6c01784ef0b89028e061827d15a60712034c0691889001e00280071732061c0518116814f02bc1e78433027d001e00380ca81470a840768b06812730bc59f84688097012c0f4408b883e0c3c1ae8ccb02f603ec061407586fa0082036c29f12fd019e5b080da80bf0c7c1e0405d834214da02bc375078500f60fa812d18ca32445848485007a12d44b2819080a3001402882e100ae019c02e82f7158e0b841a2881c80bb017c04b87a700ba1f22033c07500ae017c028806d012e0d1415681070f7e24340a882f100ce244a03ac05f00ae0d24011406d855a13dc07f846d06b211e43e1405180a2017c02b809700462154433806d10a601d4406805d10c501d63d683a1183606642a085a510bd01b63d683d510ba054443182f100cf086c66a405790d20d1404540518006008c02f809700ae0bfc2a5854f19c6126418c805080af015c434405f800a0bec602806700be0b84149814080cf02e402fc2f30206017c17082d9104d017e08182d910d1015e17088268083012c2f781168047310c010c005008a008401188a10fe20ab407f81071732274a011c0050046077c02b8041012e008c010804500be2304465874509220b94449405f858e233a02bc02303be015c01180670042011446086690e8a124402f889280cf0084022886080af008c16381df008a0084467402380ae008c02080970042011424b82ad092a1a2c07780a3158e13f44f9817d073227940918b8080af008c02080970042011402b8067158e01d404989f480cf010404b8021008a200c049880480af1edc33488af091e01d4449874516de169408280fd00ad008e022802100ce008c0368497055a03fc03984fc8147008402287fd091a1fd2036c023008a00840364023808a008403380a3014e01d42d284b5055e157463385b10e0a008a053c6350fea201424784b5004616c43f240a38f8e01d4157892c80eb27dc56388ce80db17544884067808a008408c405f998e11640398379072a042c036405784e20a2a026c00305fd008e18180670b1a163c25c839080430014010804d004602cc1a2889f1146029c39e404d8042008c1a282c71151008e0028023004202cc27b8057009a0ab407f81070f06274424880731321013644e848d113d008e059802100be008c02682ad01fe041c3c189d70db20c0c4ea8cab1412097403880c2809b015c27b40238cc2227445486790606008c445873d16de169425a80fd00ea09c42d8831d0099017e01084f700ae017c156810713ae0abc4ea405f91520abc45140578f62054c3f74021800a13dc1ac8b43017e02cc170802109ee02ac17b80d70559) (ReplayFast.packedGroup 6 0x4b40d88141008625b200cc00d004614345b785a518ae0c042a08029003215dc5dc82ab04720bb44a24011800a003401180110a1a2dbc1808029004a26345dc884c805300144098bb91109009617080198c9e0b62008c01108d2055403c400d80460064032800d061e332c027400d85f6003400ecbfb08d629a428a80730b8e016a00cc00d0bf6001429180d507760b8417d872e801b0b6c513801d0f4a023c2568327001a0e6417980530e4a0544002811b15f20064546401d834e0b740968a5519720e6c01f8029003a137c10082f901be0674012811e80530cac090402380721484011802900fa286a014c0390052146466184e90a920f1c01b808f025a019c03f806f08862f140b5805f00e101fe12483c70a9213a46618cc517222c541ce844302d601c65a68c8f044d019e231834f198900de22c8b99030e0364151811c804701c428c807100fe00e42908a1b000a2354404802300ce00da03fc0390a321e92038c03900e2146c03e4071807200a42908555091e27dc3d0800317322d0c663808d00e101f600288d505c2000c4284039805214841c98c530a4a12d416380b700262f14209809109ed00a60148039000601f401381c900fe1244007c0050556003a03fc02900fa01fc014803900fa021601381c90a2a0014040c2ab113501fe28f89cc80fb000c02d849100f614644288073143501ee2aa80731079016e50a8073109500e65fd851908d500a6290805b00f600e4247802880f7148424684910a4a15c203cc01100e6210200dc01b01a9016e290800508b2000c024805b092201de009806d96c2008202dc521180a146c508404f86ba28fc18782dd025a0dc417d8c65193612841358bc314ba14fa025c64d00e61bf2024c1bb009e012c23a4033800a148c43d40018002066a016c0010b6500ae2178426803b09b41308340801b000c0e0800d000a007400987e1158e268415581c9008a02fc5ca837b071e02cc2718032803b148c00e851d140d0076170851d108d0036002888f0a3a22ea005cac900890026453889a8003177c28b800b00021c2417080868003002c00485df00020abc03986fb091a1244372861905ca004a005c0090bbe00040018653055e192c24684910c9217fc172864280130024045808105ee2e3c31e4009810a1a62000c6370002001426982e100061942000c0010112177a000c0810652025c2ef80770012000414e80a90016148c30c400b8bf616745ef4009959e05f400e804917bd00060408329012e177c00081f5005a002c04f807b00fe01e403e8a6d15ca2b5c1d58b2307ea07b45708ae315ce0d0c2e5400181020ca404b856b0002002405e831d01cd00260af856b046a23140158c7d05a900062b5805b0bbe002411884ed00022c8c1588512800308dc0058001013e01ec03f8ad515ba074c0f6400981020ca404b85df0136028404e809f00f601fc060831d0ac616540368add00122afc006848115dd016e0408329012e177c02d81b70ad631fc2ed8a7118f6092c05e80c101ce067c036cb2316f6144a00cc15f003201b202dc07b00fa00b41078ade805b177c175815f05ce03e4203802d08ca0e6402d407780ee0b62042c51b0bbd0206042808100f601fc53180990d0e1a7c33b80930611026653185df01020c1c040808500f601fc35986a90c5a024e254849a810b177c0498081010a01445c5808881270214045c07b00fa0bc433b40898a2e1c22042c081010a177c1838a630d65021606e80818102000c32082e10d7a19ec042829d0d860c5c2ef8b6f0b3a148c4b64087800a19ca042c07b00fa0bc43514081800a1972039c2e109ee0d645a18005021e30ba038c347181501be23081b3196e1222036c18b09110186002806080d702cc019404f809e0422029c00500a601ac3b482e100061ca2035c00500a601ac5f6804480d71dac52b85150ec6123c00bc00500a61e0400982ab055a072400b802781d2011200cc019004d01a616f806c80cb0b74505405f8ab2084a026c003001f230c28b88c100a2003c28d804c801f232428d805f001e220c60e85570b1d0136463881100ca220c464804d015215bc1d04065860e013200ac55714960052026c8c91022134c032804c80bf230c66888c8809b017c026805112c50136291804c80bf017c07f876700e6013202fc005055a21ca026c95b009a1aac3b38a5708b201145cc84710216017a026c005009a00144b1887305c20bec415406385e628e202ccb950089015e002805380ae014c3a2852300c5015e02b80690a421d2a02bc74500a7014402b874d00b2014a02bc74700ae146c3a5405780de015c02884d3019a1d3202bc74d00ae0144668874680af01c4393873900ae1d2c035803184ea00c202bc74d00ae1cf427b835f0a4a1cea038c2fb05ee014a035c74300d604543a3406f85f61c9a02cc3170e8e2cd402c874a80d71d343a3806b0aa21fec3a5406b8b4a134c3a1849101aa1cec3368b61159e12a439e8b0d0e81016603587350e9a1d1c62b84bb00b101ae03480230e8901a603580690e7e123c291873a80d701140f0873d0e8610ac38a804503921c9c2ba82450a82086c5b18c1f0a56134a034c2c70e99018e52b80c880ab06a40d080631412030a012c025018500562ab806300aa0052030c0610a1a236a030c49d00bb017401081c900c2)))) (q (q (ReplayFast.packedGroup 5 0xcbc2b4858d0666086400f81bf161e17ea00ac00d0882004c0038063000a138400b80150031005e2808012802b2dd402c811101ae0dec03540078026001c1798013002e003400a84e31592016400cc913091e23da00bc01303ba004c006801707a633bc23283e8802f00341e98013002a138c0028589054e036c2918445080d003600682f3002e040c16c4017944e00360008013002e0114270800503920aac00640178026001402281dd05e6079c00b8103041a162415380f11731005e0098017008a072400282ab185d005e29180138002004c28e80168027004c00c801b003a289c25d401d80a203d4028800500360064031801d00420bec1078047019e0bcc0ae810300aa01040b0401d9486006450484208037006c02880130d4203ca00dc019061e28fc16e850b18c90066000801780a224b2008c005012a0f8a007c001126d0036000886280172fb402c4001801a00040058b4306b22e6407f82c7000a0ab427b88ce801b000400582c714ae2f44013800503920204000800b058e000c00682ab10290036000800b16860d6416380230556017445484290189002e00080030016003402d80270392003a006c00d001600040018491002201ec172873300e61e82008c00d00160214000400d8016000400184590e22214450b80730922286c4e687a5004e2e6c0dd80ba8017000c011800d0016004400c8017137a212429180731421005e011800d0002000c00b80110032001422c801b009201da00dc459112e0eb4238401780460004006800b0022000c381804b0a2a020a005c00d000a000400184590046124400880170a46002a008c30f19960194027400d800a00040018023001a295c291801100ba0134248802b00662bfc4074019892212ec3cd4011800200345f68026801b0014000800308b2012400680130922012c5c4806900e900360008003000a1164005c04900d900060018011003a0044000800d003227ec42882e1091e286c4e684e317da002a00cc025001b004400681270036015a000c0230022132c0068019004a28844c7870d13f6214450f8bb918360e8457f8ac70a8a05d420480d1000100961568011001a006c28b87a105c213dc236884280370b7c01e401980460184008800d00320014444867109a62ee460d83a115fe00d42a281750812034418285d7005900660088005102900460118011099e1432008c011000a00a4012801901aa00ec00d40258282009439740298022008c1f581b1004b04b45848b3e803300340398025055a00c407f8073001a2e240968019004b25b4291897880332e2406383a0802300140068023002200643c684690a46) (ReplayFast.packedGroup 3 0x233a005c00b0002003447e401380020142005c00b00020592005c001000a138c42b88fd0016004600085b900020034157869105b1003604b80078006004c006800700220d741878a3f0a42289c29182db178625dc6328ccf0bf50046179800d0206004421084b516de0cdc1f340118026148c00a8013001a018c1798007002e02bc0088018802f0054009800d05e6040c0318007005e148c00b801988ae23ba00bc41d0021005600982f30206148400a802f082e148c22a4015802a018c00982f3000e02bc008800d088214840f3850301950056009800d000e005452b800501ca037c071828d088202bc05685210a2e)) (q (ReplayFast.packedGroup 2 0x40074009802624ca002c011000a00542918008802b004400980148033149400c401b96c20032007c0050022003c499815510d1005e02888e6801b2d0c00b85030017005c00684e300b2002c247800f80222462006c00d002e145c00740198a42005e0288017000a077c43040178016123c4884015800a) (q (ReplayFast.packedGroup 1 0x6a001c0010042072400180070026005c3e389311042091c48140098a460032003c001000a0034291800700110016000800f000a2fb4291800a801f) (ReplayFast.packedGroup 0 0x10032000c00080090009000e00280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17870 : (runProg 6 (evenMask 217) (s17870,get4 s17870 0) p17870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h60 h61 h64 h78 h84 h94 h107 h108 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u60 Z3071 60)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have u59 := (R (R (R u60 (R (R (R Z3093 u28 28) u52 52) u58 58) 60) u64 64) u188 188)
  have u44 := (R (R (R u60 (R (R (R Z3097 u28 28) u52 52) u58 58) 60) u64 64) u188 188)
  have u49 := (R u59 (R u57 Z2939 57) 59)
  have u41 := (R u59 (R u57 Z2940 57) 59)
  have u25 := (R u59 (R u57 Z2941 57) 59)
  have u123 := (R u59 Z3018 59)
  have u63 := (R u60 (R u59 (R u57 Z3019 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3020 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3022 57) 59) 60)
  have good : Claims4 f s17870 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5041 u63 63) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1002 84),Z5819,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z1975 u110 110) u118 118),(R Z3984 u12 12)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5344,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1213 84),Z7037,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u107 Z2233 107),(R Z4328 u27 27)⟩,⟨⟨Z446,(R Z5457 u27 27),Z446,Z446⟩,Z1553,(R u116 Z2590 116),(R Z4655 u51 51)⟩,⟨⟨(R u71 Z736 71),Z5626,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1758,(R (R Z2928 u118 118) u128 128),(R (R Z4848 u12 12) u63 63)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5216 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z5867 u51 51) u63 63),Z1038,Z1038⟩,(R u71 Z2022 71),(R Z4038 u12 12)⟩,⟨⟨(R u7 Z310 7),Z5367,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),Z7082,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4368 u27 27) u63 63)⟩,⟨⟨(R Z492 u78 78),(R Z5485 u27 27),(R Z492 u78 78),(R Z492 u78 78)⟩,Z1600,(R u116 (R u84 Z2705 84) 116),(R (R Z4745 u12 12) u78 78)⟩,⟨⟨Z794,Z5664,Z794,Z794⟩,Z1818,Z3352,(R (R Z4893 u12 12) u63 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5272 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6770,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2069,Z4203⟩,⟨⟨(R u71 Z332 71),Z5397,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,Z7203,Z1373,Z1373⟩,Z2441,(R Z4466 u63 63)⟩,⟨⟨Z589,Z5511,Z589,Z589⟩,(R Z1657 u128 128),Z2825,(R Z4791 u12 12)⟩,⟨⟨(R u65 Z853 65),(R Z5692 u63 63),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u116 Z1863 116),Z3491,(R (R Z4954 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5321 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z6894,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 (R u107 Z2121 107) 121),Z4272⟩,⟨⟨(R u71 Z368 71),(R Z5428 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1431 84),Z7335,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2535 121),Z4562⟩,⟨⟨Z653,Z5559,Z653,Z653⟩,Z1726,Z2868,(R Z4814 u12 12)⟩,⟨⟨(R u84 Z903 84),(R (R Z5746 u51 51) u63 63),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1922,Z3651,(R Z4994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5050 u51 51) u63 63) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5827 u63 63),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u7 Z1987 7),(R Z3996 u12 12)⟩,⟨⟨Z247,(R Z5351 u63 63),Z247,Z247⟩,⟨(R u84 Z1221 84),Z7056,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z4340 u27 27)⟩,⟨⟨Z469,(R Z5461 u27 27),Z469,Z469⟩,Z1583,(R u116 Z2645 116),(R Z4691 u63 63)⟩,⟨⟨(R u71 Z745 71),(R Z5633 u51 51),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1762,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z4861 u12 12)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5223,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,Z6720,Z1053,Z1053⟩,Z2042,(R Z4058 u78 78)⟩,⟨⟨(R u71 Z319 71),(R Z5372 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1288,(R Z7108 u28 28),Z1288,Z1288⟩,Z2401,Z4391⟩,⟨⟨Z525,(R Z5490 u27 27),Z525,Z525⟩,Z1606,Z2719,(R Z4770 u12 12)⟩,⟨⟨Z804,Z5668,Z804,Z804⟩,(R u44 Z1823 44),Z3373,(R Z4925 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5293 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1107 94),(R Z6840 u28 28),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2073,Z4215⟩,⟨⟨(R u7 Z336 7),(R Z5402 u63 63),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,Z7295,Z1381,Z1381⟩,Z2451,Z4472⟩,⟨⟨(R Z596 u108 108),Z5521,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u65 Z1692 65),Z2852,(R Z4795 u12 12)⟩,⟨⟨Z864,(R Z5697 u63 63),Z864,Z864⟩,Z1879,Z3505,(R (R (R Z4961 u27 27) u51 51) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5326 u27 27) u63 63),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1169 71),Z6906,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2128 121),Z4292⟩,⟨⟨(R u1 Z389 1),(R (R Z5438 u27 27) u51 51),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z7344,Z1447,Z1447⟩,(R u121 Z2544 121),(R Z4586 u63 63)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5588,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1740,Z2874,(R Z4820 u12 12)⟩,⟨⟨Z915,(R Z5767 u63 63),Z915,Z915⟩,Z1931,Z3756,(R Z4998 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5201,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5838 u51 51),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u71 Z2007 71),(R Z4010 u12 12)⟩,⟨⟨Z286,Z5356,Z286,Z286⟩,⟨(R u84 Z1227 84),Z7060,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u60 (R u44 Z2259 44) 60),(R (R Z4352 u27 27) u51 51)⟩,⟨⟨Z481,(R Z5467 u27 27),Z481,Z481⟩,Z1588,Z2658,(R (R Z4708 u51 51) u63 63)⟩,⟨⟨(R u71 Z751 71),Z5653,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1788 u51 51),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4865 u12 12)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1073,Z6735,Z1073,Z1073⟩,Z2052,(R Z4076 u78 78)⟩,⟨⟨(R u71 Z324 71),(R Z5377 u51 51),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7131 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2430,Z4412⟩,⟨⟨(R u107 Z538 107),(R Z5496 u27 27),(R u107 Z538 107),(R u107 Z538 107)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2744 u49 49) u54 54) u61 61) u181 181),(R (R Z4779 u12 12) u51 51)⟩,⟨⟨(R u1 Z814 1),Z5681,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1831,Z3385,(R Z4941 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5306 u51 51) u63 63),Z87,Z87⟩,⟨(R Z1125 u118 118),Z6858,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2077,Z4239⟩,⟨⟨(R u7 Z343 7),(R Z5408 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1391 u123 123),Z7309,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u44 Z2472 44),Z4486⟩,⟨⟨Z609,Z5526,Z609,Z609⟩,(R u65 Z1700 65),Z2856,(R (R Z4803 u12 12) u27 27)⟩,⟨⟨(R Z886 u20 20),Z5710,(R Z886 u20 20),(R Z886 u20 20)⟩,Z1902,Z3521,(R Z4979 u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5330,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1175 71),(R Z6922 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z4309 u63 63)⟩,⟨⟨(R u65 Z421 65),(R Z5446 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157),(R Z7502 u28 28),(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157)⟩,(R u121 Z2551 121),(R Z4632 u51 51)⟩,⟨⟨(R u7 Z707 7),(R Z5593 u51 51),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1749,Z2878,(R Z4828 u12 12)⟩,⟨⟨(R u84 Z945 84),(R Z5773 u63 63),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3866,(R Z5006 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5210 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R Z5854 u51 51),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2016 71),(R Z4027 u12 12)⟩,⟨⟨(R Z298 u78 78),Z5360,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1270 121),Z7067,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R (R Z2320 u41 41) u46 46) u61 61) u173 173),(R Z4359 u27 27)⟩,⟨⟨(R Z488 u78 78),(R (R Z5472 u27 27) u63 63),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1594,(R u116 Z2698 116),(R (R Z4738 u12 12) u78 78)⟩,⟨⟨Z774,(R Z5658 u51 51),Z774,Z774⟩,(R u107 Z1799 107),Z3319,(R Z4883 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5253 u51 51),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z6741,Z1077,Z1077⟩,Z2062,(R (R Z4120 u63 63) u78 78)⟩,⟨⟨(R u71 Z328 71),Z5390,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1326 94),Z7153,(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2435,Z4430⟩,⟨⟨Z577,(R Z5503 u27 27),Z577,Z577⟩,Z1640,(R (R Z2766 u118 118) u125 125),(R Z4786 u12 12)⟩,⟨⟨(R u65 Z845 65),(R Z5686 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u116 Z1847 116),Z3428,(R (R Z4947 u51 51) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5316 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z6888,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 (R u107 Z2112 107) 121),Z4260⟩,⟨⟨(R u71 Z363 71),(R Z5414 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1423,Z7323,Z1423,Z1423⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z4516⟩,⟨⟨(R Z647 u78 78),(R Z5531 u63 63),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1712,Z2863,(R (R Z4809 u12 12) u27 27)⟩,⟨⟨(R u84 Z891 84),Z5725,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1914,Z3613,(R Z4985 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5336,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,(R Z6949 u28 28),Z1202,Z1202⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4316 u27 27)⟩,⟨⟨(R u65 Z430 65),(R Z5450 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z7751 u28 28),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R (R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58) u178 178),(R Z4648 u63 63)⟩,⟨⟨(R u7 Z716 7),Z5611,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1753,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z4841 u12 12)⟩,⟨⟨Z969,(R Z5780 u51 51),Z969,Z969⟩,Z1963,(R (R Z3974 u12 12) u78 78),(R (R Z5020 u63 63) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5043 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5820,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R Z1976 u110 110) u118 118),(R Z3986 u12 12)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5345,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1215 84),Z7053,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z4330 u27 27)⟩,⟨⟨Z447,(R Z5458 u27 27),Z447,Z447⟩,Z1556,(R u116 Z2602 116),(R Z4656 u51 51)⟩,⟨⟨(R u71 Z739 71),(R Z5627 u51 51),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1759,(R u121 Z2961 121),(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5217 u27 27) u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z6713,Z1041,Z1041⟩,(R u71 Z2023 71),(R Z4040 u12 12)⟩,⟨⟨(R u7 Z312 7),(R Z5368 u51 51),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1279 121),Z7084,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2344 u110 110) u125 125),Z4371⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5487 u27 27) u63 63),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,Z1601,(R u116 (R u84 Z2708 84) 116),(R (R Z4747 u12 12) u78 78)⟩,⟨⟨Z801,Z5665,Z801,Z801⟩,Z1819,Z3353,(R (R Z4895 u12 12) u51 51)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5276 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6794,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2070,Z4207⟩,⟨⟨(R u71 Z333 71),(R Z5398 u51 51),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,Z7204,Z1375,Z1375⟩,Z2443,(R Z4467 u63 63)⟩,⟨⟨Z593,Z5515,Z593,Z593⟩,(R u1 Z1663 1),Z2828,(R Z4792 u12 12)⟩,⟨⟨(R u65 Z854 65),(R Z5693 u51 51),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1866 u108 108),Z3498,(R (R Z4956 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5322 u27 27) u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),Z6901,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u107 Z2123 107) 121),Z4282⟩,⟨⟨(R u71 Z369 71),(R Z5431 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1434 84),Z7336,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2538 121),Z4564⟩,⟨⟨Z654,Z5566,Z654,Z654⟩,Z1729,Z2869,(R Z4816 u12 12)⟩,⟨⟨(R u84 Z904 84),Z5761,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1923,Z3689,(R Z4995 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5051 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1007 84),(R Z5829 u51 51),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1990 7),(R Z4002 u12 12)⟩,⟨⟨Z267,Z5352,Z267,Z267⟩,⟨Z1224,Z7057,Z1224,Z1224⟩,(R (R u107 Z2241 107) u123 123),(R Z4344 u27 27)⟩,⟨⟨Z470,(R (R Z5463 u27 27) u63 63),Z470,Z470⟩,Z1584,(R u116 Z2646 116),(R Z4699 u51 51)⟩,⟨⟨(R u71 Z746 71),(R Z5637 u63 63),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1763,Z3257,(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,Z6732,Z1058,Z1058⟩,Z2044,(R Z4060 u78 78)⟩,⟨⟨(R u71 Z320 71),Z5374,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R Z7118 u28 28),(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2426 u43 43) u63 63),Z4396⟩,⟨⟨(R u107 Z526 107),(R Z5491 u27 27),(R u107 Z526 107),(R u107 Z526 107)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2735,(R Z4772 u12 12)⟩,⟨⟨(R Z805 u78 78),Z5669,(R Z805 u78 78),(R Z805 u78 78)⟩,Z1825,Z3375,(R (R Z4936 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5297 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z6841 u28 28),Z1108,Z1108⟩,Z2074,Z4227⟩,⟨⟨(R u7 Z337 7),(R Z5403 u51 51),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z7296,Z1384,Z1384⟩,Z2454,Z4473⟩,⟨⟨(R Z597 u108 108),Z5522,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u65 Z1694 65),Z2853,(R Z4796 u12 12)⟩,⟨⟨Z873,(R Z5699 u51 51),Z873,Z873⟩,Z1885,Z3506,(R (R Z4963 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5327,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1171 71),Z6918,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2136,(R Z4294 u51 51)⟩,⟨⟨(R u1 Z398 1),(R Z5440 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z7362,Z1461,Z1461⟩,(R u121 Z2547 121),(R Z4588 u63 63)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5590,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1743,Z2875,(R (R Z4821 u12 12) u51 51)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5768,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3823,(R Z4999 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5203 u51 51),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5839,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u71 Z2010 71),(R Z4020 u12 12)⟩,⟨⟨Z289,Z5357,Z289,Z289⟩,⟨Z1228,Z7061,Z1228,Z1228⟩,(R u44 (R (R Z2264 u12 12) u43 43) 44),(R Z4354 u27 27)⟩,⟨⟨Z482,(R (R Z5468 u27 27) u51 51),Z482,Z482⟩,Z1589,(R Z2665 u123 123),(R (R Z4734 u12 12) u78 78)⟩,⟨⟨Z754,Z5655,Z754,Z754⟩,(R (R Z1791 u43 43) u51 51),(R (R Z3261 u125 125) u128 128),(R (R Z4867 u12 12) u63 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5250,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,Z6737,Z1074,Z1074⟩,Z2058,(R Z4096 u78 78)⟩,⟨⟨(R u71 Z325 71),Z5378,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1317,(R Z7132 u28 28),Z1317,Z1317⟩,(R u107 Z2432 107),(R Z4419 u63 63)⟩,⟨⟨Z540,(R (R Z5498 u27 27) u63 63),Z540,Z540⟩,(R u94 Z1633 94),Z2757,(R (R Z4783 u12 12) u63 63)⟩,⟨⟨(R u1 Z817 1),(R Z5682 u51 51),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u44 Z1833 44),Z3388,(R Z4942 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5313 u27 27),Z88,Z88⟩,⟨(R u7 Z1132 7),Z6864,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2079,(R Z4251 u63 63)⟩,⟨⟨(R u7 Z344 7),(R Z5409 u51 51),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1392 u123 123),(R Z7310 u28 28),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4492⟩,⟨⟨Z615,(R Z5527 u51 51),Z615,Z615⟩,(R u65 Z1701 65),Z2859,(R (R Z4806 u12 12) u27 27)⟩,⟨⟨(R Z887 u20 20),Z5711,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1903,Z3545,(R Z4981 u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5333,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1182,Z6926,Z1182,Z1182⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z4311 u63 63)⟩,⟨⟨(R u65 Z422 65),(R Z5447 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z7741 u28 28),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2556,Z4638⟩,⟨⟨(R u7 Z710 7),Z5602,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1750,Z2888,(R Z4832 u12 12)⟩,⟨⟨(R u84 Z948 84),(R Z5774 u51 51),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1951,Z3868,(R Z5014 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5211 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5856 u51 51) u63 63),Z1023,Z1023⟩,(R u71 Z2018 71),(R Z4028 u12 12)⟩,⟨⟨(R u7 Z302 7),(R Z5362 u63 63),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1271 121),Z7070,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2321 u41 41) u61 61) u173 173),(R Z4360 u27 27)⟩,⟨⟨(R Z489 u78 78),(R Z5481 u27 27),(R Z489 u78 78),(R Z489 u78 78)⟩,Z1595,(R u116 (R u84 Z2699 84) 116),(R (R Z4739 u12 12) u78 78)⟩,⟨⟨(R Z780 u12 12),Z5659,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u107 Z1805 107),Z3323,(R (R Z4884 u12 12) u51 51)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5255,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z6742,Z1079,Z1079⟩,Z2064,(R Z4194 u27 27)⟩,⟨⟨(R u71 Z329 71),(R Z5392 u51 51),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1331 94),Z7155,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2437,Z4432⟩,⟨⟨Z578,(R (R Z5505 u27 27) u63 63),Z578,Z578⟩,(R u94 Z1644 94),(R (R Z2767 u118 118) u125 125),(R Z4787 u12 12)⟩,⟨⟨(R u65 Z847 65),Z5687,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u116 Z1850 116),Z3469,(R Z4948 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5317 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z6889,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2115 121),Z4262⟩,⟨⟨(R u71 Z364 71),(R Z5416 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1425 84),Z7324,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2504 u110 110) u128 128),Z4528⟩,⟨⟨(R Z649 u78 78),Z5544,(R Z649 u78 78),(R Z649 u78 78)⟩,Z1718,Z2864,(R (R Z4810 u12 12) u27 27)⟩,⟨⟨(R u84 Z892 84),(R Z5737 u63 63),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1919,Z3642,(R (R Z4990 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5340,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),Z6976,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u107 Z2226 107),(R Z4319 u27 27)⟩,⟨⟨(R u65 Z431 65),(R Z5451 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7798,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R (R (R (R Z2585 u49 49) u54 54) u58 58) u178 178),Z4651⟩,⟨⟨(R u7 Z719 7),(R Z5612 u51 51),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1755,(R u116 Z2910 116),(R Z4842 u12 12)⟩,⟨⟨(R u84 Z998 84),(R (R Z5782 u51 51) u63 63),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z1971 u110 110) u118 118),(R (R Z3976 u12 12) u78 78),(R (R Z5031 u51 51) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5046 u63 63) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),(R Z5822 u63 63),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1981 7),(R Z3988 u12 12)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5347 u51 51),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,Z7054,Z1217,Z1217⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z4332 u27 27)⟩,⟨⟨Z458,(R (R Z5459 u27 27) u51 51),Z458,Z458⟩,(R (R Z1579 u27 27) u63 63),(R (R Z2611 u118 118) u122 122),(R Z4676 u51 51)⟩,⟨⟨(R u71 Z740 71),(R Z5631 u63 63),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1760,(R u121 Z2962 121),(R (R Z4854 u12 12) u51 51)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5219 u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z6717,Z1046,Z1046⟩,Z2030,(R (R Z4046 u12 12) u63 63)⟩,⟨⟨(R u7 Z317 7),Z5369,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z7085 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2345 u110 110) u125 125),Z4376⟩,⟨⟨Z522,(R Z5488 u27 27),Z522,Z522⟩,Z1602,(R u116 (R u84 Z2711 84) 116),(R (R (R Z4750 u12 12) u63 63) u78 78)⟩,⟨⟨Z802,Z5666,Z802,Z802⟩,(R u44 Z1820 44),Z3357,(R (R (R Z4897 u12 12) u51 51) u63 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5285,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6795,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2071,Z4208⟩,⟨⟨Z334,Z5399,Z334,Z334⟩,⟨Z1378,Z7227,Z1378,Z1378⟩,(R u107 Z2444 107),Z4469⟩,⟨⟨(R Z594 u108 108),(R Z5516 u51 51),(R Z594 u108 108),(R Z594 u108 108)⟩,(R u1 Z1666 1),Z2829,(R Z4793 u12 12)⟩,⟨⟨(R u65 Z856 65),Z5694,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1871,Z3500,(R (R Z4959 u27 27) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5323 u27 27),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1165 71),Z6903,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 (R u107 Z2125 107) 121),Z4284⟩,⟨⟨(R u71 Z370 71),(R Z5433 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1437 84),Z7337,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2541 121),Z4567⟩,⟨⟨Z657,(R Z5571 u63 63),Z657,Z657⟩,Z1731,Z2872,(R Z4818 u12 12)⟩,⟨⟨(R u84 Z905 84),Z5762,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1924,Z3726,(R Z4996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5193 u27 27),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5831 u51 51) u63 63),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u7 Z1992 7),(R Z4004 u12 12)⟩,⟨⟨Z269,Z5353,Z269,Z269⟩,⟨(R u84 Z1225 84),(R Z7058 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u60 (R u44 Z2254 44) 60),(R Z4346 u27 27)⟩,⟨⟨Z476,(R Z5465 u27 27),Z476,Z476⟩,Z1585,Z2651,(R (R Z4705 u51 51) u63 63)⟩,⟨⟨(R u71 Z748 71),(R Z5638 u51 51),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1764,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z4863 u12 12) u51 51)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5241,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1062,Z6733,Z1062,Z1062⟩,Z2046,(R (R Z4064 u27 27) u78 78)⟩,⟨⟨(R u71 Z321 71),Z5375,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R Z7128 u28 28),(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2428 107),(R Z4403 u51 51)⟩,⟨⟨(R u107 Z529 107),(R (R Z5494 u27 27) u51 51),(R u107 Z529 107),(R u107 Z529 107)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2740 u49 49) u54 54) u61 61) u181 181),(R Z4774 u12 12)⟩,⟨⟨(R Z808 u78 78),(R Z5671 u63 63),(R Z808 u78 78),(R Z808 u78 78)⟩,(R u44 Z1827 44),Z3382,(R (R Z4937 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5298 u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1110 94),(R Z6843 u28 28),(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2075,Z4228⟩,⟨⟨(R u7 Z340 7),Z5405,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1389 u123 123),(R Z7297 u28 28),(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u44 Z2459 44),Z4475⟩,⟨⟨Z599,Z5524,Z599,Z599⟩,(R u65 Z1695 65),Z2854,(R (R Z4798 u12 12) u63 63)⟩,⟨⟨Z882,(R (R Z5701 u51 51) u63 63),Z882,Z882⟩,Z1898,Z3517,(R (R (R Z4965 u27 27) u63 63) u78 78)⟩⟩,⟨⟨⟨Z182,Z5328,Z182,Z182⟩,⟨(R u71 Z1172 71),Z6920,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 Z2151 44),Z4298⟩,⟨⟨(R u65 Z415 65),(R Z5443 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157),Z7365,(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157)⟩,(R u121 Z2548 121),Z4624⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5591,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1744,Z2876,(R (R Z4825 u12 12) u63 63)⟩,⟨⟨(R (R Z940 u20 20) u51 51),(R Z5769 u51 51),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3825,(R (R Z5001 u63 63) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5207 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5842 u63 63),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u71 Z2012 71),(R Z4022 u12 12)⟩,⟨⟨(R Z294 u78 78),(R Z5358 u51 51),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1232,Z7062,Z1232,Z1232⟩,(R (R (R (R Z2316 u41 41) u46 46) u61 61) u173 173),(R Z4356 u27 27)⟩,⟨⟨Z486,(R Z5469 u27 27),Z486,Z486⟩,Z1590,(R u116 Z2695 116),(R (R Z4735 u12 12) u78 78)⟩,⟨⟨Z758,Z5656,Z758,Z758⟩,(R u107 Z1793 107),(R (R Z3263 u123 123) u125 125),(R Z4880 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5251,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z6738 u28 28),Z1075,Z1075⟩,Z2059,(R Z4100 u78 78)⟩,⟨⟨(R u71 Z326 71),Z5379,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1319 94),(R Z7136 u28 28),(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u107 Z2433 107),(R Z4420 u63 63)⟩,⟨⟨Z573,(R (R Z5500 u27 27) u51 51),Z573,Z573⟩,(R u94 Z1634 94),Z2758,(R (R Z4784 u12 12) u27 27)⟩,⟨⟨(R u1 Z823 1),Z5683,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u44 Z1836 44),Z3422,(R Z4945 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5314 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z6885,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2081,(R Z4256 u27 27)⟩,⟨⟨(R u71 Z361 71),(R (R Z5411 u51 51) u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1393 u123 123),Z7314,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2489,Z4500⟩,⟨⟨Z618,Z5528,Z618,Z618⟩,(R u65 Z1703 65),Z2860,(R (R Z4807 u12 12) u27 27)⟩,⟨⟨(R Z888 u20 20),(R Z5712 u51 51),(R Z888 u20 20),(R Z888 u20 20)⟩,Z1905,Z3547,(R Z4983 u78 78)⟩⟩,⟨⟨⟨Z189,Z5334,Z189,Z189⟩,⟨Z1197,Z6934,Z1197,Z1197⟩,(R (R Z2186 u108 108) u122 122),(R Z4312 u63 63)⟩,⟨⟨(R u65 Z424 65),(R Z5448 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7743 u28 28),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2560,Z4640⟩,⟨⟨(R u7 Z713 7),Z5609,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1751,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4838 u12 12)⟩,⟨⟨(R u84 Z952 84),Z5775,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1954,(R Z3914 u27 27),(R Z5015 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5212 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R Z5861 u63 63),Z1028,Z1028⟩,(R u71 Z2019 71),(R (R Z4030 u12 12) u51 51)⟩,⟨⟨(R u7 Z308 7),Z5363,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),(R Z7072 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2332,(R (R Z4366 u27 27) u63 63)⟩,⟨⟨Z490,(R Z5482 u27 27),Z490,Z490⟩,Z1597,(R u116 (R u84 Z2702 84) 116),(R (R Z4741 u12 12) u78 78)⟩,⟨⟨Z790,Z5660,Z790,Z790⟩,(R u107 Z1808 107),Z3326,(R Z4886 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5257 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z6743,Z1082,Z1082⟩,Z2067,(R Z4195 u27 27)⟩,⟨⟨(R u71 Z330 71),Z5393,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1338 u122 122),Z7180,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u107 Z2439 107),Z4447⟩,⟨⟨Z583,(R (R Z5507 u27 27) u63 63),Z583,Z583⟩,(R u94 Z1646 94),(R (R Z2769 u118 118) u125 125),(R Z4788 u12 12)⟩,⟨⟨(R u65 Z849 65),(R Z5688 u51 51),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u116 Z1854 116),Z3488,(R (R Z4951 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5319 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),Z6890,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2117 121),Z4263⟩,⟨⟨(R u71 Z365 71),(R Z5419 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1426,Z7326,Z1426,Z1426⟩,(R (R Z2505 u108 108) u128 128),Z4542⟩,⟨⟨(R Z650 u78 78),Z5548,(R Z650 u78 78),(R Z650 u78 78)⟩,Z1720,Z2865,(R (R (R Z4812 u12 12) u27 27) u63 63)⟩,⟨⟨(R u84 Z894 84),(R Z5738 u51 51),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1920,Z3645,(R Z4991 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5341,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1209 84),Z6985,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u107 Z2228 107),(R Z4320 u27 27)⟩,⟨⟨Z436,(R (R Z5453 u27 27) u63 63),Z436,Z436⟩,(R u126 (R u94 Z1544 94) 126),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4652⟩,⟨⟨(R u7 Z722 7),(R Z5616 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1756,(R u116 Z2911 116),(R Z4843 u12 12)⟩,⟨⟨(R u84 Z999 84),Z5817,(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1973 u118 118),(R Z3982 u12 12),(R Z5036 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5048 u51 51) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5823 u51 51),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u7 Z1984 7),(R (R Z3992 u12 12) u27 27)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5348,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1219 84),Z7055,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z4339 u27 27)⟩,⟨⟨Z459,(R Z5460 u27 27),Z459,Z459⟩,Z1580,(R u116 Z2642 116),Z4684⟩,⟨⟨(R u71 Z742 71),Z5632,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1761,(R u121 Z2963 121),(R Z4860 u12 12)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5221 u27 27) u63 63),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,Z6719,Z1047,Z1047⟩,Z2041,(R (R Z4048 u12 12) u63 63)⟩,⟨⟨(R u71 Z318 71),Z5370,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1282,Z7088,Z1282,Z1282⟩,(R (R Z2346 u110 110) u125 125),Z4384⟩,⟨⟨(R u107 Z523 107),(R (R Z5489 u27 27) u51 51),(R u107 Z523 107),(R u107 Z523 107)⟩,Z1603,(R (R u116 Z2713 116) u124 124),(R Z4768 u12 12)⟩,⟨⟨Z803,(R Z5667 u51 51),Z803,Z803⟩,Z1822,Z3372,(R (R Z4922 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5287 u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6818,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2072,Z4212⟩,⟨⟨(R u7 Z335 7),Z5400,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z7293,Z1379,Z1379⟩,(R u107 Z2446 107),Z4471⟩,⟨⟨(R Z595 u108 108),(R Z5520 u63 63),(R Z595 u108 108),(R Z595 u108 108)⟩,(R u65 Z1689 65),(R Z2848 u51 51),(R (R Z4794 u12 12) u51 51)⟩,⟨⟨Z859,Z5695,Z859,Z859⟩,Z1876,Z3503,(R (R Z4960 u27 27) u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5324 u27 27),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1167 71),Z6905,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2126 121),Z4288⟩,⟨⟨Z386,(R Z5437 u27 27),Z386,Z386⟩,⟨(R Z1443 u124 124),Z7338,(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u121 Z2542 121),Z4580⟩,⟨⟨Z663,Z5587,Z663,Z663⟩,Z1732,Z2873,(R Z4819 u12 12)⟩,⟨⟨(R u84 Z906 84),(R Z5763 u51 51),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1928,Z3754,(R (R Z4997 u51 51) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5196,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5832,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u7 Z1996 7),(R Z4006 u12 12)⟩,⟨⟨Z270,Z5355,Z270,Z270⟩,⟨(R u84 Z1226 84),Z7059,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u60 (R u44 Z2256 44) 60),(R (R Z4350 u27 27) u51 51)⟩,⟨⟨Z480,(R Z5466 u27 27),Z480,Z480⟩,Z1586,Z2655,(R (R Z4707 u51 51) u63 63)⟩,⟨⟨(R u71 Z749 71),(R (R Z5646 u51 51) u63 63),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1787 u43 43),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4864 u12 12)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z6734,Z1070,Z1070⟩,Z2047,(R Z4068 u78 78)⟩,⟨⟨(R u71 Z322 71),Z5376,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R Z7129 u28 28),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩,Z2429,Z4408⟩,⟨⟨(R u107 Z535 107),(R Z5495 u27 27),(R u107 Z535 107),(R u107 Z535 107)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R (R Z2741 u49 49) u54 54) u61 61) u181 181),(R Z4777 u12 12)⟩,⟨⟨Z811,Z5680,Z811,Z811⟩,(R u44 Z1829 44),Z3384,(R Z4940 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5304 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1119 94),Z6856,(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2076,(R Z4236 u51 51)⟩,⟨⟨(R u7 Z341 7),(R Z5407 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1390 u123 123),Z7308,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2463,Z4484⟩,⟨⟨Z606,Z5525,Z606,Z606⟩,(R u65 Z1698 65),Z2855,(R (R Z4801 u12 12) u27 27)⟩,⟨⟨Z884,Z5702,Z884,Z884⟩,Z1900,Z3519,(R Z4972 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5329,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1174 71),Z6921,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2171,Z4300⟩,⟨⟨(R u65 Z418 65),(R Z5444 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),Z7377,(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157)⟩,(R u121 Z2550 121),(R Z4631 u51 51)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5592,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1746,Z2877,(R Z4826 u12 12)⟩,⟨⟨(R u84 Z944 84),Z5771,(R u84 Z944 84),(R u84 Z944 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3854,(R Z5002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5209 u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5846 u51 51) u63 63),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u71 Z2013 71),(R Z4024 u12 12)⟩,⟨⟨(R Z295 u78 78),Z5359,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1265 121),Z7063,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R (R Z2318 u41 41) u46 46) u61 61) u173 173),(R Z4358 u27 27)⟩,⟨⟨(R Z487 u78 78),(R Z5470 u27 27),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1592,(R u116 (R u84 Z2696 84) 116),(R (R Z4737 u12 12) u78 78)⟩,⟨⟨Z772,Z5657,Z772,Z772⟩,(R u107 Z1796 107),Z3318,(R (R Z4882 u12 12) u63 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5252,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z6740,Z1076,Z1076⟩,Z2061,(R (R Z4103 u51 51) u78 78)⟩,⟨⟨(R u71 Z327 71),(R Z5381 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1320 94),Z7145,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u107 Z2434 107),Z4424⟩,⟨⟨Z574,(R (R (R Z5502 u27 27) u51 51) u63 63),Z574,Z574⟩,(R u94 Z1635 94),Z2761,(R Z4785 u12 12)⟩,⟨⟨(R u65 Z843 65),Z5684,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1845,Z3427,(R Z4946 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5315 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z6887,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2082,Z4258⟩,⟨⟨(R u71 Z362 71),Z5412,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1422 84),Z7320,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z4504⟩,⟨⟨(R Z646 u78 78),Z5529,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u65 Z1704 65),Z2862,(R (R (R Z4808 u12 12) u27 27) u51 51)⟩,⟨⟨(R Z890 u20 20),(R Z5716 u63 63),(R Z890 u20 20),(R Z890 u20 20)⟩,Z1911,Z3611,(R Z4984 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5335 u51 51),Z194,Z194⟩,⟨Z1198,(R Z6936 u28 28),Z1198,Z1198⟩,(R (R Z2187 u110 110) u122 122),(R Z4315 u27 27)⟩,⟨⟨(R u65 Z427 65),(R (R Z5449 u27 27) u51 51),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z7749 u28 28),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58) u178 178),(R Z4646 u63 63)⟩,⟨⟨(R u7 Z714 7),Z5610,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1752,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4839 u12 12)⟩,⟨⟨Z961,(R Z5778 u63 63),Z961,Z961⟩,Z1957,(R Z3955 u51 51),(R (R Z5016 u51 51) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5215 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z5865 u51 51) u63 63),Z1032,Z1032⟩,(R u71 Z2021 71),(R Z4036 u12 12)⟩,⟨⟨(R u7 Z309 7),Z5366,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),Z7075,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2334,(R (R Z4367 u27 27) u63 63)⟩,⟨⟨(R Z491 u78 78),(R (R Z5483 u27 27) u51 51),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1598,(R u116 Z2704 116),(R (R Z4744 u12 12) u78 78)⟩,⟨⟨Z791,(R Z5662 u63 63),Z791,Z791⟩,Z1814,Z3351,(R (R Z4888 u12 12) u63 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5270,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z6745,Z1088,Z1088⟩,Z2068,(R Z4196 u27 27)⟩,⟨⟨(R u71 Z331 71),(R Z5396 u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,Z7182,Z1370,Z1370⟩,(R u107 Z2440 107),(R Z4451 u51 51)⟩,⟨⟨Z584,Z5509,Z584,Z584⟩,Z1649,(R (R Z2770 u118 118) u125 125),(R Z4789 u12 12)⟩,⟨⟨(R u65 Z851 65),Z5690,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u116 Z1860 116),Z3489,(R (R Z4952 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5320 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6891 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2119 121),Z4264⟩,⟨⟨(R u71 Z367 71),(R Z5421 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1428 84),(R Z7333 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z4544⟩,⟨⟨Z651,(R Z5550 u63 63),Z651,Z651⟩,Z1724,Z2866,(R Z4813 u12 12)⟩,⟨⟨(R u84 Z902 84),(R Z5742 u63 63),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1921,Z3649,(R Z4992 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1212,Z6987,Z1212,Z1212⟩,(R u107 Z2230 107),(R Z4324 u27 27)⟩,⟨⟨Z440,(R Z5454 u27 27),Z440,Z440⟩,(R u94 (R Z1547 u78 78) 94),(R u116 Z2589 116),(R Z4654 u51 51)⟩,⟨⟨(R u71 Z733 71),Z5625,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1757,(R u116 Z2923 116),(R Z4845 u12 12)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5818 u51 51),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z1974 u110 110) u118 118),(R Z3983 u12 12),(R (R Z5037 u51 51) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17870 ok17870)
