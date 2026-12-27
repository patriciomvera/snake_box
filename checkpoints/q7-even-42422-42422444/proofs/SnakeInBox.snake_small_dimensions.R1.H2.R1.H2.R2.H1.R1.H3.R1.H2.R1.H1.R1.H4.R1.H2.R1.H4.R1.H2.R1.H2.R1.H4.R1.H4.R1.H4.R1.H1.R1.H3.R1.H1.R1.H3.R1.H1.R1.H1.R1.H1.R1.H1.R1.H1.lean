import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s13141 : Store4 := (node (node (node (node (node (lf 155653) (lf 50032947060803) (lf 125354795368476) (lf 122052099489824)) (node (lf 1204243) (lf 1777865) (lf 137997836943368) (lf 1204243)) (node (lf 14966841503) (lf 16040902862) (lf 137999850012710) (lf 14966841503)) (node (lf 1387137825643986964) (lf 3178789) (lf 74773770584072) (lf 1387137825643986964))) (node (node (lf 2483101701) (lf 6376005711) (lf 126455380754476) (lf 2483101701)) (node (lf 954862087519248516) (lf 1004422578034032798) (lf 1130488178931875862) (lf 954862087519248516)) (node (lf 56628540203047) (lf 974935) (lf 1130534360702631992) (lf 56628540203047)) (node (lf 1515701) (lf 3350935) (lf 7969660049559096819724) (lf 1515701))) (node (node (lf 13422952585) (lf 5839167571) (lf 125358553464916) (lf 13422952585)) (node (lf 6107160603) (lf 15839568098) (lf 1130500273828397082) (lf 6107160603)) (node (lf 11544125602) (lf 3162371) (lf 1130525565817438282) (lf 11544125602)) (node (lf 13624713411) (lf 3375445) (lf 999876090070286348) (lf 13624713411))) (node (node (lf 1695889) (lf 103367511432038939215151174) (lf 8486484158687564480566) (lf 1695889)) (node (lf 1302559) (lf 197919140266084) (lf 16844980256) (lf 1302559)) (node (lf 4228243495) (lf 3293453) (lf 666607513789169672) (lf 4228243495)) (node (lf 12027736550504854519879) (lf 3359083) (lf 8191264177221939052564) (lf 12027736550504854519879)))) (node (node (node (lf 548883) (lf 119860593524939) (lf 1490998) (lf 6979895332)) (node (lf 10134659219) (lf 9224371956933029675162) (lf 1130488178260787212) (lf 10134659219)) (node (lf 158331889238032) (lf 1933488) (lf 1130534359494672422) (lf 158331889238032)) (node (lf 31339772698647) (lf 3309863) (lf 5534689831825006821388) (lf 31339772698647))) (node (node (lf 10000343173) (lf 7449731147) (lf 112162400469046) (lf 10000343173)) (node (lf 1252047979033116695) (lf 1859683) (lf 1130496975025029142) (lf 1252047979033116695)) (node (lf 1324114369164197927) (lf 2023607) (lf 138001460625470) (lf 1324114369164197927)) (node (lf 1564735) (lf 3227975) (lf 675616912067182604) (lf 1564735))) (node (node (lf 9887797121270329483268) (lf 1531272257522515988) (lf 94568469331996) (lf 9887797121270329483268)) (node (lf 119857237680274) (lf 1892455) (lf 1130514567479771162) (lf 119857237680274)) (node (lf 24741897609229) (lf 3252619) (lf 16845176912) (lf 24741897609229)) (node (lf 1613893) (lf 3539285) (lf 693635713455046676) (lf 1613893))) (node (node (lf 1140957193) (lf 999917878962176150) (lf 1130485978969063432) (lf 1140957193)) (node (lf 6375612447) (lf 199018987405354) (lf 138001460477988) (lf 6375612447)) (node (lf 1369121227842879504) (lf 3260687) (lf 8191020976244990836744) (lf 1369121227842879504)) (node (lf 40136939708425) (lf 3359091) (lf 82468069965846) (lf 40136939708425)))) (node (node (node (lf 1335429) (lf 44535388921925) (lf 1753174) (lf 8781559997477323096102)) (node (lf 14161207443) (lf 1810637) (lf 1130507969470382092) (lf 14161207443)) (node (lf 2886000675) (lf 2023635) (lf 1130514568553513002) (lf 2886000675)) (node (lf 105015777091735) (lf 3260721) (lf 6124985642184786214924) (lf 105015777091735))) (node (node (lf 13221666949) (lf 14966972619) (lf 126456051843126) (lf 13221666949)) (node (lf 117658348609682) (lf 15504023779) (lf 137998776270870) (lf 117658348609682)) (node (lf 126456052375714) (lf 16510550200) (lf 1130525565414785092) (lf 126456052375714)) (node (lf 12819284126) (lf 3408201) (lf 693631313126834188) (lf 12819284126))) (node (node (lf 918820095555379332) (lf 990910679573217476) (lf 119857237147676) (lf 918820095555379332)) (node (lf 18143888236557) (lf 61029808136231) (lf 1130534358689366042) (lf 18143888236557)) (node (lf 129754184654988) (lf 3227913) (lf 138004682096744) (lf 129754184654988)) (node (lf 55531042086981) (lf 3514795) (lf 765693305211404308) (lf 55531042086981))) (node (node (lf 3288473609) (lf 1777753) (lf 1130494775062216712) (lf 3288473609)) (node (lf 4228112407) (lf 15906676941) (lf 138003608223780) (lf 4228112407)) (node (lf 11879686289) (lf 3227927) (lf 693629111553441800) (lf 11879686289)) (node (lf 57730333745223) (lf 3219847) (lf 999881586957139990) (lf 57730333745223)))) (node (node (node (lf 106663500726404) (lf 1062970472097415308) (lf 109962706092076) (lf 1071967769371410506)) (node (lf 117108525670533) (lf 1826911) (lf 1130496974890811412) (lf 117108525670533)) (node (lf 12013887651) (lf 2056371) (lf 1130534359763107882) (lf 12013887651)) (node (lf 9076626847213796245654) (lf 3473717) (lf 7231790286609372577804) (lf 9076626847213796245654))) (node (node (lf 145140366835721) (lf 12396576851988690042896) (lf 116561923440716) (lf 145140366835721)) (node (lf 1269787) (lf 57731139264549) (lf 137999044313114) (lf 1269787)) (node (lf 368683) (lf 2056413) (lf 138003608223814) (lf 368683)) (node (lf 1507504) (lf 3211601) (lf 999876089398689804) (lf 1507504))) (node (node (lf 385055) (lf 52232775721031) (lf 8486484144393913319452) (lf 385055)) (node (lf 86321998758028) (lf 135805726941351) (lf 138001057775648) (lf 86321998758028)) (node (lf 7449485359) (lf 3178765) (lf 630578719320277000) (lf 7449485359)) (node (lf 56630687899719) (lf 3359079) (lf 855765300040679444) (lf 56630687899719))) (node (node (lf 5436219409) (lf 14564384969) (lf 1130514566271811592) (lf 5436219409)) (node (lf 12819095707) (lf 909415) (lf 1130507971215212582) (lf 12819095707)) (node (lf 1482805) (lf 3195163) (lf 747672309632122888) (lf 1482805)) (node (lf 57729796874249) (lf 109961632350236) (lf 84667093221402) (lf 57729796874249))))) (node (node (node (node (lf 286725) (lf 6107537483) (lf 126454307012636) (lf 6979895328)) (node (lf 1543675923) (lf 52232909840411) (lf 1130534357481406472) (lf 1543675923)) (node (lf 999903581552459926) (lf 1949932) (lf 1130522264866586662) (lf 999903581552459926)) (node (lf 12349513906) (lf 3162407) (lf 1071931485487415304) (lf 12349513906))) (node (node (lf 4630585349) (lf 7449747535) (lf 109963242962996) (lf 4630585349)) (node (lf 1237015) (lf 1818844) (lf 137998775877654) (lf 1237015)) (node (lf 1324087980348203042) (lf 7986798679) (lf 1130511271360757822) (lf 1324087980348203042)) (node (lf 4228210715) (lf 3547567) (lf 8191020978444014092300) (lf 4228210715))) (node (node (lf 42334217805837) (lf 6107619411) (lf 126458065109076) (lf 42334217805837)) (node (lf 6107127827) (lf 15369781444) (lf 1130507970409906202) (lf 6107127827)) (node (lf 1400994) (lf 3187075) (lf 138002266128458) (lf 1400994)) (node (lf 14161584323) (lf 3391829) (lf 675621314945531924) (lf 14161584323))) (node (node (lf 1695903) (lf 103367511405016791359471638) (lf 8486466156383682871372) (lf 1695903)) (node (lf 2214846491) (lf 197919140249672) (lf 138003608223776) (lf 2214846491)) (node (lf 7449468967) (lf 3162383) (lf 6124985639985762959368) (lf 7449468967)) (node (lf 12027736550504854511682) (lf 3457387) (lf 909808495569223700) (lf 12027736550504854511682)))) (node (node (node (lf 548899) (lf 119860459299010) (lf 1638472) (lf 122052770775076)) (node (lf 10403094675) (lf 1810651) (lf 137998104821772) (lf 10403094675)) (node (lf 1335331) (lf 1666396739890462770) (lf 1130507971483648042) (lf 1335331)) (node (lf 34638307581975) (lf 3326247) (lf 5682263784414951669772) (lf 34638307581975))) (node (node (lf 13221568645) (lf 6375989319) (lf 116560447045686) (lf 13221568645)) (node (lf 10256777044239291965458) (lf 6913040483) (lf 1130507970141470742) (lf 10256777044239291965458)) (node (lf 10847144912193109418018) (lf 16577650871) (lf 1130525565012131902) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 3260743) (lf 675616914617319436) (lf 4228309039))) (node (node (lf 95118293082253) (lf 1531270608053633044) (lf 98966515908636) (lf 95118293082253)) (node (lf 119857371898002) (lf 61029942616135) (lf 137999044706330) (lf 119857371898002)) (node (lf 97318390292621) (lf 3318163) (lf 138004682096720) (lf 97318390292621)) (node (lf 46734412161093) (lf 3359063) (lf 747678904554356756) (lf 46734412161093))) (node (node (lf 2214731789) (lf 1108004270019068054) (lf 1130488177992351752) (lf 2214731789)) (node (lf 2080595991) (lf 1941733) (lf 16844898340) (lf 2080595991)) (node (lf 167129056133136) (lf 3293455) (lf 675614715594063880) (lf 167129056133136)) (node (lf 48933703852103) (lf 3506547) (lf 82470351667222) (lf 48933703852103)))) (node (node (node (lf 1335443) (lf 44535388921869) (lf 1785946) (lf 111057654333510)) (node (lf 1220629) (lf 1810589) (lf 137998105100300) (lf 1220629)) (node (lf 11476983971) (lf 2023603) (lf 138000118448170) (lf 11476983971)) (node (lf 101717107859607) (lf 3309873) (lf 6272559594774731063308) (lf 101717107859607))) (node (node (lf 145136608681988) (lf 16040714443) (lf 112163608428616) (lf 145136608681988)) (node (lf 117659959222418) (lf 15369789635) (lf 1130525562327777302) (lf 117659959222418)) (node (lf 15436529831) (lf 1769656) (lf 138002265882694) (lf 15436529831)) (node (lf 12819308721) (lf 3457353) (lf 747674506507845644) (lf 12819308721))) (node (node (lf 918828892453732493) (lf 990910679573217428) (lf 126454307012636) (lf 918828892453732493)) (node (lf 15944730714125) (lf 108203214782563847118798918) (lf 137999849668640) (lf 15944730714125)) (node (lf 3288719403) (lf 3260681) (lf 5460866824533992112136) (lf 3288719403)) (node (lf 117111478853765) (lf 3375461) (lf 765693307493105684) (lf 117111478853765))) (node (node (lf 5435957257) (lf 48934106603593) (lf 1130496974085505032) (lf 5435957257)) (node (lf 6375596055) (lf 15906676909) (lf 138004682096676) (lf 6375596055)) (node (lf 1450129) (lf 3277079) (lf 74771488571400) (lf 1450129)) (node (lf 48933166964745) (lf 3416479) (lf 909809595080851478) (lf 48933166964745)))) (node (node (node (lf 1089541) (lf 1695823) (lf 116559775957036) (lf 1089541)) (node (lf 810733704834072708) (lf 6376087639) (lf 1130507970007253012) (lf 810733704834072708)) (node (lf 15235113123) (lf 1859763) (lf 138000521019440) (lf 15235113123)) (node (lf 9076653868811560468630) (lf 3522869) (lf 666609715362562060) (lf 9076653868811560468630))) (node (node (lf 9664798852) (lf 12396576851988690042896) (lf 117661435084876) (lf 9664798852)) (node (lf 1946378259) (lf 57731139018789) (lf 137999044345882) (lf 1946378259)) (node (lf 385067) (lf 16779149532) (lf 16845176902) (lf 385067)) (node (lf 1597507) (lf 3244369) (lf 909804095509413900) (lf 1597507))) (node (node (lf 647199) (lf 52232775720983) (lf 98967589650476) (lf 647199)) (node (lf 120956816408724) (lf 135255434215590) (lf 138001460477984) (lf 120956816408724)) (node (lf 3154468903) (lf 3195149) (lf 7453115184498247565320) (lf 3154468903)) (node (lf 12027664488512367419458) (lf 3457383) (lf 909808493555925012) (lf 12027664488512367419458))) (node (node (lf 9731940489) (lf 14564368585) (lf 137997836746760) (lf 9731940489)) (node (lf 14966579355) (lf 909359) (lf 1130511269750145062) (lf 14966579355)) (node (lf 31339638464533) (lf 3178785) (lf 8781397851398063046664) (lf 31339638464533)) (node (lf 99135754527527676485877828) (lf 112160655638556) (lf 4697915424) (lf 99135754527527676485877828))))) (node (node (node (node (lf 548869) (lf 12175256455500821782594) (lf 1409068) (lf 111057654333472)) (node (lf 1812111379) (lf 1558297154224275530) (lf 1130484879725854732) (lf 1812111379)) (node (lf 1297054836638056464) (lf 15973843120) (lf 1130525563401519142) (lf 1297054836638056464)) (node (lf 101167217918100) (lf 3227943) (lf 8191264170624869285896) (lf 101167217918100))) (node (node (lf 2483134469) (lf 5302214727) (lf 126455917625396) (lf 2483134469)) (node (lf 1252030385236402194) (lf 1818840) (lf 137998775910422) (lf 1252030385236402194)) (node (lf 1324114368627269666) (lf 2023655) (lf 138001460543550) (lf 1324114368627269666)) (node (lf 172627486720042) (lf 3162439) (lf 666609717644263436) (lf 172627486720042))) (node (node (lf 9887652997286160605188) (lf 14430150867) (lf 119861129461846) (lf 9887652997286160605188)) (node (lf 10404368998033204142098) (lf 129757741859012) (lf 1130511268944838682) (lf 10404368998033204142098)) (node (lf 1417261) (lf 3195139) (lf 1130534361910591562) (lf 1417261)) (node (lf 15235326147) (lf 3473749) (lf 6125012668180596998164) (lf 15235326147))) (node (node (lf 13825720464) (lf 122610110881943) (lf 8486484176279750525014) (lf 13825720464)) (node (lf 2214846487) (lf 7449698347) (lf 138004682096672) (lf 2214846487)) (node (lf 7449600047) (lf 3211535) (lf 666607516339306504) (lf 7449600047)) (node (lf 1646665) (lf 3285391) (lf 8781559987581718446100) (lf 1646665)))) (node (node (node (lf 1161964990027153412) (lf 119860593516738) (lf 1671244) (lf 909818389160575014)) (node (lf 10403111059) (lf 14832853197) (lf 1130494775330652172) (lf 10403111059)) (node (lf 2617548835) (lf 2056439) (lf 1130511270018580522) (lf 2617548835)) (node (lf 101717107957911) (lf 3178801) (lf 666609712812425228) (lf 101717107957911))) (node (node (lf 10000375941) (lf 7449731143) (lf 117659958689846) (lf 10000375941)) (node (lf 118209782210711) (lf 827491) (lf 137998776188950) (lf 118209782210711)) (node (lf 12215181474) (lf 2015448) (lf 138001460822078) (lf 12215181474)) (node (lf 516151) (lf 3293511) (lf 675616916899020812) (lf 516151))) (node (node (lf 112711552966797) (lf 1531272257522401300) (lf 112160655638556) (lf 112711552966797)) (node (lf 1286173) (lf 61029942616103) (lf 1130525562596212762) (lf 1286173)) (node (lf 129754184655018) (lf 3350935) (lf 138003608305758) (lf 129754184655018)) (node (lf 55530505183301) (lf 3473755) (lf 81368558338068) (lf 55530505183301))) (node (node (lf 5435957261) (lf 1108007568621101206) (lf 137997836353544) (lf 5435957261)) (node (lf 4228112411) (lf 1941709) (lf 138002265882660) (lf 4228112411)) (node (lf 11879686289) (lf 3326223) (lf 7453160220494521352200) (lf 11879686289)) (node (lf 57729796874311) (lf 3252619) (lf 82470351699990) (lf 57729796874311)))) (node (node (node (lf 1597587) (lf 1062970472097464516) (lf 1867876) (lf 1071967769371164742)) (node (lf 46732801187861) (lf 14832803997) (lf 1130534357749841932) (lf 46732801187861)) (node (lf 12013854883) (lf 2056419) (lf 1130525563669954602) (lf 12013854883)) (node (lf 105015642742935) (lf 3326257) (lf 6493920523659648335884) (lf 105015642742935))) (node (node (lf 1188989885118226436) (lf 16040845519) (lf 116561655005256) (lf 1188989885118226436)) (node (lf 117659959279767) (lf 15369789603) (lf 137998776467478) (lf 117659959279767)) (node (lf 1400875) (lf 2056411) (lf 16844980294) (lf 1400875)) (node (lf 1556664) (lf 3195211) (lf 76970511826956) (lf 1556664))) (node (node (lf 253969) (lf 990909030104334484) (lf 8486322014807327686684) (lf 253969)) (node (lf 18143888187405) (lf 108203214755541699262988326) (lf 138000118136864) (lf 18143888187405)) (node (lf 3288719399) (lf 3293449) (lf 5682227753418909384712) (lf 3288719399)) (node (lf 7822338331541218279556) (lf 3457381) (lf 855765297758978068) (lf 7822338331541218279556))) (node (node (lf 3288604689) (lf 14564384981) (lf 1130507969201946632) (lf 3288604689)) (node (lf 6375858207) (lf 15906480301) (lf 1130496976098770982) (lf 6375858207)) (node (lf 3691421747) (lf 3293463) (lf 909801896485847048) (lf 3691421747)) (node (lf 57729259986953) (lf 3383707) (lf 999881587628425238) (lf 57729259986953)))) (node (node (node (lf 872488965) (lf 5436465227) (lf 117659287601196) (lf 872488965)) (node (lf 954862087519248530) (lf 6376054815) (lf 1130514567077117972) (lf 954862087519248530)) (node (lf 55528894341157) (lf 1126035161941164210) (lf 138000521101360) (lf 55528894341157)) (node (lf 1515577) (lf 3359035) (lf 7453151215494289850380) (lf 1515577))) (node (node (lf 109960827576452) (lf 1513254010252492816) (lf 125358016593996) (lf 109960827576452)) (node (lf 50029725442067) (lf 1603338648727339076) (lf 1130494776270176282) (lf 50029725442067)) (node (lf 352291) (lf 909375) (lf 138004682096710) (lf 352291)) (node (lf 4765294659) (lf 3293521) (lf 76972793839628) (lf 4765294659))) (node (node (lf 1216014783430770704) (lf 48934106488855) (lf 117659287601196) (lf 1216014783430770704)) (node (lf 120956816408716) (lf 1108016365720846502) (lf 16844898336) (lf 120956816408716)) (node (lf 4228243499) (lf 3244301) (lf 5534689829625983565832) (lf 4228243499)) (node (lf 12027736546106405347394) (lf 3309929) (lf 81369229738004) (lf 12027736546106405347394))) (node (node (lf 11879456909) (lf 1777877) (lf 1130522262853320712) (lf 11879456909)) (node (lf 12819095703) (lf 7449927759) (lf 137999849930790) (lf 12819095703)) (node (lf 1387139475112869924) (lf 3244321) (lf 765686708141637640) (lf 1387139475112869924)) (node (lf 99135754527523827993837576) (lf 116558702215196) (lf 91264163037216) (lf 99135754527523827993837576))))) (node (node (node (node (lf 286739) (lf 113263389532354) (lf 1474612) (lf 122052770775072)) (node (lf 1812127763) (lf 122610245066955) (lf 1130485979237498892) (lf 1812127763)) (node (lf 1297054836638056464) (lf 1949872) (lf 137999850209318) (lf 1297054836638056464)) (node (lf 1499191) (lf 3260711) (lf 999873891047030792) (lf 1499191))) (node (node (lf 9463472261) (lf 6375989323) (lf 109963377180726) (lf 9463472261)) (node (lf 1252047977422446610) (lf 1802456) (lf 1130494776001740822) (lf 1252047977422446610)) (node (lf 1324114369164140578) (lf 2023639) (lf 1130514569895690302) (lf 1324114369164140578)) (node (lf 172626681348122) (lf 3211591) (lf 8781316788803793485836) (lf 172626681348122))) (node (node (lf 9887797112474236461060) (lf 1531272257522516036) (lf 126458467762266) (lf 9887797112474236461060)) (node (lf 119857371906203) (lf 15839568068) (lf 137999044624410) (lf 119857371906203)) (node (lf 26941055131685) (lf 3227907) (lf 138003608223824) (lf 26941055131685)) (node (lf 14161633475) (lf 3490133) (lf 693635711173345300) (lf 14161633475))) (node (node (lf 1187857) (lf 1108007568621101266) (lf 1130480481410842632) (lf 1187857)) (node (lf 4228128799) (lf 199018987405386) (lf 137999849668644) (lf 4228128799)) (node (lf 1369121227842879504) (lf 3244303) (lf 7453151213295266594824) (lf 1369121227842879504)) (node (lf 44535120453701) (lf 3482023) (lf 999880488116797460) (lf 44535120453701)))) (node (node (node (lf 1204357) (lf 1679437) (lf 1736788) (lf 909818391173873702)) (node (lf 12013723795) (lf 1810645) (lf 1130496974353940492) (lf 12013723795)) (node (lf 2885984291) (lf 2023651) (lf 138000118366250) (lf 2885984291)) (node (lf 105015777091751) (lf 3244337) (lf 666609713080860684) (lf 105015777091751))) (node (node (lf 13221601413) (lf 7449862223) (lf 125356540198966) (lf 13221601413)) (node (lf 100066162565266) (lf 843875) (lf 1130514567211335702) (lf 100066162565266)) (node (lf 15436406946) (lf 2015416) (lf 1130534361105285182) (lf 15436406946)) (node (lf 516143) (lf 3342663) (lf 6125012663782550487052) (lf 516143))) (node (node (lf 774704907479523460) (lf 119311307415701) (lf 117658213859356) (lf 774704907479523460)) (node (lf 18143888236565) (lf 57731273252903) (lf 137999044902938) (lf 18143888236565)) (node (lf 129753983303820) (lf 3178761) (lf 1130534363252768862) (lf 129753983303820)) (node (lf 55531042054213) (lf 3318163) (lf 8781397857995132813332) (lf 55531042054213))) (node (node (lf 2214731785) (lf 1108007568553951382) (lf 137997836386312) (lf 2214731785)) (node (lf 6375596059) (lf 1941677) (lf 16844980260) (lf 6375596059)) (node (lf 1450157) (lf 3162391) (lf 675614717875765256) (lf 1450157)) (node (lf 44535120453641) (lf 3187075) (lf 909809593067552790) (lf 44535120453641)))) (node (node (node (lf 1597603) (lf 1062970472097464460) (lf 1884262) (lf 999910174930747466)) (node (lf 117108525670547) (lf 14832738461) (lf 1130494775867523092) (lf 117108525670547)) (node (lf 15235080355) (lf 2056403) (lf 138000118644778) (lf 15235080355)) (node (lf 135801968320663) (lf 3375413) (lf 7010429357724455305228) (lf 135801968320663))) (node (node (lf 1188989885118226436) (lf 130856783569098) (lf 119860189937736) (lf 1188989885118226436)) (node (lf 963870386419851410) (lf 1876069) (lf 1130534358420930582) (lf 963870386419851410)) (node (lf 3154485291) (lf 2056429) (lf 138003205521478) (lf 3154485291)) (node (lf 1556656) (lf 3178833) (lf 909804095509102604) (lf 1556656))) (node (node (lf 385041) (lf 1761367) (lf 8486403079600620503068) (lf 385041)) (node (lf 86322065875085) (lf 131407143526567) (lf 138000520839200) (lf 86322065875085)) (node (lf 4228259887) (lf 3326217) (lf 630578716770140168) (lf 4228259887)) (node (lf 8412634141899923931268) (lf 3506533) (lf 7453340371076686266388) (lf 8412634141899923931268))) (node (node (lf 5436088337) (lf 1777879) (lf 137997836664840) (lf 5436088337)) (node (lf 10671579287) (lf 1957999) (lf 1130500274633703462) (lf 10671579287)) (node (lf 434227) (lf 3326231) (lf 74771488604168) (lf 434227)) (node (lf 48933703852041) (lf 1277980) (lf 747682203089240090) (lf 48933703852041)))) (node (node (node (lf 1409359877) (lf 5436465223) (lf 125355869110316) (lf 1409359877)) (node (lf 954862087049461892) (lf 14967038159) (lf 1130534358286712852) (lf 954862087049461892)) (node (lf 10773132750418740527108) (lf 2023543) (lf 1130534360165761072) (lf 10773132750418740527108)) (node (lf 1515703) (lf 3473723) (lf 666609716033650700) (lf 1515703))) (node (node (lf 13422895236) (lf 1728595) (lf 126457528238156) (lf 13422895236)) (node (lf 6107144219) (lf 1603336999258325028) (lf 1130496975293464602) (lf 6107144219)) (node (lf 1409195) (lf 7449862207) (lf 138002265931850) (lf 1409195)) (node (lf 5033746499) (lf 3342673) (lf 909804097522712588) (lf 5033746499))) (node (node (lf 1302673) (lf 52232641372183) (lf 119858310889516) (lf 1302673)) (node (lf 120956816359564) (lf 57731273498697) (lf 138002265882656) (lf 120956816359564)) (node (lf 7449468971) (lf 3260685) (lf 5682263782215928414216) (lf 7449468971)) (node (lf 12027736550504451858498) (lf 3342697) (lf 81370840350740) (lf 12027736550504451858498))) (node (node (lf 11879456905) (lf 14564368585) (lf 1130525561388253192) (lf 11879456905)) (node (lf 14966579351) (lf 7449927727) (lf 1130514568285077542) (lf 14966579351)) (node (lf 1387139475112869908) (lf 3277089) (lf 909801896486158344) (lf 1387139475112869908)) (node (lf 119310502109321) (lf 117658213859356) (lf 111055641034784) (lf 119310502109321))))))
set_option maxRecDepth 524288 in
private def p13141 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xca093c3910356049a1c8c1ab0d4a01bc25e84f9010e1ad43258391091906ae352806f0d6212f427c86b5091a06ac1c8c0cd019e125c31c8391034613d21c8c145029613dc27381570042059c0198675071d06ae35a848d0d4a12f403780e1020a0dfc0d581a307ca13d41c8813f029605140b384f68d6b1a9425e806f01c20344082837f03460f9427a835f027e051400e80448d63062c358868d0682008427443418d4a130c043806f00c60cd401a834f07de0d0400681bb041a149c0df85248d1b042c088868c8d6314a40f7852486eb007435842db85b60c02093c6a50d6a12ec03786a501c2018c086800706ea058c1e784d10712049a35ac0e10d3a0dcc1f2838706de0fbc1a7806f00c6001c0198163000600842798127824e1ace16483008d63034402246af87ca0dfc08346ad82ca1462355c06f00e61382354c1e903b91996164812e8ca7191c091845f8cca1352003c375079e0e2409180070006117a1bac35506ea194a31bc22f0c6d1a9e32081288d4b03ec349465f80ba197c08446a389a2068c28c43af87420eba0a5c14b027d19b6336805c84db017411e826d06c51a86269848d00de041400e837f006a0f941a9469f8cea0d7234ec08701491a6e19b83028c9701bc0728105014a192c1be4699804212ea34bc05d0a3f147c01a469581be0322349c33905450dae1b5805c87e7130c24d84aa87870fcc1e1469182ee05fa347c20d0a4d1a360a1850a8d17191c0918665097d1a260bb817c8c8b03e40d8449b81ee191206bc335003a007c248849b0116035c0644687897e0b94264468582a6055427a414d81e60532341c3390d0308d4151463980be18e233fc3370611064607e81908c7b137c07284ae81d703ac25080e309450da607084d501c6039425f864509510bf631e8369070e017417e812a8cfb08b429a449f8272127a33dc13f028a127a33cc64702520b44287467787da0e1233ac3ed06a119ce17284fe8c93017432480aa873b0fd41ce453b859a0b4429d40eb81ca03ac25c467189fe0b44299466f897a0b44263445b8616116c1e946418c820e12336c36307de0d621a1c01d069600dc092834f00160d0c1d281dc8c7708a41168532869b0ebc02e834d06d90d2e1c1838906860d2c1a783ad0c7519ae1b3805c869301741b1836706860d241a783a90c7718ec01b466980ba07741b3866787da0ea2332c10b0285198e08881248cc306fc12f81e28cbb004c0a1465b86e2029232bc0870c7d194e01986518002029231fc63f00b9192e1f683708c930dc4320c3ed06cd18fe1b4863d8c4202921c9c34b072518ee00281dc8c6b0fbc1b74633804201bc019805d0a3f19041a7414d84be02aa08bc337022e053c28f814d0a43044c0a1451f82de045a0a7c64b09e61424086814f0c6a045c319851f029614640ad863b0a4206c40c38123070a0fb41b3806504360172290c117029e052c28c815b020203f42a784b70c6e01741b38349070a191c0c481b30a4118ee0a784e50c6a01bc0c284828c67142408b81450c66127c03a84e48c6718d410d863700ca04042a7449f82aa190a24ac12d030e0292225c0eb014905ee328836e829f0cdc08b814f02860044009863309e6045c31d8319036614840c1849509ca0ce426880dd01a2112c0bd809b093d18ee19b81508c6b045c0b6851f0c6a05142a584e5037219240c7850902aa18fa224c3ef074904de02e836306860edc11c4117822e04fc28c84e50c92112402f810101f2153c26886370c7618f4329813700b9112627286570892196c0dc4449827e14640d88449032a14240ad8111030e1394324865d00ce04141bd83430706048a32ec13f0a3206c422481950a12056c27286490cba1956032821b0ca9197e320837a8cbb18f427244498cae06c40c384e50c9212dc0dc8449014a0dbc1a1837b0cb618f4082465b819a1964268863b01a201f424a4659866a031a32bc6570366147a32bc13f0a32045c0a384f28cab0174329c3630ca30d0c1bd810680f701ec01d463381f218c222fc0a5006611761b783ef069d116e1fa83e8889302040438632862f0d2c1c4426f867204f608082a2822f0cd418b830d08be04f408b81010a9e0a6c137845c830b009c01d4117822e04f425b864b066a0c6432885210362061c22480cb0116127c0c284f302f6116a224c4e5019a134404380a506de0d0c2a5837b00ee041208bc33508be112406381168ca304fc28c813b0c9606cc28f863f0a9504f609f8519027604f419a845f0c960ce407e864509a202fc22484e501ba036c0448651037206460c880ae8ca303f403e81b100ca061c0ca821b0a12152c09180770c9f0e2402e834b06d5191619a86448c9b07fc01f464b89ca1926070833501c603942688645096d191e08881228c8b0234065464382ce01741c6864187de0d8a31fc07902ce0e341a1836300ba087c29e463d80ee152a31dc0cd019e034424f84950c7300b40274637845614f231ac05f0361093e127809e8c671344318c3350195045e05f84d0822b045408b831c84ff09fc196426184c20f041e5c3f5079505ce0b980648c5f0c3c316c27d065918ae13986298482091a313c00f002a0752312c07f0075188e1d5862187ca0dca30fc23500c9187614882188c370a0419942f585ea0cea136c3ef076d09a6136831104d1) (ReplayFast.packedGroup 6 0x8c4106801702860cd4118820d038206ec104820f0a1e14340b381e9074a0fbc1db82390a250216349810f09b21adc0b280ed00ba0d8c1f783b7010a148408f850e82cf02ec19a82a104ae076c0f78512823f14841ba8512810b1adc0b280ed0d7202f404280ed02ca017409f814506c60fbc1c6816502ce146a042c16501da01741b383ed070a021427f86710d61021602e81bf04020d941f8834506c60fbc1c0834f027e050c0a280110026042c2738021001a047c01b808502f207cc0f484970a06093c27d420185a2050c085822e817b01740a5813f0286051408580bd0a660d941f8834506c60fbc1ac84eb0926008410040bd80ba0d941f8834506c60fbc1ac848b00420de427f848d037e02f2245c36507e20d141b183ef06b213b424581bf003a02f605e80448d730594076805d06ce0fb41d4851109ea143c168836d0a251ade349810f09b2146429081a906c203b402e84f386ce0fb41c285190a4214240d48361017613cc08681430246004c0c3818b015e12da087c0ed0d52148428786b3021e145c1d281f507de0edc11e85128d671acc299821d0a691ace112821f0a7d1ac60a1810b0249043e19a80bb046a0a8412b810f037e1acc0f146a9846a0b6e18a830d05b51a96043818b0c91194e2a7815f045a02ec02e836707da0dc432985050362061c0ca869d0965194e0af822d02220de6168822e84030de40228201017b02f4006451d83de0cd428e452f80ba0d8c1f783b706e9147628e83468a470b44280450789fa0b2c283451f830e06c210cc1c100fa086228ec2390376083c10544f1822e14ba252c07100e614721bcc01d00910db610e81bf068f07bc0ee413d8286005c19a82330419043e26f85110a7e01bc29081ef09fe0584276805d0042147a05dc6ab0d4a02ec08784c6824f142c28a833f0a31043e34981010176049c290850f03461492081c53d044614d2062c3ed068d030e332852281771a94093852101c204f41b680bb09a212fc358815f00b902ee05d810f0d520db409e86a5024e148407080c3018a0174329810305f6045a062c10f01c20d8c1b283ef07e20d3c1bc80c50002021c01a81f50969030e05d810f0d520db409e81270a42038406184a500ba13c4329c1010a47142c0af852e89e3049c29086a501c2018c19a8103022e057c254851504be0a0c053851106e608341f281bb03820eac0ed81e90a1912961b383ed06e20d8c1f7837b021e1aa407081050d6d043e354813d024e148407e850b0a5e043c1728526821f049c290836d01c21aa409e852f0a16057c02e8063066a083432981c10a4502ee05d810f020204f4087811705f6043c07e86a906da038402e836306ce0fbc1f6834f06e21adc25280a704be18cc27844a58356129235bc0e10682128c35ac25f014d043e354836d027a049c29080e10a1614bc0af805d06ca0fc42748345021d1aa61b6813d024e1484070866500ba1aa4358c36d027a049c3528063066a1ac4106865303821312354c1270a420db4070813d0cca01741b183ef06f61ad40d186a909a91ad609385210d6a068c24cc4d5019e126235ac1a3019a049c290836d01c204f4332805d06c60fbc1db805f0a2613540f780d1091e00b4028820f04711ac609385210d4a1ab634384d08d530384082466582ba1ab2329c36707da0ea40dd801703d219940ee463b830e04b21b6c13d04df08b410f854a827b049c29086a5027a08ac10f85470a26132c08081a30a5104f603183010592049c29080e1066a04f41b685170a9205740f7805d04de0d9c11d83ed041e0ea410481dd037e150a1b6c06301c2049c2908301059204f40fa826f047a144c0ae834884df0cd41dd83bf07da0e841d4836d03ba01740dd81bf02ba0834288413d8d4a0ce4137813d098509be031830105920384137852d0a9203f408081ef096a18ec2a6426f84de0d0432984da8d1f193c0f0465383ea038407e84a3010e097c01c845d014d0d0632984e284df07d40318301059209bc14c810109ae14a41a0865b83ba193e1d283ef076e08f21a0c00500160d02137c1f500c60c04164864f00720d3c1f783a503ba06fc137464f83ea018c18082c901c2196c07e864f0c77021c31d465b80c60cd4294823d07760fb41d481dd037606fc347464f896208f401c8675077518ee12f80a70c46078231cc1f5069109be03183350a82083429c81bb038209ba298c25f0c91043e09385210a16018c19a8021021e00340dd82e50d1d13961f6865a89b318ec29e82250a89135e29580ff0955127e1b1805c88bf12fc1c7c111045d0dd60f7823c86c30d840b1816509f10d8628481610a5d09be3548530824f049c349422f8c9e0492093c12701fe129c137810109560584031822f024a0b2418084b705a212b2137c10b0222050c254422f820206dc07f81270d4a128408084ab07120f3c1b0822f034612a2117c6a501fe1284251806f027e052c0a28375090d049e093826f0c7208bc09384da845f049c32984e304de08bc0aa815b09ae13541c3c16f027d08be35284b901c2018c1c3818909b206cc26b8071045e139418082c902d60e3c1f68385024a198c22f422f89ae08bc33d849f09a9194e08084da8c731a9425c818b02c20e1e070869d06e60f941c3865284df134c093c26f024d0e4634e836f07de0dec08441ab8042)) (q (ReplayFast.packedGroup 6 0xd3c34c803686b7001411a80f50466086c35580bb066a0dd427f84c90a8205841ad4375800a08d407a821b01760cd41c8849b0196004c0a1837502ba058427a4375837e07bc35581a900ba0d9c1f683a906ea076a1c8c005046a03d410d86ab097a05840d48381859e133a06fc6590196019404580de86df001405d8335098e126c06584ad0026020424a435b8936032c2578081031614c21acc06501bf01f406f434983de097c182c03503b60bee224834e8403001405d8335098608042854299800a02ec19a84c70402143a127c00501760cd426485110403197406540f581e203d4259849b099906a61a6836c800b1aac002414f8ce61422002c0050cfd011e1b08047029d00b6342815b09ed001605d8005005a14d4061c02d04360894127853e805b086c10f821d049e14ca002c0050176030c0d4802d0a6906a606081a9000a02ec0d88187005a1484341811705f60a641008231060a144a17dc1a9000a02ec0d88195005a12c214cc08704be0bec324426f846a151a0d4c02d000a148429481a30a2500b601680c0823f0b94299402d800a02ec01681a9036209bc0c38195023e12b41c884dc823f00b400280bb035209bc29081ef0d06045c08f820104620a640af805d06c60fbc1bd82e50212137a14cc005017606c40ca8187035209bc29084a90d3a0dbc1f7834f007108063298514823f0a64349402d805a14940028521092e00b600280bb005a030e076826e805b00142908683018600b402e820106ca0fc41da811f0a5613c41188527037e124208fc0050a421a0c061805d03460d8c1f783b7023d08060f7868300ba0d8c1f7834f040213a4102c021006d080602e81a3067e13ca05ec0ed01de14aa002c0bb000a02f410d820105b619f408b42018436087c1ad84ec817b02f400280bb06720d6c15140bd840202f410080050d06045c1028500840308041a480e309b90d2610080050d06045c27e8205817606c40c3816300ba048e1b1836707de0fb41a783850066000c0914201800a1a0c08b80bb0362061c0f7820100b2038c26982d1069604a2100c68303de001408b820109a61a4c11884ff040a057c27a814b091a03443504205800a134c05d8683022e018432a80d1091a052c17284f4840302ec00281b1030e058c16881038d4e0172028c15b0c8d00160028529000a014408186a90a6a08b42a54103820618dc2a7822d09c1040e10d82da80a3040c002820101da1aa41b0805d06ce0fb41d4854b00a20d8c1f7834f035613aa100c231021e14fc17283870d71040e002810305b607de2a5833f0a8d040e076800502060d8402e836307de0d3c0d584ee820703b400282330a7e140429a81bf02c201741b383ed0752040c0ee81f50a91040e1678548800b001410d821f04460b6c29e4005800a13e434980bb066a07dc15082db04ae14940f7864f020507de016823504621494278852705a206fc1b68491074e0fc41da40058d26001410f82230d5214f2002c693000a1aa41b0833501760a8412b86a901da01741b383ed0752040c1b183ef076e13f429e8201095a099429b81f70472083c10282090a65081610982e50926052c287410383de0e02002c0ed0d2608d4118836100ba0d8c1f783b7000a13f427f85090772040a002c0ed00ba0d941f883b506c60fbc1ac8231005a0d240f781f30a66126410282e5000a12d21a4c0ed00ba0d941f883b506c60fbc1a78235046200b41a485330932122c1024349834603b402e84f305a20d22276c2210a71138629c833f0a7905c609f817100c9124617282050a16084c0a58490896b143c0a5813f0926051402444998426124c0a584978346143a245c005006d0ee61728213071b13d40a5848c8703076c0f081bb037e0214338854486f312440a5850a86eb0dd4167850504be129a1bac54d04be12d2016c6ab00590d6e19a82a106720c6418681b1054e06cc1328198805b19fc01680c0860b0b9429f426f8172038c07584db02cf06540d840c1817605ca05ec0e309c10146116833501760a8412b8051037606fc042867102ce0782042c33504190146116833501760a8412b852303c500b63498337046a0c1405d80850d2600b429281b1030e08d4278821b09ba038c0288521032a143c06084ac80a31a4c01680850a4a137407180bb0362061c11a84f10462086c27e8163017a01743208678805b1a4c11a8337060a02ec0428693005a14a40d88187046a13c410d84e101c6014429081950a2612c4060c15f0cad01460168693010a1384071823509e208c410d850102c60b4405e822f0222144a016c21b010a1a4c11a84f1005a057c060852e805b1a4c11a8337005a0c12023c15902c613da016c21b00c2021405d80470a42142c0d88187032a13541b484a9010e192c05280cd01a212641b7848f005a0fbc02883b7041e040a023c0850d2608d4278821b00c202ec06080bf06b6011c137814b09ea058c32a84d484df0214349823509e208c410d848f04de12321adc0850d2608d427882310436144427f826f82c602f2023c01d0426011c1ad83f10772040a042c6ab0109093e19a820d0382082419b806500fa1872100c0ed0d4907ce11a853c82cf07bc29f408583460212087c2350a95040e0f78238810b1a4c042810f02ce04f4137810282f31a7c02441678a1e087c289410f866a) (ReplayFast.packedGroup 6 0x11e206bc07b018303040a140bd800a120c11480bc818301fc06040c3800a120c19f847e811701ec0b880610286001404580c108e9022e045807b027e05140a586b301860b6c03080c102850316062835c8187001405e84788183004401d40bd800a11c423d846f08ce0584012821300da012633680488117022c26186a901e9022e35480bc80f7030404580c300f6149a061c08b0182068c35640c18116142c05dc33d0a31022e3548692810b01fc032407b85ca13c202dc53f00ee137a02ac52900ee136a023c00508da01dc23d402d830a123a011c02700f5005e0f28040800b02ec00b8023000a06c40c38195008e19fc075802d0462037a023c017000a02ec0d8818f0372015400b8005017606c40ca81870a42037c023802d046a045a02ac017000a02ec0d8819501d6008a023c02306d20b9431e4005800a19fa016c3350176032c0408659019a126c011802d0c9603cc271402d894603a425940058046016c02a8059002e001405d833506320c3404281b10366066424d84bd097203a426684c70d52045c0fb81a905a20d0c12b81ef021e0a82011c67f002e00b43558023017606c40ca81870a420cd402386590196030406f80cd010208cc0a7815f022d011e05d80170d56008c0d88195030e148400284c7097e128426580c303de011c02e815f09a21a0c0b9404786c60d9c1f783ed069e0dc43288034804700b405d8335010a008c0658015041a086c11980470115008e0168085002e001425e84c7098205540118117045a0b4433d845e810b005c00280bb06320c340d881b3030e066424d84bd098e132c0f78039069e0fbc1c1868b02b6058c25f813d09a100b63558017005a02ec0d88195031e148404281b9066a035c05d80cb0102196406680170362061c19c80df029e057c340811681af001409d84be810b005c01680bb0362063c04281b901830cd405d80cb0102004c32c80cd002e06c40ca80df00c2086c32a805d035e128a042c0050992001425c84cb043a197a016c01706320c3401680850936129432281b3033102160378005097100b600b80bb066a0c6418680850362061c060849b0cb2032c0cc80cd002602040d98143005a053a060c005099212f40aa815b098212fc0a5813f097612240a284cb004206ac1098178810b021433f408b866a02ec06580810cb2033424d80170362061c02e836306ce0fbc1f6837b06e2041405284a2810b005c00280bb06320c340d881b3030e066424d84bd0246017410d80c080e308942924023800a02ec119813d010a00540e08631098a130426384bd097e008c0f48071006e0d3c1f783830702198a00bc1b7000a02ec19a81ad002e130c1f984f10196035c00a808b02be0b94293820d0a4a086c11886ab0a5214ac0f780f30d2d022e1008017835a02ec19c8335066e022c00b852101be07dc104820d0432019200bc017011602ec06f80f0802f06b41b0808b000a02ec19a811f0542095c11b820d002e00540dd863109a212f4337822d03c60eb41e783890286001433184be846f022c19a80bb023e0a8412b81ad06c2037c0d4c4d9000a134425e84c905a206fc0f184bb075a04341e783890249047e0d6808b000a02ec19a811f041a0054318826e823f022c05d81a901be047a0d4c1ad000a03d41b0808b0176037c03984d9000a134425e84c905a206a206fc339066a037a0fbc0050d59053e254864b09a9047e00284ca8117022c08f810f800a02ec19a810f0462132c29f80cb05ca004c0a18512823f06b40fb808b843606b400280bb066a01cc045811f01ea053c290866501e2126c0658013010212b40f9c05d035f04b41b3818709c9053e002808b023e03d40d68361029d047e0f98231023e0a620a7c073043602ec19a80f10936032c04084fd095a04de0c5863e81e30014263408b835a02ec19a83490936032c009808b0286199409b812f0592053c11880f103de01cc10d81a9093a007c34b414f835a0d2409b83350176032c009812f059208dc00280f5066a02ec1a480cb0026050c3328073043606ba09bc3350176032c00981430102126c09b8231029e03c607884b7095e0b94254414f8cca01cc10d824f06b201741b383ed06e2053c16884b703160292127c073043606a42a284ff049e0bf42574137866a02ec06580130286005410d800501ea08dc105820f026d0bf6088818b05f904de33281ef00e604da1acc51905a213d21a4c07304360014268816506921484343823101ea14ba1a4c00509a205940f78073043612f416883430d0e08c41a44343800a052c1a1848886930014137c4d1067e13320d7c05d06c60d9c1f783ed076e0ea428e41ad800a02ec19c83350d5606b426185290cb2032c0458359000a0fcc26180d7043608cc11a85270a5614940df8348835b0304355800501760cd410d823501ea0db41ad84cb04de126c06584b10102097c0d781ac86db001411a80f504361aac05d83350532131c0ae849b01960174256808106ce0fb41b880a506de062c27e435b800a08d407a823304361aac05d833506b6093c264854102ba126c06584af0102097c0d6c1ad0c910d6e1ad8521000a08d407a821b0d5602ec19a83750936032c0098081025e0b241b681a9075605741f2851509520dcc35a437586b614840f78005046a03d410d86ab097e057402e836307de))) (q (q (ReplayFast.packedGroup 6 0xa4e17882c4850f03a408441c7838e0a1c106428985e60b02141c03104a10986314824104c1095614a8254819f035406785ae84f301a401b41cd839a0af213bc2770c1e184c168861884ef09dc30682cb0c2109de16782cd0c290346068859a843b08742c840d18b9a03442e3421d8b8a03442e542098b86179c12f85de8137075c00a809a83b7044c09640f7811a03da005c34d03ba002c1174183843a08ea0b3c2090305056611281bf03b504661e183b081e304040d840df8232050a053c15901e1009e037802680130394053400182ce07bc31080df00120004182427580620752137c3010605012e025816a81b300bc01880d88147028c17441bb83760c1a0d2c139034903de07b80b082df0bac160401983820062053c083014d05460b781508497024418e418b8ade097c2c0417d85260a9a0b8c29504a5036e0be818b02e1016e02d824a817302e406d41b7836e0b9a0c7c1d1031d093e0e5862a848f0ac4161423785d607a2114c2eb058d0866101843a841707041054213851e0a8a0d4c2eb0605063e0d4818f07ad0826189832e82ff05fc12640c5818a0f5a091c2af05f2048a100c28106590316062824c83c7074431441df84660c020b6c291054505ae0b6815082470764169406b80de048a022c06b0089059e03981e281e301e40b5403580e600d2055c0f3015503b603b80f080eb01d407640c981fa059a063c335019200540638063041a03e40064125837a077a001c003024906361478252811302240c680ae809f00bc027416385a2058a052c0f3014907de177833a83d30ac416041b9837217e406985b48373035406785b081d703ac2b0855301a2157a075c0eb0aae034c2b840eb81aa033c2aa40038016000c07541ab82de06e20cfc329033e0cba090c1ab069e048406b41e386a60eac0f7848b03b504961a5812482c7058c092409f813e026c14a8250838700ac32641bb80c20c020dbc0c30799028e05183968367025422041af848a0cac18e41ad839e06a615682bc834f0a4c151419b84f205ca0ccc325065d063e062824680b7031402d418b81760e620c4c2ad02720ba2012c275004905fe0bf818581960f220bcc139034e0ba4061839e827b089409e4173864e0cc208dc113025d046608c811b063905c615682be82af084c1088598829f0c9c13b832c806b087c0f7803503c1021e04180870b15052e07b808d016d028604583d2813b0284007809c827f0914129413d837e07d4075c03503b902ae12f80eb0c4602aa01ac2fb006904ee09d857500d216da09dc06f00d6156a09ac2950675042e08581d4825701c411e4027804e06aa093c1010c3d048e0138032823f049400581dc822f06f40ee410f8cee0eea022c0450d5e0d7a085c1c503860c72082c03308ba012207ac0e50c6503c6110823c81db055c0b540eb844e198206fc0e5014d037610f834681af0fbc24f40cb87460e6a062c3d1078d030e1f383e281830f9c1ed40bd87ce0eca05dc3e707a901561fa805481470fd41f0408b87ea0f6203dc3a107bd01c61d083be80db0f3c1ee405d87ca0dfa02dc3eb061501561f4830a8093021c2254047866a0a22016c32506590016002847c80530014235402786a20fb41be8106804b0c9c19640078312001a006c1b7001a0014016800d0052009c006800508f2009424180050a420b942394025800a11b40738521066a00941648301025e018c00980ca804f00340138005005b00a423a4027801a009c014c07f06720cd401d8185001e00a434a402789360014238847908da11a40b080e70316001423d8047043a01741b383ed070a009c095810b0222050c2394027800a12041678476801b009c264800d0a42131c11284c3097e057426584cf03da12e4073807704d9009e0db869b0d2608d418082c9004e149c038852900aa149429681bf03da196a013c00d0a4203b401385110a7e016c299854302ba087c0f6826c804f00342908693046a0c0416480ed004a068c03f852109aa144c35985170a1e01dc0f681bf03ba0e941f783b70476084c0164025800a11cc023847b08ee12040ae821d037e07b4334400d8cfe01ec070800d0986132425e8161004e1ab4268814b027e08a425d8489028a0094036804900d612e2036c2130995009e25e816109920384031830109960b2410e80270296050c244810b0115009e26484cb043a018c18082c9097a001423580e1014601b401384888147058422f408b80da08ba013c0270c49003603d80e100c60b6c26c83610116149c27c84f10a4a1a340df82d1014612ac04382e506f213a4012800d068a0fc41b283a700ba19840358340814713e403182db09e21494168830d062a0b7419c83350146135c26d828305ca142c1bc814b01a2037422c408b817a01ec03182db06c20c3418a82dd09b2038419c83190116066c06080bb026a052c09f814301ba051408580c301ae13f425384d3071a139c0df808701a20094035800d018a011206bc18b095a128c24382d100d608ba061c0c30a0e14ec061c33508c202fc22a40c1861a0c5416e8339066a142425b853d0316154416784610d4602fc0a580dd08a902f60d183870a2102ee0d180ba811701ec03182db01fe030c0d180c1024d01ee03d800501ae11aa03dc07b000a035c23a407b811601ec09f8145029603b406b8005017a) (ReplayFast.packedGroup 6 0x166c0f6821f059216340008485001e162403c83bb077a199c1c981e100ea095c0478596801f00442c885a500fe16542cf859b03da087c033800b0592163400780e500f20eec1de83b70cce0e4c0ee803503c201d40df85990b2e035c2ce802b01ea0062008c59b002e1692005c59b0b4a00442c8800b002f01fc2ca803f0b3d002e2cd85a50022164416780390b4e1634000800b0b2a00f42cf80650b3a087c0f68235037e005c2d1400b80020194005859e8007166c01c85a70b4a000401e859f0b3a000c10f81ed037e077433383bb0472055c015803a80231634099811b025e01642c980110b1e00ec2cd806700fe16542cf8153028e087c32140398b4a00e4165859a8073167c2cd85a5014e165403f81ed000608b40008065008e00e42cc81ff0b4207ac1dd866703ba07840df825901ce167201cc59b008e169400080a70b2a01fc03281ed0006163401a80390cce168c1dd823103061672023c5a5014e0b9201fc155043e07b416780790776199c33b811e807b08cc0424035843e079c08b4013843e00fc03c400b8b3616440aa800304360b0c2d382350b46021c16282db0015003e2cd82bf00be003c2c48057002616442cd82db0026164401a822f021a163a009c00f0b12017c01a80810026015c0f9400f8b1a011c2d38223011a162c07180490b22011c2d382e70092164401a8001001e01940338077007a165a023c001001e019403380770b2e01242c88091011a00d400a83010592166c2d280510b3a011c103820f01e2167c0c3821f03da08ec087812880a30004007806500ce01dc2cb80490b2202342c58035044a01442d182430206002c0c380b480a303bc01ec51f0205003e2cd859f0092164402f865d0b26086c03b8597011a162c01a8001001e169c11a85a301de0dac18b851f00a1003e088821b011a162c01a800f02c60b441c5838f075e03bc01e85a3037e08c42ce403d843601840ee80dd0aa6079401e4077811a162c00981a300ed011e1068207051a011a03bc1430b250126046858b009206542cb85210346164a02fc0030b3d0126009812c806b017c01a85a702be14842c9403580be02040098035046a08cc2cf859b0b46167403b8131030e021c024858904be053431181588093004c02f8077026212140488197032a165c06f8048810f07bc01f855280ef00d416482330b3a08d42d1859b00be020400980010286164c0ae8597036203240c380ab0b1100d602f8013000201940a18593025e00d42c7405f8b22056c32e859280af03942c6404982ba164a01cc59b00720b2c2d240398b3606f410f81e5002f077433383bb01d90006000859a800701dc2c6400180721644000858901fa165c0b0859f0b1a01dc00b855303de087c02b8002802f01242cf80010b12038401c85910b1a01dc07e859702c203fc2d181e5044100062cf821f00721644070858d00ee000412f85a3020203ec2cb808702c204da000c59f0b1a01dc10f80e100be00042a98057015219ac333801703c102a602b859f0b1a087c03b80390b2205542ca80a903ca1a3a054c59f0b1a087c03b8001054e154a02bc03905b61642024c05f008100e602f80490aa600ec0088038809301242c6806f00660d4c02e858d01c20422024c0210b1d00e609785a50b36015c054855303ea01242d1858d00de00e41a9805d016e167a024c0ff02021624024858c815316940e182470546105202bc59b025e16942d081f1025a061c164805f0152015c2d180ff0b121634024825d042200ec1bb802b075e04942cc40578b3604b4115825900ae104405685888153168407e81010b1209a42d1825b0821015e12d80e1025e04b416481870b36169405481f106ee0ebc12f81e08093015c2d3855300de165c0708063090a01240c3858f004204cc09681db00660b2416c85930cea04542cd82dd027a08ac2ce81c70b4501262a9806f0b3607d407c80390b460d3c07d86350092162a02bc55300de015a07cc06f04be08ac000859e80af015c07085530b360b2c116863880af154c02b815f02ca164c2cb811301fa03e42c4858b0b1e008431d810481eb044c2c9858f02be169c07a81270b46097c2cd40f582a604ac2ca40e78462168a038c21f004207e4163835700e201cc11e40b780e60a1a02cc0e501ce16240ca8596806b166c033806100be00d42a980850b3e16342ca821f02a6051c321816901d20e542d1807104ca07ac2d040358b361694033802103ea00dc1a7859f04da16342cf806700420b242cd81ef006a0b1c12b835300ba03d402c8108811f065405b808f049503d607a80d70b12038c073858b0b2e06540a5412b8b3e09b42cd807f0aa6167c03381ef040a04ac1ab426d843e166a110c22104d90b9e16685a485cb0a9c2ca42dd82ba19aa132c0e101ca038c2c4858b04ca0234058403f83ce1664015803e85b70b3c2d242c780e600da03cc079047900fe0f2803e8447088c2cf42c581d21632161c5a5014f029c0f68079043e04ac1ca40b581fa02d413285a103e2169215fc21f0b3d090e071858c836f090c0db421181ca097405441eb843e07ac11e41838422060a15dc1f5055d0a9e03f8040850b09ec15341b7840606dc142426f85d609ba157c01d05c609e403dc07b06ad06e6167858281a7034c2d940d183720342151c58f0576166214cc66703b9)) (q (ReplayFast.packedGroup 6 0x140ce8003003a000420a8015000a06740018199082e0aac0cd8411080e067c20481750016103c0478012800700140ce800b0332102c00a840d0002105420b82ab05be000c207827d02fa0042002c00b081a0054002809d04fa00540008415002200b420b4005802a101c0008415000a003c2024005801600542038001082a0014207808f02fe05d40104005852a02640fb8337009600ec13e800480170064005801f080900860cf840880170a441fb8091001607dc2098201018e02fc0118028803f00542038001082a001c00740198002105400f8015080a0ab414b8407000e006417b8076803f013401a401d84f60cca00dc14f082100460088025082100461078323080e0adc13e828f00be05dc205806b047e00fa007c177023a1a241cc839701860e740c4833d03490026194827e80030bac03c816f007208a40a7802b00860aa418a831b061e0acc15a82b10c5e042c19782750c4e00bc00a8009002202c407b8191016603640a1819300c60004068800f0b8e17540d185d0801f003c17c804e8003000400d8067001e0764041401b8b9217640d185d28003006c167800f0002007c0758452803701f400d800f08ae07d42b1401b859602142e781f500cd004600482290c5e00e418a831b00860c3c085802f056609d4158814f056a00ac01b80110036000400e801f0ad2157412f8027059e0082013c4650406118a010c12f0ac5007e15b82ba803b159401081f90bb9006e01c80370056053c15a82b10452010c18782b30c5e09d418a831b0216006c017800900220adc0418021003a007c0ec8447040610fa00fc5590ae615ac2bb80d501ca01140a28149028215f200ec01f003a07d401380e500ae0d4c02e8080804f16ac06a80570cea17c41be8060804310dc1018432803b007c00e802700420aec2f4402785761802010c22704be03cc2fd8033069e0d5431a806d00820b840c38121026217f200ec5b9003a16d200fc05100de01a42dc801d84be16a2008c083003e082400886070b8217d400e860a80230164008825f0b7a180c304801d81aa0082008c5ad0bd617b406a80268013010c187832f002a08a43178039062a0c6c085802f0036189c15982750562082c0158037056e04ec00e80110bc6185c30286130b7e17cc02c8008803b053c05880f7032202cc06c819300c609dc00785e10bae0cfc2f240118276014c00880cd008e07d42ff85db01aa16ea008c01103ea007403d82e2802317fc00885ee80a704ec2ba85850ace15fc2ad856d01d2002612f8008809f113c22880870899011e04e806700020abc2b3402b808600dc01c82eb058208a4159802b04260752021c03705020a9201bc1a9008600dc11b8062808708dc14f826e807305b417581a9046a07a4180401781121052009c3210482016a003c19f033a00e40a7861b0666004c1978325085a109c138842b061e0c7c21881d90482010c130862b053a0f141e080bd01820f2c131816f085e0b7c1558017008e07f400382d4808707240e781cb085e0a4c214403980e2067401c814f0c36004c197832507fe0fe41fe8403008601cc200404380e20674197805300860c94027405380e200e40ce861b07f20cbc1928403029e0ffc187801307fa0fec12783c5017600f40b784008073067401c814f0c36004c1978325061e014c219843f087610e40b780730879014e0ce832f061a0a4417a819d065e0c94038804e807301d401c4043833a0cbc18782888073067401c814f0c36004c1978325083a106420d830f0842093c1e280bb007a05bc20f40398086083c0ce8053029e0ccc0098411002a09c42078039080d014e038819d00260cbc1928053002a0c3c203809d011205bc0d9800080e3067c0ce807081070864222400981aa05ec004406780ce10d200cc177010600640bc40838272028c348404181060292011c2ef004605ac0204091866a0a3417a408f881a0744207408981121012046c09903a60952039c32305be06b40508122800f01cc17f800681130474203406380c60c02043c29b036d01d60ce81aa80d7094c03a809b04a1014e03581bb00a501e619a8078810b02142bc82cb0af5021616681b8810301bc084407f8642048a03ec21d019e034c2fb403982ea00e2027c07705da077c027407985160cea03bc2ed060501d614182528073090404a8039049101c60da81b10202069a010c0210021019e03383f880d701f40294067812a108a032c62d04fa0c440c6406181d2041a02fc28f050900de11a82a0803f062c2c3401d806e007400f800080b303a407985ea80af007c037803280a301bc03485b4809f0a44184821700fa013a001c1d1018a000a027c217009e0852024c0950482074402d404784e618ac08c81fa807f00f4155845a807b0b7c15581cc807306140c0400b8522002a00ec01d04f100d6177815080630bbc09a4019812602e200bc2ab05be0b4a00ac1a102cd004e13e8332801b091409f82510062075c00a81c50382099c13580ff032202bc044800d035d0046072806a801f100c22180950849002e18682f48007074415e40018b4a163c2cd80010aa601c42cf400180160b24007800100061652000c59f001e002c164859b0072169c2d28001043e07b40328233002616741dd81bf0531003e00580390b4e00442c882d905ae169403f85950b3e) (q (ReplayFast.packedGroup 3 0xcb418f8325064e0ca420b841108120aac0ba804902fa0fda002c00304e2002c2068015080e000420a802d082e001413f800906660c441868409000e06740b8808d02ea00c404b809f002e072406d4005800210540018271005a105c005840d08160b7c01e83d30116001403f8410800b0004001827100160c9c0b9828f0019000e00d800500021054005840d0006103c120818e8007000c0498064800f00540008011082900160a784110642000c049800b081a00542038001082a001c032840f03c609040bb83c10792015406582b90d11000e003800b00021054001808f081e09341e480cb002a1a44203400380ca) (ReplayFast.packedGroup 0 0x5081e000c138800b081a00542038001082a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13141 : (runProg 5 (evenMask 217) (s13141,get4 s13141 0) p13141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h82 h84 h87 h93 h94 h99 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u29 := (R (R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84) u93 93)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u63 := (R (R (R (R (R Z4767 u12 12) u20 20) u76 76) u84 84) u127 127)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have u96 := (R (R (R (R (R Z4755 u12 12) u20 20) u32 32) u76 76) u84 84)
  have u120 := (R (R (R (R (R Z4765 u12 12) u20 20) u56 56) u76 76) u84 84)
  have u124 := (R (R (R (R (R Z4766 u12 12) u20 20) u60 60) u76 76) u84 84)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s13141 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1876,(R (R Z4745 u12 12) u76 76),(R (R Z7471 u80 80) u99 99)⟩,⟨Z387,(R u124 (R u112 Z2285 112) 124),(R Z6024 u116 116),Z387⟩,⟨(R u71 Z751 71),(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6432 u104 104),(R u71 Z751 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3488,(R (R Z6867 u99 99) u116 116),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z38 1),(R u7 Z1986 7),(R (R Z4779 u12 12) u76 76),(R u1 Z38 1)⟩,⟨(R Z492 u76 76),(R Z2453 u127 127),Z6172,(R Z492 u76 76)⟩,⟨Z935,(R u63 (R u57 Z3030 57) 63),Z6568,Z935⟩,⟨(R u124 (R u96 Z1433 96) 124),Z3613,Z6897,(R u124 (R u96 Z1433 96) 124)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u57 Z2086 57),(R (R Z4862 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u29 Z615 29),(R (R (R Z2608 u82 82) u116 116) u122 122),Z6252,(R u29 Z615 29)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z3317,Z6664,(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u65 Z1692 65),Z3707,(R Z7034 u116 116),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z322 71),Z2210,Z5483,(R u71 Z322 71)⟩,⟨Z705,(R (R (R Z2688 u20 20) u56 56) u60 60),(R (R Z6332 u80 80) u104 104),Z705⟩,⟨(R u7 Z1146 7),Z3378,(R Z6733 u80 80),(R u7 Z1146 7)⟩,⟨(R Z1790 u3 3),Z3801,Z7160,(R Z1790 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1921 u69 69) u117 117),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R (R (R Z7550 u82 82) u99 99) u116 116)⟩,⟨(R u65 Z415 65),Z2344,Z6040,(R u65 Z415 65)⟩,⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6448,(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1349,Z3505,Z6884,Z1349⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1993 7),(R (R Z4802 u12 12) u76 76),(R u65 Z63 65)⟩,⟨(R (R Z518 u3 3) u12 12),Z2507,Z6188,(R (R Z518 u3 3) u12 12)⟩,⟨(R (R Z942 u3 3) u20 20),(R u124 (R u121 Z3048 121) 124),(R Z6584 u104 104),(R (R Z942 u3 3) u20 20)⟩,⟨Z1553,Z3645,(R Z6902 u80 80),Z1553⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z2159 u46 46) u58 58),(R (R Z4904 u20 20) u84 84),(R Z270 u5 5)⟩,⟨(R (R Z650 u69 69) u93 93),Z2613,Z6272,(R (R Z650 u69 69) u93 93)⟩,⟨Z1082,Z3322,(R (R Z6684 u104 104) u116 116),Z1082⟩,⟨Z1712,Z3715,(R Z7066 u116 116),Z1712⟩⟩,⟨⟨(R u7 Z335 7),(R Z2237 u99 99),Z5964,(R u7 Z335 7)⟩,⟨(R u7 Z714 7),(R (R (R u53 Z2741 53) u54 54) u61 61),(R Z6368 u82 82),(R u7 Z714 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z3386,Z6745,(R (R Z1205 u20 20) u56 56)⟩,⟨Z1822,Z3833,(R (R Z7195 u80 80) u99 99),Z1822⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1925,(R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84),Z7622⟩,⟨(R u65 Z428 65),(R u126 (R u112 Z2388 112) 126),Z6068,(R u65 Z428 65)⟩,⟨(R u1 Z823 1),(R u121 Z2956 121),Z6472,(R u1 Z823 1)⟩,⟨Z1373,Z3548,Z6888,Z1373⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z2018 71),(R (R Z4808 u12 12) u76 76),(R u65 Z70 65)⟩,⟨(R (R Z541 u67 67) u76 76),(R u121 Z2535 121),(R Z6216 u104 104),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R u124 (R Z3120 u122 122) 124) u128 128),Z6620,(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z3653,(R Z6925 u99 99),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩⟩,⟨⟨(R Z295 u69 69),(R Z2183 u122 122),(R (R Z4913 u20 20) u84 84),(R Z295 u69 69)⟩,⟨Z654,Z2632,Z6292,Z654⟩,⟨(R (R Z1128 u82 82) u94 94),Z3353,(R Z6712 u116 116),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1729,Z3763,(R Z7111 u99 99),Z1729⟩⟩,⟨⟨(R u7 Z340 7),Z2242,Z5980,(R u7 Z340 7)⟩,⟨(R u7 Z722 7),(R u126 Z2815 126),(R Z6392 u82 82),(R u7 Z722 7)⟩,⟨(R u120 Z1224 120),Z3425,(R Z6764 u80 80),(R u120 Z1224 120)⟩,⟨Z1826,Z3868,(R Z7275 u99 99),Z1826⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1976 u104 104),(R (R Z4772 u12 12) u76 76),(R Z7842 u116 116)⟩,⟨Z484,Z2401,Z6124,Z484⟩,⟨(R u65 Z854 65),(R u121 Z2960 121),Z6492,(R u65 Z854 65)⟩,⟨Z1391,Z3568,Z6893,Z1391⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z2052 u48 48),(R (R Z4849 u12 12) u76 76),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z599,Z2564,(R Z6236 u80 80),Z599⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u126 Z3198 126),(R Z6644 u99 99),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z3690,(R Z6943 u80 80),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z2194,Z5031,(R u7 Z314 7)⟩,⟨(R (R Z699 u80 80) u94 94),Z2657,(R Z6312 u80 80),(R (R Z699 u80 80) u94 94)⟩,⟨(R u7 Z1139 7),Z3372,(R Z6724 u99 99),(R u7 Z1139 7)⟩,⟨Z1773,Z3784,(R Z7143 u116 116),Z1773⟩⟩,⟨⟨(R u7 Z344 7),(R u124 Z2276 124),Z6008,(R u7 Z344 7)⟩,⟨(R u71 Z745 71),(R u63 (R u53 Z2836 53) 63),Z6416,(R u71 Z745 71)⟩,⟨Z1288,Z3443,(R Z6811 u99 99),Z1288⟩,⟨Z1837,(R (R Z4739 u12 12) u76 76),(R (R Z7300 u80 80) u99 99),Z1837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u53 Z1879 53),(R (R Z4746 u12 12) u76 76),(R (R (R Z7472 u80 80) u99 99) u116 116)⟩,⟨(R u1 Z389 1),Z2310,Z6028,(R u1 Z389 1)⟩,⟨(R Z754 u80 80),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6436,(R Z754 u80 80)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z3498,(R Z6868 u99 99),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z39 1),(R u7 Z1987 7),(R (R Z4787 u12 12) u76 76),(R u1 Z39 1)⟩,⟨Z493,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R Z6176 u80 80),Z493⟩,⟨(R (R Z938 u3 3) u20 20),(R u57 Z3032 57),Z6572,(R (R Z938 u3 3) u20 20)⟩,⟨(R u29 Z1461 29),Z3620,Z6898,(R u29 Z1461 29)⟩⟩,⟨⟨Z267,(R u57 Z2095 57),(R (R Z4863 u12 12) u76 76),Z267⟩,⟨(R u29 Z618 29),(R (R (R Z2610 u82 82) u116 116) u122 122),Z6260,(R u29 Z618 29)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z3318,(R Z6668 u116 116),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u65 Z1694 65),Z3708,(R Z7051 u116 116),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z331 71),Z2213,Z5720,(R u71 Z331 71)⟩,⟨(R u7 Z707 7),(R (R (R Z2692 u20 20) u56 56) u60 60),(R Z6340 u80 80),(R u7 Z707 7)⟩,⟨(R u7 Z1148 7),Z3382,Z6735,(R u7 Z1148 7)⟩,⟨(R Z1791 u3 3),Z3806,(R Z7161 u116 116),(R Z1791 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z1922 u69 69) u117 117),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84),(R (R Z7564 u82 82) u116 116)⟩,⟨(R u65 Z418 65),(R u126 (R u112 Z2377 112) 126),(R Z6048 u82 82),(R u65 Z418 65)⟩,⟨Z811,(R (R (R u57 Z2948 57) u58 58) u61 61),Z6460,Z811⟩,⟨Z1358,Z3506,Z6885,Z1358⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1995 7),(R (R Z4803 u12 12) u76 76),(R u65 Z65 65)⟩,⟨(R Z519 u3 3),(R u57 Z2509 57),Z6200,(R Z519 u3 3)⟩,⟨(R Z943 u3 3),(R u121 Z3060 121),Z6592,(R Z943 u3 3)⟩,⟨(R u29 Z1564 29),Z3647,(R Z6910 u99 99),(R u29 Z1564 29)⟩⟩,⟨⟨Z287,(R (R Z2161 u46 46) u58 58),(R (R Z4905 u20 20) u84 84),Z287⟩,⟨(R (R Z651 u69 69) u93 93),Z2619,(R Z6276 u104 104),(R (R Z651 u69 69) u93 93)⟩,⟨Z1105,Z3326,(R Z6688 u104 104),Z1105⟩,⟨Z1723,Z3716,(R Z7069 u80 80),Z1723⟩⟩,⟨⟨(R u7 Z336 7),(R Z2239 u99 99),Z5968,(R u7 Z336 7)⟩,⟨(R u7 Z716 7),(R u126 (R u120 Z2809 120) 126),(R (R Z6376 u82 82) u99 99),(R u7 Z716 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z3388,(R Z6757 u99 99),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z1823,Z3840,(R (R Z7200 u80 80) u116 116),Z1823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1928,(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84),(R (R Z7821 u99 99) u116 116)⟩,⟨Z440,(R u126 (R u112 Z2390 112) 126),(R Z6076 u99 99),Z440⟩,⟨(R u65 Z849 65),(R u121 Z2957 121),(R Z6476 u104 104),(R u65 Z849 65)⟩,⟨Z1375,Z3550,Z6889,Z1375⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u71 Z2019 71),(R (R Z4838 u12 12) u76 76),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R (R Z543 u67 67) u76 76),(R u121 Z2541 121),Z6224,(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R Z6632 u99 99),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u96 Z1637 96),Z3656,(R Z6933 u80 80),(R u96 Z1637 96)⟩⟩,⟨⟨(R Z297 u69 69),(R Z2185 u122 122),(R (R Z4916 u20 20) u84 84),(R Z297 u69 69)⟩,⟨Z657,Z2634,(R Z6300 u80 80),Z657⟩,⟨(R u7 Z1132 7),Z3355,Z6713,(R u7 Z1132 7)⟩,⟨Z1753,Z3775,(R Z7116 u116 116),Z1753⟩⟩,⟨⟨(R u7 Z341 7),Z2244,Z5984,(R u7 Z341 7)⟩,⟨(R u7 Z723 7),(R u126 Z2816 126),(R Z6400 u82 82),(R u7 Z723 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z3427,(R (R Z6786 u80 80) u99 99),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z1827,Z3875,(R Z7281 u116 116),Z1827⟩⟩⟩,⟨⟨⟨Z35,Z1977,(R (R Z4774 u12 12) u76 76),Z35⟩,⟨(R Z487 u76 76),(R u63 Z2413 63),Z6136,(R Z487 u76 76)⟩,⟨(R u65 Z856 65),(R u121 Z2962 121),(R Z6508 u99 99),(R u65 Z856 65)⟩,⟨Z1393,Z3570,(R Z6894 u99 99),Z1393⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z2053 u56 56),(R (R Z4850 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u29 Z605 29),Z2576,(R Z6240 u82 82),(R u29 Z605 29)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z6648 u99 99) u116 116),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1659,Z3691,(R Z7016 u99 99),Z1659⟩⟩,⟨⟨(R u7 Z315 7),Z2196,(R (R Z5057 u20 20) u84 84),(R u7 Z315 7)⟩,⟨(R (R Z701 u80 80) u94 94),(R (R Z2663 u99 99) u116 116),(R Z6316 u80 80),(R (R Z701 u80 80) u94 94)⟩,⟨(R u7 Z1141 7),Z3373,Z6725,(R u7 Z1141 7)⟩,⟨(R Z1787 u3 3),Z3789,(R Z7152 u99 99),(R Z1787 u3 3)⟩⟩,⟨⟨(R u71 Z361 71),(R u112 Z2279 112),(R Z6012 u104 104),(R u71 Z361 71)⟩,⟨(R u71 Z746 71),(R u63 (R u53 Z2840 53) 63),Z6420,(R u71 Z746 71)⟩,⟨Z1302,Z3469,Z6817,Z1302⟩,⟨Z1839,(R (R Z4740 u12 12) u76 76),(R (R (R Z7404 u80 80) u82 82) u99 99),Z1839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1893 u5 5),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),(R (R Z7477 u80 80) u116 116)⟩,⟨(R u1 Z392 1),(R (R Z2316 u46 46) u61 61),Z6032,(R u1 Z392 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6440,(R (R Z779 u12 12) u32 32)⟩,⟨(R (R Z1337 u94 94) u122 122),Z3501,Z6871,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z41 1),(R u7 Z1990 7),(R (R Z4794 u12 12) u76 76),(R u1 Z41 1)⟩,⟨(R (R Z514 u3 3) u12 12),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z6180 u82 82),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z940 u3 3) u20 20),(R u124 (R u121 Z3046 121) 124),(R Z6576 u99 99),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z3642,(R Z6899 u116 116),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩⟩,⟨⟨(R Z268 u5 5),(R u121 Z2112 121),(R (R Z4868 u12 12) u76 76),(R Z268 u5 5)⟩,⟨(R Z621 u5 5),(R (R Z2611 u82 82) u122 122),Z6264,(R Z621 u5 5)⟩,⟨Z1076,Z3319,Z6672,Z1076⟩,⟨(R u65 Z1695 65),Z3712,Z7055,(R u65 Z1695 65)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z2222,Z5791,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u7 Z710 7),(R u53 Z2735 53),(R Z6348 u80 80),(R u7 Z710 7)⟩,⟨(R u7 Z1149 7),Z3384,(R Z6741 u99 99),(R u7 Z1149 7)⟩,⟨Z1818,Z3823,Z7162,Z1818⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1923 u69 69) u117 117),(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84),(R Z7612 u99 99)⟩,⟨(R u65 Z424 65),(R u126 Z2382 126),Z6052,(R u65 Z424 65)⟩,⟨(R u1 Z814 1),(R u121 Z2954 121),Z6464,(R u1 Z814 1)⟩,⟨Z1370,Z3545,(R Z6886 u80 80),Z1370⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1996 7),(R (R Z4804 u12 12) u76 76),(R u65 Z66 65)⟩,⟨Z538,(R u57 (R u53 Z2512 53) 57),(R Z6208 u99 99),Z538⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R Z6596 u116 116),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z3649,(R Z6915 u116 116),(R u63 (R u29 Z1566 29) 63)⟩⟩,⟨⟨Z293,(R (R Z2162 u46 46) u58 58),(R (R Z4910 u20 20) u84 84),Z293⟩,⟨Z652,Z2620,Z6284,Z652⟩,⟨(R (R Z1124 u82 82) u94 94),Z3328,(R Z6704 u116 116),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1724,Z3738,(R (R Z7075 u80 80) u99 99),Z1724⟩⟩,⟨⟨(R u7 Z338 7),(R Z2240 u99 99),(R Z5972 u80 80),(R u7 Z338 7)⟩,⟨(R u7 Z719 7),(R u126 (R u120 Z2812 120) 126),(R Z6380 u82 82),(R u7 Z719 7)⟩,⟨(R u96 Z1222 96),Z3390,Z6758,(R u96 Z1222 96)⟩,⟨Z1824,Z3854,(R (R Z7213 u82 82) u116 116),Z1824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1971 u104 104),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R Z7822 u99 99)⟩,⟨Z459,(R u126 Z2393 126),Z6100,Z459⟩,⟨(R u65 Z851 65),(R u121 Z2958 121),Z6484,(R u65 Z851 65)⟩,⟨Z1384,Z3551,Z6890,Z1384⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u71 Z2023 71),(R (R Z4839 u12 12) u76 76),(R (R Z163 u3 3) u12 12)⟩,⟨(R (R Z544 u67 67) u76 76),(R u121 Z2542 121),(R Z6228 u116 116),(R (R Z544 u67 67) u76 76)⟩,⟨Z1023,(R u126 (R u121 Z3156 121) 126),(R (R Z6636 u99 99) u104 104),Z1023⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z3663,(R (R Z6939 u80 80) u99 99),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z2187 u122 122),Z4961,(R u7 Z304 7)⟩,⟨Z663,Z2637,(R Z6304 u80 80),Z663⟩,⟨(R u7 Z1135 7),Z3357,Z6715,(R u7 Z1135 7)⟩,⟨Z1760,Z3780,(R Z7138 u99 99),Z1760⟩⟩,⟨⟨(R u7 Z342 7),(R u124 Z2271 124),Z5996,(R u7 Z342 7)⟩,⟨(R u7 Z725 7),(R u126 Z2818 126),Z6404,(R u7 Z725 7)⟩,⟨(R u57 Z1239 57),Z3428,(R Z6787 u80 80),(R u57 Z1239 57)⟩,⟨Z1828,Z3881,(R Z7290 u116 116),Z1828⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1981 7),(R (R Z4775 u12 12) u76 76),(R u1 Z36 1)⟩,⟨(R Z489 u76 76),(R u63 Z2420 63),Z6148,(R Z489 u76 76)⟩,⟨Z882,(R (R u121 Z2964 121) u122 122),(R Z6516 u104 104),Z882⟩,⟨Z1394,Z3589,Z6895,Z1394⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z2055 u48 48) u56 56),(R (R Z4853 u12 12) u76 76),(R (R Z190 u67 67) u84 84)⟩,⟨Z606,(R (R Z2581 u54 54) u58 58),Z6244,Z606⟩,⟨(R u53 (R u29 Z1041 29) 53),(R u64 (R u63 Z3220 63) 64),(R Z6652 u99 99),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u1 Z1663 1),Z3694,(R (R Z7020 u99 99) u116 116),(R u1 Z1663 1)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2198,(R (R Z5064 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z702 u80 80) u94 94),(R Z2665 u99 99),(R (R Z6324 u80 80) u99 99),(R (R Z702 u80 80) u94 94)⟩,⟨(R u7 Z1143 7),Z3375,Z6731,(R u7 Z1143 7)⟩,⟨(R Z1788 u3 3),Z3799,(R (R Z7153 u99 99) u104 104),(R Z1788 u3 3)⟩⟩,⟨⟨(R u71 Z363 71),(R u124 (R u112 Z2280 112) 124),Z6016,(R u71 Z363 71)⟩,⟨(R u71 Z748 71),(R u63 Z2842 63),(R Z6424 u99 99),(R u71 Z748 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3471,(R Z6822 u99 99),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1842,(R (R Z4741 u12 12) u76 76),(R (R Z7416 u80 80) u99 99),Z1842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1920 u69 69) u117 117),(R (R (R (R Z4752 u12 12) u20 20) u76 76) u84 84),(R (R Z7486 u80 80) u116 116)⟩,⟨(R u1 Z398 1),Z2332,Z6036,(R u1 Z398 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6444 u116 116),(R (R Z780 u12 12) u48 48)⟩,⟨Z1341,Z3503,(R Z6881 u116 116),Z1341⟩⟩,⟨⟨(R u65 Z62 65),(R u7 Z1992 7),(R (R Z4801 u12 12) u76 76),(R u65 Z62 65)⟩,⟨(R (R Z515 u3 3) u12 12),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6184,(R (R Z515 u3 3) u12 12)⟩,⟨(R (R Z941 u3 3) u20 20),(R u124 (R u121 Z3047 121) 124),Z6580,(R (R Z941 u3 3) u20 20)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z3644,Z6900,(R (R (R u29 Z1472 29) u30 30) u61 61)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z2157 u46 46) u58 58),(R (R Z4878 u12 12) u76 76),(R Z269 u5 5)⟩,⟨(R (R Z649 u69 69) u93 93),(R (R (R Z2612 u82 82) u116 116) u122 122),(R Z6268 u99 99),(R (R Z649 u69 69) u93 93)⟩,⟨Z1077,Z3321,(R Z6680 u104 104),Z1077⟩,⟨(R u65 Z1703 65),Z3713,(R Z7061 u99 99),(R u65 Z1703 65)⟩⟩,⟨⟨Z334,(R Z2236 u99 99),Z5956,Z334⟩,⟨(R u7 Z713 7),(R (R (R u53 Z2740 53) u54 54) u61 61),(R Z6352 u82 82),(R u7 Z713 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z3385,Z6742,(R (R Z1203 u20 20) u32 32)⟩,⟨Z1819,Z3830,(R Z7170 u116 116),Z1819⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1924,(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),(R Z7621 u116 116)⟩,⟨(R u65 Z427 65),(R u126 (R u112 Z2386 112) 126),Z6056,(R u65 Z427 65)⟩,⟨(R u1 Z817 1),(R u121 Z2955 121),(R Z6468 u99 99),(R u1 Z817 1)⟩,⟨Z1372,Z3547,(R Z6887 u82 82),Z1372⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1997 7),(R (R Z4807 u12 12) u76 76),(R u65 Z68 65)⟩,⟨(R (R Z540 u67 67) u76 76),(R u57 (R u53 Z2518 53) 57),Z6212,(R (R Z540 u67 67) u76 76)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),Z6600,(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z3651,Z6919,(R u63 (R u29 Z1568 29) 63)⟩⟩,⟨⟨(R Z294 u69 69),Z2177,(R (R Z4912 u20 20) u84 84),(R Z294 u69 69)⟩,⟨Z653,Z2623,(R Z6288 u116 116),Z653⟩,⟨(R (R Z1127 u82 82) u94 94),Z3351,Z6708,(R (R Z1127 u82 82) u94 94)⟩,⟨Z1726,Z3756,Z7106,Z1726⟩⟩,⟨⟨(R u7 Z339 7),(R Z2241 u99 99),(R Z5976 u82 82),(R u7 Z339 7)⟩,⟨(R u7 Z720 7),(R u126 (R u120 Z2813 120) 126),(R (R Z6384 u82 82) u104 104),(R u7 Z720 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z3422,(R Z6762 u116 116),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z1825,Z3866,(R Z7272 u99 99),Z1825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1974 u104 104),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R Z7840 u116 116)⟩,⟨Z473,(R u126 Z2394 126),Z6120,Z473⟩,⟨(R u65 Z853 65),(R u121 Z2959 121),(R Z6488 u116 116),(R u65 Z853 65)⟩,⟨Z1387,Z3563,Z6892,Z1387⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z2024 u99 99) u104 104),(R (R Z4841 u12 12) u76 76),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z545 u67 67),Z2560,Z6232,(R Z545 u67 67)⟩,⟨(R u29 Z1025 29),(R u126 Z3197 126),(R Z6640 u99 99),(R u29 Z1025 29)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z3689,(R Z6940 u80 80),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z2189,Z4997,(R u7 Z305 7)⟩,⟨Z683,Z2652,(R Z6308 u80 80),Z683⟩,⟨(R u7 Z1137 7),Z3359,(R Z6716 u80 80),(R u7 Z1137 7)⟩,⟨Z1761,Z3782,Z7139,Z1761⟩⟩,⟨⟨(R u7 Z343 7),(R u124 (R u112 Z2274 112) 124),(R Z6004 u99 99),(R u7 Z343 7)⟩,⟨(R u71 Z742 71),Z2825,Z6408,(R u71 Z742 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z3430,(R (R Z6799 u82 82) u99 99),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z1836,(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),(R Z7294 u80 80),Z1836⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1984 7),(R (R Z4778 u12 12) u76 76),(R u1 Z37 1)⟩,⟨(R Z490 u76 76),(R u112 Z2432 112),Z6168,(R Z490 u76 76)⟩,⟨(R Z885 u20 20),Z3018,Z6532,(R Z885 u20 20)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z3594,(R Z6896 u104 104),(R u124 (R u96 Z1427 96) 124)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z2083,(R (R Z4854 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u29 Z609 29),(R (R Z2585 u54 54) u58 58),Z6248,(R u29 Z609 29)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R u63 Z3231 63),(R Z6656 u104 104),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u1 Z1672 1),Z3696,(R Z7025 u116 116),(R u1 Z1672 1)⟩⟩,⟨⟨(R u71 Z320 71),Z2207,(R (R Z5065 u20 20) u84 84),(R u71 Z320 71)⟩,⟨(R (R Z704 u80 80) u94 94),Z2669,(R Z6328 u80 80),(R (R Z704 u80 80) u94 94)⟩,⟨(R u7 Z1145 7),Z3376,Z6732,(R u7 Z1145 7)⟩,⟨(R Z1789 u3 3),Z3800,(R (R Z7156 u99 99) u116 116),(R Z1789 u3 3)⟩⟩,⟨⟨(R u71 Z366 71),(R u124 Z2282 124),Z6020,(R u71 Z366 71)⟩,⟨(R u71 Z749 71),(R u63 Z2843 63),Z6428,(R u71 Z749 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3472,(R Z6863 u99 99),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1859,(R (R Z4742 u12 12) u76 76),(R (R Z7468 u80 80) u99 99),Z1859⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13141 ok13141)
