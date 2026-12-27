import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s32548 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457353) (lf 8191327255104513048646) (lf 155653)) (node (lf 1335331) (lf 981879282806915112) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 7896107283534492270646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 193520556818464) (lf 1103490769752735756) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 1035951066443415592) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1035940071326974010) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1103490772168654896) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 125353386082356) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 9371909854331165917228) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 9371900858127027437632) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 8191327223218675843084) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 131948912001031) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1026932871938015284) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711885001) (lf 8855419056655101018196) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 122056797306916) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3342681) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 131948911951912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 9150539923744552026166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876195) (lf 1103512760522489876) (lf 1876195) (lf 1876195))) (node (node (lf 11611021453) (lf 116557292929064) (lf 11611021453) (lf 11611021453)) (node (lf 4228243499) (lf 1035922479140732972) (lf 4228243499) (lf 4228243499)) (node (lf 13893214409) (lf 1080981565829988410) (lf 13893214409) (lf 13893214409)) (node (lf 17114718439) (lf 1103503967784779846) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 100059450884107) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 900819985864507444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 9371954901322555981888) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905708437720) (lf 828753600967917590) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 87971266199692) (lf 1116998270033264704) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161600707) (lf 1035945568885194804) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253801626) (lf 9150593984532266614870) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 111061815083046) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 123151745237032) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 9371954895824997842998) (lf 119310502109321) (lf 119310502109321)) (node (lf 134155788370116) (lf 16442933274) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1695889) (lf 1026915282100977708) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 1008900880973905964) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069697327304) (lf 1117018059967332410) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 974931) (lf 7010510420318724866056) (lf 974931) (lf 974931))) (node (node (lf 12282224791) (lf 1116992772206690358) (lf 12282224791) (lf 12282224791)) (node (lf 532533) (lf 119852807700532) (lf 532533) (lf 532533)) (node (lf 9076770979996205891734) (lf 8412679177889687191624) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203773386943) (lf 122055857782806) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829787) (lf 1144030862041055239) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115941660810297348) (lf 1080989262411497524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825498701911) (lf 8855464099248444571744) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522857) (lf 8191327243009885143088) (lf 3522857) (lf 3522857)))) (node (node (node (lf 581639) (lf 3506545) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1144019866924613690) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 16443015204) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 109960491499572) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 8412616112101741101100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 9371846814931498893376) (lf 14698602707) (lf 14698602707)) (node (lf 1108019663920054450) (lf 107761266884616) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805747849) (lf 117653516009479) (lf 10805747849) (lf 10805747849)) (node (lf 140200686117039) (lf 1116998268757737524) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709622509781) (lf 8265096220299510841420) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 118757993938976) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516225552) (lf 1117015860944044043) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 1026920777309962294) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202699612375) (lf 1103475376321282056) (lf 140202699612375) (lf 140202699612375)) (node (lf 3424567) (lf 14899675230) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 122060286967896) (lf 286739)) (node (lf 3422871587) (lf 1144008871808172072) (lf 3422871587) (lf 3422871587)) (node (lf 113812943986883) (lf 9150485880549023481910) (lf 113812943986883) (lf 113812943986883)) (node (lf 15101321377) (lf 1103466581033435156) (lf 15101321377) (lf 15101321377))) (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1144039658134208552) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 963886874261880890) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 134703463465030) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 126450682724363) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 8412724198492798189612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9002984002601856041108) (lf 8855401031261475225664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783959) (lf 8191029990041315360788) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698143899) (lf 136348770959418) (lf 14698143899) (lf 14698143899)) (node (lf 106115624206496) (lf 1144026463994478644) (lf 106115624206496) (lf 106115624206496)) (node (lf 1558297154224275530) (lf 9371954912317672259668) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 96768163708966) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 864791188308672552) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 8412679167994082541622) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007363) (lf 1103473178237517846) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 125353386082344) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 819749694074175532) (lf 7449600047) (lf 7449600047)) (node (lf 16174932169) (lf 1026940568519524410) (lf 16174932169) (lf 16174932169)) (node (lf 17114718383) (lf 16443490398) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295408773) (lf 954863182198259719) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 981884780365135924) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610110882003) (lf 9372026958916594040896) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905573990584) (lf 91269531746326) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 120957017686156) (lf 981894679258415176) (lf 120957017686156) (lf 120957017686156)) (node (lf 8338874188302428700867) (lf 1008926169741606964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853197) (lf 9371972927815693402198) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 8781650069469870669862) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 139646432919592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 9371981917422762115126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 134702523744288) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 100059182432267) (lf 1302663) (lf 1302663)) (node (lf 62125695639569) (lf 1116987273641410604) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069697294480) (lf 1144040757645852730) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 679987) (lf 91268592222216) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 105557411708939) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 131948912001076) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348821) (lf 8265123239698251857992) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203706269886) (lf 891813891624452122) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10671579287) (lf 1035945571099918422) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 1117019159478976564) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825364451415) (lf 9371981940512506298464) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 972881985465417790) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (node (lf 1333088032240467976) (lf 1026937269984591912) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 182524098150412) (lf 981894675969933370) (lf 182524098150412) (lf 182524098150412)) (node (lf 1108012517094375590) (lf 1103489671985922086) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805715081) (lf 116557292929076) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 8486421102795223040044) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 8265060184905422045248) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 118756383326216) (lf 2023543) (lf 2023543))) (node (node (lf 14563844233) (lf 119855827861562) (lf 14563844233) (lf 14563844233)) (node (lf 864796144030826654) (lf 963880277192015924) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904298930391) (lf 9150548943038434689100) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211529) (lf 93469494558756) (lf 3211529) (lf 3211529))) (node (node (lf 15100813471) (lf 1080990363735162982) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 1144014369366425654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140202699579599) (lf 1103489669972656136) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277119) (lf 8191246185913173721150) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 109955995041832) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 8265060179407863906358) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013431976714764448) (lf 1103475377126588436) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1400971) (lf 9060122635) (lf 1400971) (lf 1400971)) (node (lf 95119165653132) (lf 864785690750517292) (lf 95119165653132) (lf 95119165653132)) (node (lf 1827023) (lf 1035944469373550650) (lf 1827023) (lf 1827023)) (node (lf 17114734831) (lf 1103500668712976446) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 136348502523956) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 9371954890327439704108) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587207) (lf 8412697187890150195264) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 12349243412) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797005) (lf 900825487650652224) (lf 10805797005) (lf 10805797005)) (node (lf 5033730115) (lf 1026937269984591924) (lf 5033730115) (lf 5033730115)) (node (lf 122610379350219) (lf 9371981933915436531796) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 12349390886) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1035927976698888232) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 9371909859828724056118) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 1103500666028621846) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 136348502523944) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 8855256905078282829868) (lf 16040468655) (lf 16040468655)) (node (lf 13758963857) (lf 1144034160575987770) (lf 13758963857) (lf 13758963857)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856606773254) (lf 981884783385329718) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341787) (lf 1080963973643681844) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415303) (lf 8043735289215570313288) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826438225983) (lf 7305766419586253045782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228128799) (lf 1144024265575612488) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 1117012562409111604) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843421) (lf 9372062999808240975958) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 972878685991010346) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 1008911876090232872) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 954868679756480570) (lf 13893214411) (lf 13893214411)) (node (lf 13208400242012121219110) (lf 1103500666699710496) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695903) (lf 3892740107) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491159056) (lf 8412580083304722071596) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 7527172407557188288576) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 855785093397463048) (lf 2007251) (lf 2007251))) (node (node (lf 12416376981) (lf 109955995090955) (lf 12416376981) (lf 12416376981)) (node (lf 69823216705591) (lf 918839882200645684) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526963769431) (lf 8486511190180933402696) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 7305658338692754096160) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1144031962157006934) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 1144050653250650164) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202833862875) (lf 9372026979807314968678) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 999906881764573252) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 1008923970718318632) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 1080973869248479290) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040878251) (lf 1103503965637296166) (lf 16040878251) (lf 16040878251))) (node (node (lf 1319057) (lf 117653515960331) (lf 1319057) (lf 1319057)) (node (lf 12282388643) (lf 8265096202707324796972) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 9371864829330008408128) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 91268860657676) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139169) (lf 123154362794042) (lf 14564139169) (lf 14564139169)) (node (lf 9371810785588483047582) (lf 1035937872303685684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16711885015) (lf 8855473095452583051340) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 882806693040783396) (lf 3326217) (lf 3326217))) (node (node (lf 1581217) (lf 1144050653854679160) (lf 1581217) (lf 1581217)) (node (lf 47833655337027) (lf 7896071254737473241142) (lf 47833655337027) (lf 47833655337027)) (node (lf 9371954918371161194654) (lf 1103503963624030216) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195205) (lf 122058542137406) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 119852807651368) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 8043735279319965663286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778806307) (lf 1103490770289606676) (lf 6778806307) (lf 6778806307))) (node (node (lf 9887797105876965343236) (lf 9060122664) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 963864884029063212) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 981902372551442490) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 1103503967650562116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678052057092) (lf 139647037456436) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 100617327796375) (lf 9372026947921477763116) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 9371927879724791709760) (lf 48934106488855) (lf 48934106488855)) (node (lf 25233924214) (lf 108861583835156) (lf 25233924214) (lf 25233924214))) (node (node (lf 14832328845) (lf 981890281211904064) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 1144030862041055284) (lf 13624713411) (lf 13624713411)) (node (lf 122610245001371) (lf 8486484176279750525014) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 107763280150566) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 112155286781992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 8855419040162426601526) (lf 13490512009) (lf 13490512009)) (node (lf 1603336999258325028) (lf 1103473178505953306) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187979) (lf 94561490010123) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 918828887084318764) (lf 12819226791) (lf 12819226791)) (node (lf 16175079625) (lf 1117015860944044090) (lf 16175079625) (lf 16175079625)) (node (lf 24696987696) (lf 87970057289736) (lf 24696987696) (lf 24696987696))) (node (node (lf 84023517546408279781031942) (lf 1026920779927552054) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834533905444192282) (lf 109955995090996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122609976533143) (lf 9150539933640156676168) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884026638398) (lf 107762206408726) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375596059) (lf 981901276059746388) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692805) (lf 1080987063388209204) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826911) (lf 8486529214475047567450) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 12349472816) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 954873077803057192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 1026926274868150330) (lf 14698537163) (lf 14698537163)) (node (lf 127008828350631) (lf 1103486373316771876) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 105557411659787) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 7527172396562072010796) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 8265042170506912530496) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 972878683709308936) (lf 2023603) (lf 2023603))) (node (node (lf 14563942551) (lf 112159514787898) (lf 14563942551) (lf 14563942551)) (node (lf 96114251527134608588390430) (lf 1008911876090232884) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526426865737) (lf 9150620998433449492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 104464342564896) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293663) (lf 1117012563415990362) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907571875973) (lf 954863182198292534) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025162911) (lf 1103464381204840456) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506485) (lf 13289062470) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205152083120300038) (lf 3506553) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 1008926169741606952) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 963882476215304250) (lf 13758931085) (lf 13758931085)) (node (lf 15973761194) (lf 1103500667370799146) (lf 15973761194) (lf 15973761194))) (node (node (lf 1812111379) (lf 119856096297012) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 9150539918246993887276) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 8412670166292385923136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 882806691430170636) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878685320429716) (lf 125351036928011) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362477601) (lf 954875276826345524) (lf 4362477601) (lf 4362477601)) (node (lf 16711885013) (lf 9150548947436481200212) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 108862657576996) (lf 3260685) (lf 3260685))) (node (node (lf 15101075617) (lf 864785690750451752) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 8486367065097252634678) (lf 56630687899719) (lf 56630687899719)) (node (lf 1843297) (lf 1103472078054785036) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 118760409858116) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 118760544075846) (lf 286725)) (node (lf 2617548835) (lf 1008900880973791272) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 8043681236124437119030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193520556769312) (lf 1103500665357533196) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1117015860944044072) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1080976068271767610) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 1103500667773452336) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 125351036878859) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 8265123224305089069100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510330671253) (lf 8043744292016778559552) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 118756651761676) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404224882845061103626) (lf 136347495383047) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 869299194036617376) (lf 1035940071326974004) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9150593986187843240136) (lf 8412724220483030745172) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3260687) (lf 130852890460196) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 136347495333928) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9371900852629469298742) (lf 1646665) (lf 1646665)) (node (lf 15369789635) (lf 1103466581167652886) (lf 15369789635) (lf 15369789635))) (node (node (lf 13758505101) (lf 117656804573224) (lf 13758505101) (lf 13758505101)) (node (lf 7449468971) (lf 1080958476085526572) (lf 7449468971) (lf 7449468971)) (node (lf 15101190349) (lf 1117010363385823290) (lf 15101190349) (lf 15101190349)) (node (lf 16040911055) (lf 16443293766) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220741) (lf 100064886734902) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651826838) (lf 918834384642424884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 9371972915721065496640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437688) (lf 7305658333195195957270) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120957017735316) (lf 1144019867529101376) (lf 120957017735316) (lf 120957017735316)) (node (lf 15235342531) (lf 1080981565829988404) (lf 15235342531) (lf 15235342531)) (node (lf 990912328639266970) (lf 9371954913417183887446) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 8191327237512327004198) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 125351036928040) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270217) (lf 9371972910223507357750) (lf 14564270217) (lf 14564270217)) (node (lf 134155788370084) (lf 1103472079396962336) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1302667) (lf 1035922479140667399) (lf 1302667) (lf 1302667)) (node (lf 62125695672361) (lf 1026915279751823404) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008919579920498832) (lf 1144039658134208570) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 974899) (lf 7305658325498614562824) (lf 974899) (lf 974899))) (node (node (lf 14429708439) (lf 1116992772475125814) (lf 14429708439) (lf 14429708439)) (node (lf 532525) (lf 123151745237044) (lf 532525) (lf 532525)) (node (lf 9076798002144061472918) (lf 8486466154184659615816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204243271902) (lf 91269800181786) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805829783) (lf 981902375571374166) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 1117018059967332404) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690001951) (lf 9150612004428334268512) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162411) (lf 118759067680816) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 963886874261880872) (lf 26940786663433) (lf 26940786663433)) (node (lf 182524098199620) (lf 918844280247222330) (lf 182524098199620) (lf 182524098199620)) (node (lf 1108016365720846534) (lf 1103475378334548006) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9731940489) (lf 112155286732811) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 9150485875051465343020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 7822338327135587500096) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 8191246156226359771144) (lf 2040053) (lf 2040053))) (node (node (lf 12416458901) (lf 117656804573242) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117023) (lf 1144019866924613684) (lf 140200686117023) (lf 140200686117023)) (node (lf 119311441764553) (lf 9150539935839179931724) (lf 119311441764553) (lf 119311441764553)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))) (node (node (lf 1297089473536073744) (lf 1144037459715145824) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 8412670172896167502018) (lf 1035927976698921014) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610245099679) (lf 1103478674856214536) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473719) (lf 15973417070) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 130856380121176) (lf 548883)) (node (lf 6644097059) (lf 100059182432296) (lf 6644097059) (lf 6644097059)) (node (lf 118210990497987) (lf 9371846809433940754486) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101305049) (lf 1103469879568367636) (lf 15101305049) (lf 15101305049))) (node (node (lf 614411) (lf 3473791) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 1144040757645852712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 981901273039798330) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 134704671424600) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013756563) (lf 126453166161972) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 8486511174787770613804) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002017000365523092) (lf 9150548936441364922432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 90169885884436) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111123) (lf 139646432919559) (lf 14698111123) (lf 14698111123)) (node (lf 106115221553312) (lf 963886874261880884) (lf 106115221553312) (lf 106115221553312)) (node (lf 1558297154224275482) (lf 9150611997831264501844) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 891813892429758502) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 954863182198259752) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 8486466144289054965814) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007331) (lf 134702523662358) (lf 15504007331) (lf 15504007331))) (node (node (lf 13758734477) (lf 125353654517800) (lf 13758734477) (lf 13758734477)) (node (lf 11879702699) (lf 7084369473998944649260) (lf 11879702699) (lf 11879702699)) (node (lf 16175079631) (lf 1035947767908483130) (lf 16175079631) (lf 16175079631)) (node (lf 140203773452495) (lf 16443621486) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 954863185621057590) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1008906378532012084) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 9372062987713613070400) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007261) (lf 891813891356016662) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1026940568519524404) (lf 1613893) (lf 1613893)) (node (lf 1810651) (lf 8855473100950141190230) (lf 1810651) (lf 1810651)) (node (lf 3359011) (lf 130853024677926) (lf 3359011) (lf 3359011)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 918839882200645672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175202411205714526218) (lf 9372062982216054931510) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029808365639) (lf 1103486373048336416) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433735) (lf 100064886702132) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1144008871808286764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069563076752) (lf 1117024657037197370) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1666396739890462770) (lf 8781397851398063046664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 105562444922938) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956091) (lf 136347495383092) (lf 69823350956091) (lf 69823350956091)) (node (lf 48934106603593) (lf 8486484168583169130568) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148553160883421374) (lf 972878684917268506) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819095707) (lf 1080981567373705302) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1144040757645852724) (lf 125907840311491) (lf 125907840311491)) (node (lf 105785658223678075989245982) (lf 9372063005305799114848) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178801) (lf 999903583229689918) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1035944469373550632) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 1008916274136809530) (lf 13758980293) (lf 13758980293)) (node (lf 1108016365720617126) (lf 1103490771497566246) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879456905) (lf 116553870114827) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8855355984270085161004) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 8412634137495366893632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523817079) (lf 122054918258696) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139157) (lf 119852807700491) (lf 14564139157) (lf 14564139157)) (node (lf 1144019871287656622) (lf 981894675969933364) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101272279) (lf 8412724216084984234060) (lf 15101272279) (lf 15101272279)) (node (lf 3227913) (lf 7231916400593078714404) (lf 3227913) (lf 3227913))) (node (node (lf 12953329823) (lf 1117019160485757030) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172895966150788) (lf 7379562420672666271798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699579551) (lf 1103490769484300296) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309887) (lf 108864402407486) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 112155286732840) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 8412634131997808754742) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859683) (lf 134702523645972) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 117656804573195) (lf 1663115) (lf 1663115)) (node (lf 96768634421388) (lf 900814488306352172) (lf 96768634421388) (lf 96768634421388)) (node (lf 1958095) (lf 1080980466318344250) (lf 1958095) (lf 1958095)) (node (lf 16175194319) (lf 16443228222) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801122323) (lf 136347495333899) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107859607) (lf 9150611975841031946284) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 8486484164185122619456) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372063017957162926262) (lf 104463537258516) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14832378011) (lf 954868683447631936) (lf 14832378011) (lf 14832378011)) (node (lf 5033746499) (lf 1035944469373550644) (lf 5033746499) (lf 5033746499)) (node (lf 121510733439179) (lf 9372062998708729348180) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 8191210143922015158310) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 1144014369366392872) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125765) (lf 8265123229802647207990) (lf 119310502125765) (lf 119310502125765)) (node (lf 55531981545509) (lf 1103503964563554326) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 647185) (lf 136348770959400) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 9371765739143089799212) (lf 11745452199) (lf 11745452199)) (node (lf 16175079629) (lf 1026943867054456890) (lf 16175079629) (lf 16175079629)) (node (lf 24696987758) (lf 8191029983444245594120) (lf 24696987758) (lf 24696987758))) (node (node (lf 10256777031044682629126) (lf 981884783653765174) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840795) (lf 1116992771199516724) (lf 3959840795) (lf 3959840795)) (node (lf 119311441649815) (lf 8265096218100487585864) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640414) (lf 7969849206241004863510) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375612447) (lf 1117004866834595916) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 1144034160575987764) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 8412724223781565628506) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 12349423658) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 1026926274868150312) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 963875879145439290) (lf 13758980291) (lf 13758980291)) (node (lf 13208400238163494748198) (lf 1103503965234642976) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695919) (lf 9328607284) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 8486367059599694495788) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933443) (lf 7822320312737077985344) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219))) (node (node (lf 14563860629) (lf 109960491499578) (lf 14563860629) (lf 14563860629)) (node (lf 69823216705567) (lf 954868679756480564) (lf 69823216705567) (lf 69823216705567)) (node (lf 66526426882121) (lf 9150593976835685220424) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 8191102054232423186464) (lf 3227907) (lf 3227907))) (node (node (lf 14966841503) (lf 1144031962425442390) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 864791188308705334) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025195679) (lf 9372063014101892137072) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375413) (lf 13154844740) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 1026938369496236072) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1117002666804314170) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040681643) (lf 16443031590) (lf 16040681643) (lf 16040681643))) (node (node (lf 1450129) (lf 119852807651335) (lf 1450129) (lf 1450129)) (node (lf 12282388627) (lf 8412670155297269645356) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 93467883945996) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139145) (lf 123151745237003) (lf 14564139145) (lf 14564139145)) (node (lf 1144019320927797406) (lf 1080973869248479284) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101272277) (lf 8043744303011894837332) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 12349374500) (lf 3178765) (lf 3178765))) (node (node (lf 1843361) (lf 94561490010152) (lf 1843361) (lf 1843361)) (node (lf 56629748359235) (lf 8043645207327418089526) (lf 56629748359235) (lf 56629748359235)) (node (lf 9371954918371161129118) (lf 16442785800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162439) (lf 130854635290686) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 123151745187880) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 8265096208204882935862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913024067) (lf 1103500665894404116) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017446539126980612) (lf 9328558120) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 981879282806980652) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1008923970718318650) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 16443277380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645083369476) (lf 139646432870411) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 9372062976718496792620) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 8412724209487914467392) (lf 52232641470535) (lf 52232641470535)) (node (lf 206716307161176) (lf 8191327227616722354196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805747853) (lf 1008911878707740736) (lf 10805747853) (lf 10805747853)) (node (lf 14161584323) (lf 981902372551442484) (lf 14161584323) (lf 14161584323)) (node (lf 120410684874907) (lf 8855419057754612645974) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 7969885243834116915238) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642884) (lf 116553870164008) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125705) (lf 9150566945342316298294) (lf 119310502125705) (lf 119310502125705)) (node (lf 1603336999258325028) (lf 1103486372645683226) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187975) (lf 94567328546860) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 954857684640153644) (lf 16040452263) (lf 16040452263)) (node (lf 15101141137) (lf 1144037459110920250) (lf 15101141137) (lf 15101141137)) (node (lf 16175194289) (lf 6125057697579801018376) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671546515) (lf 1035927978913873974) (lf 10671546515) (lf 10671546515)) (node (lf 532539) (lf 112155286782004) (lf 532539) (lf 532539)) (node (lf 9076798002144061571270) (lf 9371900862525073948744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310388959) (lf 108861718052886) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112407) (lf 1008922873824018516) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1117015860944044084) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 9371972930014716657754) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 104465416306736) (lf 3408169) (lf 3408169)))) (node (node (node (lf 73735) (lf 3441009) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 1026930672914726952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698504387) (lf 1035933474257109050) (lf 14698504387) (lf 14698504387)) (node (lf 135805726941383) (lf 1103489671851704356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 105562444922932) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 7822320301741961707564) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 8412616123096857378880) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 999900281473581064) (lf 1859795) (lf 1859795))) (node (node (lf 12416376969) (lf 116557292929082) (lf 12416376969) (lf 12416376969)) (node (lf 106115691372719) (lf 1026926274868150324) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526963769417) (lf 9371981927318366765128) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 107762877497376) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293649) (lf 1144034161180262490) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377247941) (lf 963870381587251254) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202833862863) (lf 1103469878763061256) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522869) (lf 13557497930) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 1026940568519524392) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 981896874993221690) (lf 14832738445) (lf 14832738445)) (node (lf 15973564586) (lf 16443064362) (lf 15973564586) (lf 15973564586))) (node (node (lf 1812127763) (lf 123154362794036) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 9371900847131911159852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 8486457142587358347328) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798647) (lf 12349177868) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878684649324680) (lf 126452897726522) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691389105) (lf 963882476215304244) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904298930377) (lf 9371909876321398472788) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 111061680865316) (lf 3293453) (lf 3293453))) (node (node (lf 12953329809) (lf 918828887084204072) (lf 12953329809) (lf 12953329809)) (node (lf 56630687883331) (lf 8855301946572114755638) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018337) (lf 1103473177566429196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 122058944790596) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 122059079008326) (lf 548869)) (node (lf 2885984291) (lf 1026915279751708712) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 8265042165009354391606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101321437) (lf 16442818572) (lf 15101321437) (lf 15101321437))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1035953265466703912) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1117004865827602490) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 16443113520) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403111059) (lf 125353654517812) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 8855419034664868462636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406084) (lf 8265105220901695832128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 122055186694156) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368998033136959498) (lf 136348502523962) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115624272048) (lf 1080976068271767604) (lf 106115624272048) (lf 106115624272048)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 93469628776486) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 29140078370853) (lf 139646432870440) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 8043744286519220420662) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 1103469879702585366) (lf 15369789603) (lf 15369789603))) (node (node (lf 11610988677) (lf 119855827861544) (lf 11610988677) (lf 11610988677)) (node (lf 4228243495) (lf 1116987273641361452) (lf 4228243495) (lf 4228243495)) (node (lf 16174932173) (lf 1144031961552699450) (lf 16174932173) (lf 16174932173)) (node (lf 16040911023) (lf 16443326538) (lf 16040911023) (lf 16040911023))) (node (node (lf 1745045) (lf 864791193073483830) (lf 1745045) (lf 1745045)) (node (lf 9076653868811560468630) (lf 954863182198259764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 8855473088855513284672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 7969741119849947774998) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120957017735308) (lf 954873081225707592) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161633475) (lf 1117010363385823284) (lf 14161633475) (lf 14161633475)) (node (lf 15101305051) (lf 8855464093750886432854) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 118758396592166) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 131948912001064) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972888033719779464) (lf 8855473083357955145782) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1099004218327990436) (lf 1103473178908606496) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433739) (lf 1144008871808172039) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 1035922479140782124) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080977173958426768) (lf 1080990361923141690) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 811091) (lf 7969741112153366380552) (lf 811091) (lf 811091))) (node (node (lf 14429905047) (lf 1144014369970962486) (lf 14429905047) (lf 14429905047)) (node (lf 434221) (lf 125351036928052) (lf 434221) (lf 434221)) (node (lf 9076798001593970114710) (lf 9150548940839411433544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204243271870) (lf 855785094605422618) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819112095) (lf 1008923973335646294) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 1144039658134208564) (lf 117111478853827) (lf 117111478853827)) (node (lf 69825498701903) (lf 9371972933313251541088) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 882809992917844030) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 981901273039798312) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495237412451287052) (lf 954873077803057210) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108016365720846502) (lf 134702523793446) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 112159514787892) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 9371846803936382615596) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 108860778528776) (lf 2007269) (lf 2007269))) (node (node (lf 14563942549) (lf 117653516009483) (lf 14563942549) (lf 14563942549)) (node (lf 140200551833775) (lf 918844280247222324) (lf 140200551833775) (lf 140200551833775)) (node (lf 14564384981) (lf 8265105227498765598796) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 7969741127546529169444) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 1035953267949748324) (lf 1319071) (lf 1319071)) (node (lf 7822338331541218279556) (lf 1080963973643714614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140202699612367) (lf 134702523547656) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522871) (lf 107764890763326) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3490125) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 3892740136) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007083520195) (lf 7822338321638029361206) (lf 127007083520195) (lf 127007083520195)) (node (lf 15101304993) (lf 1103472078591655956) (lf 15101304993) (lf 15101304993))) (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 96768634470564) (lf 819749693805723692) (lf 96768634470564) (lf 96768634470564)) (node (lf 1695947) (lf 1008922871206674490) (lf 1695947) (lf 1695947)) (node (lf 13503521126143398363182) (lf 134705074077790) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 131950724382772) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 8855446056262632734764) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 9371909865326282195008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 7305658332095684329492) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194820755) (lf 139647037456442) (lf 120407194820755) (lf 120407194820755)) (node (lf 1597507) (lf 981901273039798324) (lf 1597507) (lf 1597507)) (node (lf 1558297154224209946) (lf 9371972926716181774420) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 972878685722574886) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 963870381587218472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061188665412) (lf 8855401025763917086774) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1859779) (lf 1103489670912180246) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 126452897726504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 8264961094718503436332) (lf 11879702695) (lf 11879702695)) (node (lf 15101173961) (lf 1080983764853276730) (lf 15101173961) (lf 15101173961)) (node (lf 140203773452463) (lf 76974940848136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832446984211) (lf 954863185889493046) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711688377) (lf 1026920777309929524) (lf 16711688377) (lf 16711688377)) (node (lf 122610110881991) (lf 8043699260418551283784) (lf 122610110881991) (lf 122610110881991)) (node (lf 1999068) (lf 999900282413105174) (lf 1999068) (lf 1999068))) (node (node (lf 2214846491) (lf 1035937874518523976) (lf 2214846491) (lf 2214846491)) (node (lf 46734143692867) (lf 1035947767908483124) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101305045) (lf 9150621006130030886998) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 96768432144426) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 954868679756480552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 900825483422728250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 56631493189671) (lf 1103489671583268896) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695879) (lf 3892740103) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 7822284272944942678060) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 1144046255204073530) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7969786148149640167432) (lf 2023669) (lf 2023669))) (node (node (lf 10805764245) (lf 109955995090951) (lf 10805764245) (lf 10805764245)) (node (lf 35738356211759) (lf 139646432919604) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426882133) (lf 9150566955237920948296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 12349292570) (lf 3162371) (lf 3162371))) (node (node (lf 14966579355) (lf 1080981567642140758) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1117024657037197364) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025195735) (lf 8855473108646722584676) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 12752191550) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134925950981) (lf 3252619) (lf 40134925950981) (lf 40134925950981)) (node (lf 90067113590792198824411146) (lf 1117009263874179112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738507) (lf 1026930672914726970) (lf 14832738507) (lf 14832738507)) (node (lf 9076870067985174806694) (lf 1103492970520854566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187977) (lf 116557561364532) (lf 1187977) (lf 1187977)) (node (lf 3959873587) (lf 9371864818334892130348) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 8486421113790339317824) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 130851011411976) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458889) (lf 119856096297018) (lf 12416458889) (lf 12416458889)) (node (lf 1144019871287656606) (lf 1008916274136809524) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 136903762043081) (lf 9150593979034708475980) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260681) (lf 7969786163542802956324) (lf 3260681) (lf 3260681))) (node (node (lf 15100813471) (lf 1117019160754192486) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167501956) (lf 7527136373262611120182) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9371954918371161194702) (lf 1103492968507588616) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3350935) (lf 8191327250706466537534) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 116553870114856) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 9150503894947532996662) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913040483) (lf 1103486372243030036) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 136348502523915) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 918828887084269612) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1117009263874179130) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 1103490773510832196) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801122309) (lf 136348770959412) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 9371972904725949218860) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 8855419045659984740416) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 107762072190996) (lf 2039929) (lf 2039929))) (node (node (lf 10403094669) (lf 963875882433953856) (lf 10403094669) (lf 10403094669)) (node (lf 6644359235) (lf 1080980466318344244) (lf 6644359235) (lf 6644359235)) (node (lf 122610245066955) (lf 8265123247394833252438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 104464745218086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 105557411708968) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 8412697182392592056374) (lf 110514274869385) (lf 110514274869385)) (node (lf 195719848542276) (lf 16442900502) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 385055) (lf 139647037456424) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 864785690750566444) (lf 12819226795) (lf 12819226795)) (node (lf 15101173905) (lf 1035951066443415610) (lf 15101173905) (lf 15101173905)) (node (lf 202317723713584) (lf 82472499068936) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256777044238822162438) (lf 1008906381149601846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959775259) (lf 1144014369366392884) (lf 3959775259) (lf 3959775259)) (node (lf 122609976631495) (lf 8412670170690432434248) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640382) (lf 8191210135125922136086) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2080595991) (lf 963886877550231636) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1026943867054456884) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810645) (lf 8486511200076538052698) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 118758665027626) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 1144019866924613672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698520779) (lf 981890277923356730) (lf 14698520779) (lf 14698520779)) (node (lf 13208400242012120989734) (lf 16442982432) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7600842271574581133446) (lf 105557411659783) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 9150449846254446313516) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 7896107289032050409536) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 891813890416492552) (lf 2023651) (lf 2023651))) (node (node (lf 10805764233) (lf 112155286781959) (lf 10805764233) (lf 10805764233)) (node (lf 69823216672799) (lf 963875879145439284) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287332425) (lf 9371954905720602493000) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 91270202834976) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 1008926172627337306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 900819985864540214) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025162959) (lf 1103458883646619656) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391797) (lf 909835988728627270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452195) (lf 1035945568885194792) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 1144024264971190330) (lf 121509793849485) (lf 121509793849485)) (node (lf 15235375275) (lf 134702523826218) (lf 15235375275) (lf 15235375275))) (node (node (lf 1204243) (lf 119855827861556) (lf 1204243) (lf 1204243)) (node (lf 100067571941522) (lf 8486457131592242069548) (lf 100067571941522) (lf 100067571941522)) (node (lf 1531272257522516036) (lf 8043735284817523802176) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800663) (lf 7231916387398939181068) (lf 8523800663) (lf 8523800663))) (node (node (lf 828750302433935496) (lf 123154631229498) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581121) (lf 1117002666804314164) (lf 1581121) (lf 1581121)) (node (lf 136903762026697) (lf 8265105231896812109908) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 104464611000356) (lf 3195149) (lf 3195149))) (node (node (lf 12953329809) (lf 819749693805658152) (lf 12953329809) (lf 12953329809)) (node (lf 47834058006599) (lf 8265006136212335362102) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371954918370892693662) (lf 1103512759717183496) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211591) (lf 7969885260326791331908) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 125351036878888) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 8412670160794827784246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913024035) (lf 1103503964429336596) (lf 6913024035) (lf 6913024035))) (node (node (lf 9887797121270329483274) (lf 9060171816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449485359) (lf 1008900880973856812) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1026938369496236090) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735759) (lf 1103512763743715396) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220755) (lf 139647305891892) (lf 1220755) (lf 1220755)) (node (lf 7010591510958326464662) (lf 100059450884148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 8486511185782886891584) (lf 47834326425623) (lf 47834326425623)) (node (lf 25233924184) (lf 87970996813846) (lf 25233924184) (lf 25233924184))) (node (node (lf 14832377997) (lf 1008911878976176192) (lf 14832377997) (lf 14832377997)) (node (lf 15235326147) (lf 1008923970718318644) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253867210) (lf 9150566962934502342742) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195163) (lf 8191246172719034187814) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 117653516009512) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 8412724203990356328502) (lf 14564270277) (lf 14564270277)) (node (lf 195719848296484) (lf 1103489671180615706) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1302673) (lf 94561892663307) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 963864884029112364) (lf 16040583343) (lf 16040583343)) (node (lf 16174882961) (lf 1035953265466703930) (lf 16174882961) (lf 16174882961)) (node (lf 16175186096) (lf 7969732104954111623176) (lf 16175186096) (lf 16175186096))) (node (node (lf 12282159251) (lf 1035927979182309430) (lf 12282159251) (lf 12282159251)) (node (lf 483381) (lf 116553870164020) (lf 483381) (lf 483381)) (node (lf 8191327264458147414166) (lf 8043744296414825070664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310388927) (lf 8191327228716233981974) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596055) (lf 1035944471588290644) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 1144037459110920244) (lf 55531042021381) (lf 55531042021381)) (node (lf 69825498701915) (lf 8855473103149164445786) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424553) (lf 7453367408067613327408) (lf 3424553) (lf 3424553)))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 1035937872303685672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1080969471201902650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941351) (lf 1103490771363348516) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 109960223064116) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 8043681230626878980140) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 8486403099391829803072) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 12349145096) (lf 1859763) (lf 1859763))) (node (node (lf 14563860617) (lf 116553870163979) (lf 14563860617) (lf 14563860617)) (node (lf 106115691372703) (lf 1035933474257109044) (lf 106115691372703) (lf 106115691372703)) (node (lf 12691792317210438565960) (lf 9372062992111659581512) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3449251) (lf 108862389141536) (lf 3449251) (lf 3449251))) (node (node (lf 1297071879269629968) (lf 1035951068658057312) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 117111747289221) (lf 981884780365168694) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202833862815) (lf 1103472077786349576) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359031) (lf 999917876880851032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 1117012562409111592) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1008918473160097850) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15168258218) (lf 1103486374122078256) (lf 15168258218) (lf 15168258218))) (node (node (lf 10134659219) (lf 123154631229492) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 8855392024062220468288) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 107761535320076) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320429704) (lf 126450682773515) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389089) (lf 981896874993221684) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101272265) (lf 8412697198885266473044) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 8191327236412815376420) (lf 3162383) (lf 3162383))) (node (node (lf 15101075617) (lf 954857684640038952) (lf 15101075617) (lf 15101075617)) (node (lf 56630687948871) (lf 9150449851752004452406) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520556818520) (lf 1103478675124649996) (lf 193520556818520) (lf 193520556818520)) (node (lf 3342663) (lf 130855037943876) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286731) (lf 3195211) (lf 118760812511306) (lf 286731)) (node (lf 2886000675) (lf 1116987273641295912) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8486403093894271664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321433) (lf 1103464382010146836) (lf 15101321433) (lf 15101321433))) (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1117018059967332392) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1144026463994478650) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574799) (lf 134702926594110) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 126452897726516) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 9150566939844758159404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406036) (lf 8412679173491640680512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 130851279847436) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579283) (lf 136347495383051) (lf 10671579283) (lf 10671579283)) (node (lf 106115624272032) (lf 1117004865827602484) (lf 106115624272032) (lf 106115624272032)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7969786164642314584102) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 100059450884136) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 8265105215404137693238) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892579) (lf 1103472078725873686) (lf 1892579) (lf 1892579))) (node (node (lf 13758472325) (lf 123154362794024) (lf 13758472325) (lf 13758472325)) (node (lf 7449468967) (lf 1144008871808237612) (lf 7449468967) (lf 7449468967)) (node (lf 15101190345) (lf 1008926169741606970) (lf 15101190345) (lf 15101190345)) (node (lf 17114718415) (lf 16443441240) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408773) (lf 900819990092513334) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 963870381587218484) (lf 12953526455) (lf 12953526455)) (node (lf 103367511405016791359471638) (lf 9371981922920320254016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521802424) (lf 8191102048734865047574) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120956615032972) (lf 963880280480464968) (lf 120956615032972) (lf 120956615032972)) (node (lf 15235375299) (lf 1144031961552699444) (lf 15235375299) (lf 15235375299)) (node (lf 14832853205) (lf 9150611998930776129622) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 122056931524646) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 136347495383080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9150620988537844842550) (lf 1663051) (lf 1663051)) (node (lf 134155788124324) (lf 1103475377931894816) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1695883) (lf 100064618266676) (lf 1695883) (lf 1695883)) (node (lf 62126769446953) (lf 1080958476085575724) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069697327248) (lf 1117019159478976570) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 811059) (lf 8191102041038283653128) (lf 811059) (lf 811059))) (node (node (lf 100615985488019) (lf 105562176487482) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 126450682773556) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 9371909869724328706120) (lf 1777753) (lf 1777753)) (node (lf 140204243140798) (lf 882806692369694746) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966595743) (lf 1026938371845161046) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1080990361923141684) (lf 125907571876035) (lf 125907571876035)) (node (lf 69825498701855) (lf 8855473106447699329120) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 891817192172601406) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508196) (lf 1008922871206674472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 182524098199564) (lf 963880277192015930) (lf 182524098199564) (lf 182524098199564)) (node (lf 1071983720075411622) (lf 1103486373450989606) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187981) (lf 116553870114823) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8043699256020504772672) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 8191327221019652587528) (lf 2007253) (lf 2007253))) (node (node (lf 12416360585) (lf 119852807700487) (lf 12416360585) (lf 12416360585)) (node (lf 140200551833759) (lf 954873077803057204) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709622509769) (lf 8412679180088710447180) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761))) (node (node (lf 12953329823) (lf 1117018060974129252) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 1116992771199549494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699612319) (lf 1103486371437723656) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391803) (lf 7969885257028256448574) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 105557411659816) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 8043699250522946633782) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101272225) (lf 1103473178103300116) (lf 15101272225) (lf 15101272225))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 96768634470540) (lf 94561892728876) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695943) (lf 1026937269984591930) (lf 1695943) (lf 1695943)) (node (lf 16175194343) (lf 2007224) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 136347495333895) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 9150593961442522431532) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 8265123235300205346880) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 91269397528596) (lf 16577781943) (lf 16577781943))) (node (node (lf 981871590588432522) (lf 139646432919563) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 1008922871206674484) (lf 4765294659) (lf 4765294659)) (node (lf 1558295504352788506) (lf 8855473099850629562452) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 1026920777309929512) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061188665352) (lf 9150548930943806783542) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1859747) (lf 1103490770423824406) (lf 1859747) (lf 1859747))) (node (node (lf 253969) (lf 131950724382760) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 8412535047308448284716) (lf 12819243183) (lf 12819243183)) (node (lf 16174915785) (lf 1117012562409111610) (lf 16174915785) (lf 16174915785)) (node (lf 9372026984762097385646) (lf 81372987424776) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447049751) (lf 963870384875814966) (lf 47832447049751) (lf 47832447049751)) (node (lf 136352328261814) (lf 1035927976698888244) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610110881943) (lf 7896161336625625464904) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089087) (lf 12349259798) (lf 2089087) (lf 2089087))) (node (node (lf 2214846487) (lf 1117002667811340360) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 1080983764853276724) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101305037) (lf 9371981935014948159574) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 855785095679164458) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360931) (lf 981890277923356712) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410416455883) (lf 918839882200645690) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808136231) (lf 1103490771094913056) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 9060171828) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 8265006130714777223212) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 1144050653250650170) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 96766150443016) (lf 2007267) (lf 2007267))) (node (node (lf 10134659209) (lf 109960223064122) (lf 10134659209) (lf 10134659209)) (node (lf 69823350956087) (lf 900825483422728244) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287348809) (lf 8412724213885960978504) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 90170691190816) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 1117010364392734806) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 1144046255204073524) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025195727) (lf 9372026978707803340900) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 909834889216999492) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994466657705893576714) (lf 981902372551442472) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980237) (lf 1035937872303685690) (lf 13758980237) (lf 13758980237)) (node (lf 16040878283) (lf 1103500667102363686) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879587985) (lf 117656804573236) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 7896161321232462676012) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 9150503900445091135552) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 90169349013516) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942537) (lf 123151745236999) (lf 14563942537) (lf 14563942537)) (node (lf 1144019871287591070) (lf 1026930672914726964) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14564384969) (lf 9150611993433217990732) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 96768029491236) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 1144040758250029158) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 7822284278442500816950) (lf 1630279) (lf 1630279)) (node (lf 8265145767599913156766) (lf 1103500665089097736) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 118760007204926) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 117653515960360) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 9371864823832450269238) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778806339) (lf 1103489670777962516) (lf 6778806339) (lf 6778806339))) (node (node (lf 9887652990688889487364) (lf 94567328481320) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 954857684640104492) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1144030862041055290) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735783) (lf 1103500669115629636) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1243022085866012676) (lf 139646432870407) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015642841255) (lf 8855473077860397006892) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 9150566950839874437184) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 8191246162823429537812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14832328853) (lf 981890280943468608) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 1117009263874179124) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066907) (lf 8412697199984778100822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 8191237165519779430438) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 109955995090984) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270279) (lf 8486484158687564480566) (lf 14564270279) (lf 14564270279)) (node (lf 195719848542244) (lf 1103469879971020826) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81605370723245044590002182) (lf 94567060111404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 900814488306401324) (lf 16040452267) (lf 16040452267)) (node (lf 16174915729) (lf 1080987063388209210) (lf 16174915729) (lf 16174915729)) (node (lf 202317723713584) (lf 828747002958528520) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256777044239291965446) (lf 1008906381418037302) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 105557411708980) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 8486457146985404858440) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563509310) (lf 104463671476246) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112411) (lf 963886874261880843) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 1035951066443415604) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810637) (lf 8855446081551400173658) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 972878686393663536) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 918844280247222312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 1008911876090232890) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526567) (lf 134702523777060) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 105562176487476) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 9371810775139363586092) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 8043681241621995257920) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 909828288926007304) (lf 2023635) (lf 2023635))) (node (node (lf 12416458903) (lf 112155286781963) (lf 12416458903) (lf 12416458903)) (node (lf 96114251527134608856825886) (lf 981890277923356724) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 66526963769429) (lf 9150611991234194735176) (lf 66526963769429) (lf 66526963769429)) (node (lf 3285391) (lf 12349341728) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1035947770123173978) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 918834384642457654) (lf 117111478853765) (lf 117111478853765)) (node (lf 140202833862871) (lf 1103463281693196296) (lf 140202833862871) (lf 140202833862871)) (node (lf 3473717) (lf 999907981276201030) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205152082650513412) (lf 3473785) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 783720904639398026) (lf 1117010363385823272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738501) (lf 954875276826345530) (lf 14832738501) (lf 14832738501)) (node (lf 15973761226) (lf 1103489672254357546) (lf 15973761226) (lf 15973761226))) (node (node (lf 1543675923) (lf 119852807651339) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 8855392013067104190508) (lf 3557187605) (lf 3557187605)) (node (lf 1531272257522515988) (lf 8265096213702441074752) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800631) (lf 96766418878476) (lf 8523800631) (lf 8523800631))) (node (node (lf 972865490509791368) (lf 125351036928007) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356162593) (lf 1144024264971190324) (lf 35738356162593) (lf 35738356162593)) (node (lf 14564368585) (lf 8412679184486756958292) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 107763145932836) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 94561892663336) (lf 15100813457) (lf 15100813457)) (node (lf 56630151028807) (lf 8412580088802280210486) (lf 56630151028807) (lf 56630151028807)) (node (lf 9371950412022486253726) (lf 1103463281961631756) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227975) (lf 108864805060676) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 126450682724392) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 8486457137089800208438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504023779) (lf 16442884116) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887797121270128132100) (lf 109960223064104) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3154468903) (lf 1026915279751774252) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1035945568885194810) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 1103500669249847366) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408787) (lf 100064618299446) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 864791188308672564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 90170020102166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14832279693) (lf 1035933476472012864) (lf 14832279693) (lf 14832279693)) (node (lf 13624729795) (lf 1026938369496236084) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253867162) (lf 8412724221582542372950) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 108862791794726) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 30239321546787) (lf 119852807700520) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495625) (lf 9150593966940080570422) (lf 13490495625) (lf 13490495625)) (node (lf 125909316706469) (lf 1103500666297057306) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 94567328596012) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 981879282807029804) (lf 1450033) (lf 1450033)) (node (lf 16175079569) (lf 1080989262411497530) (lf 16175079569) (lf 16175079569)) (node (lf 974947) (lf 90169080578056) (lf 974947) (lf 974947))) (node (node (lf 14429642899) (lf 1080963975456096310) (lf 14429642899) (lf 14429642899)) (node (lf 483373) (lf 117653516009524) (lf 483373) (lf 483373)) (node (lf 9076798002144061571222) (lf 8265105225299742343240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310257855) (lf 118757322850326) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375858207) (lf 1117009264881107028) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 1035953265466703924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690001999) (lf 9372063002007264231514) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457321) (lf 108863462883376) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 954875276826345512) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1116998268757737530) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 1103500666968145956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 109955995041803) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 8265042159511796252716) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 9150485886046581620800) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 104462731952136) (lf 1728691) (lf 1728691))) (node (node (lf 14564139159) (lf 116557561364538) (lf 14564139159) (lf 14564139159)) (node (lf 140200686117047) (lf 1080969471201902644) (lf 140200686117047) (lf 140200686117047)) (node (lf 12691900403601495457864) (lf 7896161338824648720460) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3482023) (lf 8191327234213792120864) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471455674384) (lf 1117015861950873696) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125907840311429) (lf 1008906378532044854) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245099727) (lf 1103473177297993736) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408183) (lf 14497022040) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 1026943867054456872) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1026932871938015290) (lf 1695823) (lf 1695823)) (node (lf 130857051963562) (lf 1103489672657010736) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403094675) (lf 125351036878855) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 8412679162496524402732) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510599237829) (lf 9150539929242110165056) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114800375) (lf 108861046964236) (lf 17114800375) (lf 17114800375))) (node (node (lf 972878685320413320) (lf 126453166161978) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691323553) (lf 1008918473160097844) (lf 106115691323553) (lf 106115691323553)) (node (lf 16711950553) (lf 8486484175180238897236) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 118758262374436) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454609) (lf 963864884028997672) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 7822320307239519846454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457315872) (lf 134702523580428) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408201) (lf 111063962566726) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p32548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a392c6e30e491076034841c883f01a420f441980d210628afc70120dd41361cf904ca2bb012481e500f80ce403a8adc2bd21d9446688c8070a2b309e41195157810e03e40c151558c5a00b23e5c0df0f951c862b687030e41454e14d80e106ee0b2a888c1b700be0c048884f178c123c5a210c069084145462f985f509c2168a8a7c6910e911fae41687ea8f3721f43cd514d810a036c140803b012d452e07b8130a293023c0e69138a28f08a481151458876198a8a1c02b07d545061078236a27f104c2a0478380c6012404040b78f0602da89ec0f32277123c06a513981e644de24880d48f5f1ebc04d513583e20e2a899c0d501ca03bc0d450b78fe61d9a3c2c785016d201e14f90b68feb1fd443f8806a263024415580d4a25f0b7406a45cb8e62172a86ec0b721ba04ca896c31b06e544ae072912980ce0ab406a422d845a0d04165400186020002893c0c105c94496018809aa2471dac3e34781816e1e043b58074a1b3083c14490d88f0f1e1c05b512180b604ca3bec77d016d219644088650d95289e1a58a26a187016c130803500e11ede3b587ce8013037413182990003016c000882d0f6e091400480032185000602d876f0f2e00023c2c78504951fa642987e88f3f1e4c3cf50cd801e02dc8668750a23f084414747fd8fda1ff23d7c7af016d4476027828722370844119477f8efe02da88cd0e503b9445e19e8cbea22b016c06b809700e6444e3b58776a22303ec098426d866e09b2887cb77067a31d2886c4d70b76162a885c5bb1b8942be03390aea2130abc1b7510789a213d2882c3411671440e13391018f7e21da3f3c8810fcd1f263c987a68ef71f24416877aa1ff039414482e0a1fb0ab412a47bf90be1efa3b0c761102d42be15690aea1f7132c2ff50f98dd61c6287bc887104b220441250f58bfe132c38d487390ea21ca408c881102143ce0fc8388a1e31bd42e08736a1df072c1b94883910a220c849478b8f1621fc3b450ed89260352875c49f0be51f0e43e87c2a1d30cf455350e783a603523d9c86d0f6543963d3876b90da1daa3e5c05f04c61f2a86dc0d106e51f2e01980708eeb21fc3ba42cd8f960b3285cc6cb217220f23e2c87f0f891e163c287b28ff707e41c547af8efa21f43b9475b81b60a0416647598ffa02dc3ad87868e9f1ebc3db874f0eb21d9c3fd90daa1c71e0405b50dba1b601d23fbc86d0fed0006038800102610b3e16780b6a1c3025c16587cd8eea21fc3e650df8126123406a47578eae02da3c9c86d0f2543763c9878590da1e023abc7570f050b3e3c282cf0fa31d643e850db800a100286cc04f04651e3e43e878ea1af017401a80dd216701c43d0c0b721661d9a3cac8530f411d5e3ab8795026142fe85f87aea1ab06d409850d385720c82868c87d0f5d433e193838a8f3b21fc3ce47f390fa1fca866c87f0efd432e1bf836ea1931e8c0ef50c781c2077405b90b30f45431605e82e08f6b1e5442987b4a18704c403890c18f1e42fe43e8766a17b1e9485dc87f0f1542e6442886284771d643db4235846a005c11d418f811e063a85bc2070489063e082818ea16b0b2c3e5c0b70f9642ce43e877ca163019c15c90af841e0952856c0670572083c12b485d91161ad43afc75f10b942ae37587650e6942a62de85fca14f00640158232a06f012c81b50a581d60b8a80bc08f031d0db6375901686d70db4067836aa1471a5c3a250a18e220c9c0a282f1063d1f962ad905e8ec71d8c3f242198432086c37050678b6e419a84fc6e30aea1c8284ec4f72137205c38d87618ec221e284cd0850ecb1d944415097828a0c8284ac6ed0e2d424e3758736a12321c43eac8810fa91d963b2886f0e35423e37c83f90a45423638286e306521c92845cac3067a2a7a844c6eb0e35421e827802ca10b1bdc39b47dd910a1f72841c5fd102222044195081824a068a83fc6e709b215942da81250a0d41f626884f6a0f716a439650798e0615c4837507785d2090c182486790ce1b2a409c875102541d637f8744a0e7043408586e0a0e303c41c54823910a208a837c6e30e411d763ae87e1060d41b6291880f1037221440d506b871241a616f82d701a9419e0fa80a3034941963679026a0c70ad413b50618e661acc441888510ad417e38b905d8bfa132e43988751069130626080c1099519063728640a0b7152c82cc4cf09e9415e00a802907c9150e1cf8542a0ab1fe4829c8530f29414606380cd0059413e10982150dc1413603484950831412e37f87030bd9412603487210e021c0c2105047893e0352822c10309d53c6e36a86db0a7d3c5e24890429e133c6c78485191e2d410e0e385ee8e4f1c0439347298dc61ca2820c609207f1244264503d80c603ac040503b85621aba2a1c093092a117229ec5430dae14f281cc60d0e591816302872ca05f024c1cc902e8be3123c0348431072e106a2f6c5f101a217b2815c48f205540de03180ed087e020281ac1c70c1240ce24885f2a063018c2478439083540be235848d08b940b62478439083140ae21c84c8a0531b44813c5b70e59409610b8276a0471c6431b902190e220fe440883ea03f1b4480ec5af0e59406e36f86d70392072c18f5019894e12ec06a50178e321cd44379015910a220a809c6f10e35404626e84df0059403e10b82b304b940362dd84d70b11) (ReplayFast.packedGroup 6 0x4445ae8bcb17422cbc19681f1024a0d441c3838b17260abc267837303a625fc5db924d8a9243c427b9249902622224bfc57f0b6218421f6c701168e0d0462d832d07da1c043818c9f0dfe332408886e903e204941c38c91068e133c27b880f202a493439b43ed8e0225ec4bf854724922d1c65a834118b607c42d8832d07d92b1638286ff168e0d141a08ac518b6493e0f8832d070e0e2c15782d906e6072c0e781a102f205d40528581010149363818c9f0dfe332436685c90b8232ac65a924b8b4a1cb2924d249198e155c2a88c9120fe327a924c5470e06327c2a48c91024a1b5c2da8506a48f16b428252458e0a1c8a921c4e10b3d490636d8640a47f136c282523d81ce131a91dc32d0e4948e61cf841aa46f1b5c83743ed8c220e2c8c8838687c70f8c00c83eca46b1d7c35c523381ce02b2918c39907c948be2de85fea45b169c26d8506a457204441f86350d8a13d2914c4cf102213d2913c4db0a1548960a287110a89488e388831ea4431364284521f8db6190c320805707360f9290ec4d90a0d486e3888145063d48663108676a42f07e41c352158b5211542ce5213902248462e0920f906617f2906c3d50c81482e312802ca4130ad41b7520790e21c6a902c5a924071b9439652018252142a8ffc6250c4600b28fec55709ee04440d491fb83ae180a8fcc6d70b3944be16a912ea3ef1a7c06a41e983ee07a406a51f5824a141a8f9c2db071147c60b581a292fb1884321490992120cf44be4829901620a28f7c08b010a119a8f6d10d104e47ae439871aa3d3124425f80d4a3cf13442c750ef856a43ba003d0e3000e091a242c08b090a1df28f2c0150465478e2db906701aa02340d251e18b52168a8efc397086610628eec1dd0f4a025a8edc053046d476620091d7a16e01d28eac1c701e244da8e9c03900ba036404b885523a31e3c3b951cf8dca08da8e6c6270ced472e2d881a8a393177c270859ca38f1c243a251c5812e1e940ef51c386ee06c488c477b83760c040984207853e081c3bd455f835e03dc28c81330abe20843cc51c18c161cb28aac62f22a946fe2d991bd8dce1cb28ddc08d034d46e61308806874716d439643a187460e8437051b7891e106a8dac437083d46ce34e8742a3630abc077837f05c146be2688588a35b09e411a51ab85621d128d4c203218642fc12251a780ca073c06a51a58e12175c3a351a380e6444c04c51a18d4e1d0a864c78f2191467e3108640a33b1a4433d519b8f5207728ccc5f90bdd465e22f809885470a8c871519581a6130a8c9c0ef207340e42615191855e074c89c504783a6411a8c7c7a9001d4636357918b8c4e19f28c4c38f07fd461e34980d4a2b7073c032915aa30b077c04c87a58eea1e928bdc49f22f5411e15e9046a307188433e51818f1a1dda8bfd0e503bd45f624d8418a2f71d048b251158ed61e343c9911500e545e60188070a2ef00ac11b5175891e10628b9c7b5049945c6099916fa0a6003a8b6c48f098545ae1cb83e4a2d300ac1f351678dc61cb23e4c5fb0a2e077c3e48132a2cb0af4357516389e604628b0c48f0841452e3848742a27b1d0415e83709103025c4408776a24b0e5c1f3512381ce11e40565121872e0fa23bdc0970ef609ba88ac1190a9604ca870d12300e9435e0ce872ca0930e741cd86e0910b1c242eb874291031dac038487f907217f243ec0db00760a04434487581e2130a436c4d110d70ecc27a4323867a045a18ec31d0db20c8a434c08521c11ebe04287ae8f0b017c3c2474f80c21d3a433c1af21ad09b6044826c8b97122c2e54863810a445242fc6e3209121560d7914a90a701a489e484f835e4482004c1af00112136042912480eb016c03a407180b601c203bc05b00ed01ce02d807280f3016c03c4183810e060a122c05f0489026e042809a813f021404f426f811209ba0c2c0870309100e0308402880301842004097810a025a225c08b08950ffe03083fe880f0184203440580c21012124c05f0491093602f824c848f017c123424b80be092a09cc05d027104ce02e8132826b017409a413780ba04da098c05d0261112604584488133021404c409d810a0272226c08b08991c863718720908321d4433483b90ea213240ec87510391f8643a87e08f7b21d43de480990ea2102402c88110111d4e43687528f1b21b43c6477d90fa1df23a6c87d0e991fbe43e88048fb71fbc3ed47c18fde1f0241cc83b107120ae41d882a902f20ec40b480d90762032401c83b1005212642f884e9017217c405480190be2002421c85f10851d564428754841b2214106482f910a21223f6c7ed105d20863f68820905b20b442a47a990a61ea23a8c87f0ea11fc643f87f08f5b21fc3d646cb90d61b2a3d5c8690d951d5643186ca841b1eac106400f8eaa003a3a9c753001d1d463a8800e8e9b1d34007511981ba016c88c480780be201a86ac0fb00ba43528abc1ad22ad43f603390fca0c7024483147278dc61c9a816c069205940ae076902aa08303c4820445d81261172056c08d0159190e372864284ab019c12a425d80ce097212cc06704b1095e033825684b7019c12d4277812209da812c0912049141e3738506883701a420d414b80ca052a323c6e50c8d191637286448a1b1b9c28645098dce1422282c6e70a09142e373850a8103018c04047238dc6)) (q (ReplayFast.packedGroup 6 0x4b362bc8724917f023404781f1034122ee45d92cd117d4b9e40d8524a5cb024c04886d50cf9428e38390a2a5c7089c31e52e18126023c2d585a0a5bf1c0439148bb867e22ea96ec4d90bae1c2429f52dba02a1cd2365c6cb25a3205c27a52c38d1e1af2959c56f0a7d24362d292c290f70cb495992d110f6243445dc33d1175243646592d5121a0afc37892d98e3248d691a8876a5af02340098091004608dc148490da5a60cf448652d5811a024414752d3811a024416d828e90f70cb4959892325a222fc95e822325a6044446982e905f61f6c43d92caa5a70234048808f03420e0414752d1867e4b32967c08d011e16d409281a6a583023404792c0a59b0d1446952cb8de21c62964c70d227d4b1e2d6856124394b161a8836c927b1bc4376893ca587024c04785d10b414b062d881f903494afe049808f0b4e4afa959d2b313114afe26d85a2a57b02340488290a577004c0118232a5730234009809100461cb48e78290a56f0a4495ac013004608da7e4c3071f63267438c4faf812602448ce49a18de226827a5c1fd12bd1d763ae88889e8b267418349a1860e1c6c4cec76310f5264e26884f7102e21e4809495f8bae1842476c5bd0b150cd64af80210186052c95692b513420cd44d080210186052c83f895f018a0234047836903e224dc0d081a5022216ac47688cb867a232a476c09301220bb4378833d11da23f447c84d10aae13dc40787550c2619f219ac335125b07c41c343359e9641fc048808f126e24b47d783351e8924de046808f0b6207cc0d2492d926e155c4c98349125924de4ce8349126d3d2e048808f1e963ec419b8fc8a56b0234047815702a206824d0c02101864ab40a5895f256a07c40ab92af0676268295ac02101864ab40a5808d011e06840a892af25670cf448a495f8042030c0a592ad256605444af92af1311257e01080c325660534088814b20fe257c491808d011e1bc40d285ab0b6225b44ba84d10aae4272959c08d011e06840f892b192960d0446952af8e061c92956c08d011e054c0ac81a0a557031405c82e2a5531c0c2b88724a54f0acc10b8256a54b0ab42264a5f80a202b23faca6914be0ed452c421d843a087c370444d841e095a203c4810726101c3fa844ca54703cc26352a180be080c3a6529f81de0e04170529d8c9e101294dc08b09061df294cc6f30e694a5e0779295838a0352949c0ef2523071c06a528f85560a0c946c21104ed4a2e77d80391e21220e441886ea04318f48108718a50b019494252898d6a4a1e3af8876904320843b8528580d214f2185c49d0e850c0e18186c306154a0e15782e0a32f035c0188609232e130a8b1c04122c54a0604882b501a91e2e21584f300e61e2c08c527f8216405a86ec7510ed11e7e02e90dc830706d40c1879f026549f602b802ca4f71c3c3705279852e081413d826ea4ef034c0608257002e020293ac1c9020a052a939c52d24df126c20f5239892a48e2936c1cb056a0da292ec0e5015942661a89098a49f16dc05581a8958b18442be84c487db1bfc38283ed158a0cf419f926d24ba49cc9278a9ca4bb0cf419d86cd24b949b637f870507da2b1419d833d067e49d438186cd24de2d5458f85c106a243c444688390e5a16d49368b52a4df0cb4927926ea4eb2d8c9278aa6a4e70cb42bf81fd02f20e1c1c581cf24e30abc1b95265a3220e2a562cac5065a0fb438286ff24ca49be0f8838707160abc1b980bd0396073c0d181a102ea16dc02280aca4cb2b141f687050dfe493a92cc6cd0e592b1638287030dfe1b3492c8ac506822cfc58e834f24d22d0c2e090f1111a20e439685b524da2cf2562c6ff07da496459b8ac524d2315a562c70517a60ba43818c530e022b1437486cd0b824994399888d107249bc39652658e06314c2e086e90daa1b3434086770e5a111c2da85ab18a231542678549201a209c40e9265108149be2da8c5124db15242fe52698d9a496a7d4d0150e652af62dc906087db1bfc7d48abd24b2044438287030d9a0fb459f8b1d166e0d3c092872d167a16c49268b4287db1bfc7d48abd24b20fb408887050e061ba4366834117a6314c09282e918a21cb426785ab0b62315462b85bb24aa1524407901510361d5439992658c96148a92ccc6106822d3255ecfa902221c1438186ff065a07c4092838707160abc1b980bd01a2074c4bf87290b02132416d9265157a49a492c926b969a0d1456552699686499e1a28ac0957b2af41a28b3ea4cb2cf41a28abaa4c70cb4930525f865a498a7d4d25f065a3ea4931c5790e5149862bf87289f530fb492f832d067e0cf408887050e061bfc37481f1070e0e2c1a382af057e0dcc06881d312fe498416d92651f522c9459a924d164d3ea637f8703067a0cfc1a38fa924c32a7454c8a97249a2a9a7d4c2bf055e0d1c38287030dfe1c0437482db22ca096c7d48ba724c62e8a7d4c6e924ca49847d45265977a2ee4931c68310ba1cd2930d24d24aa2f3c91a88149f532e645c78b95142a17047d4525f867a0cec08887050e061bfc3668b1f16c62d541a8812516a6493492ecb5924b716c43965259a49a15242e09255068e20441c3883303ae17fa92bc6150c6d4956267854909ed3ea612186831f514946328882f10794936267924c87db1c1438186ff0e0249441f6525390722232928c33d0676) (ReplayFast.packedGroup 6 0x10ac74a4ff9884e10a47fc532b884e10a43969329a5ee3a5a993cea30e5946a613091a8a64b220c87c53238b5e0f92770cee5084a3b82990c06900c637bc6f584251bd14bde00f80110dce1b941f44985867a26122b4c6e5128d082e381856920dd082610582090ea94abe12188b0a43b1f5c3df8268a3b3187c32151818db61b542a049ad935a3b22000c2a500013c6686882468cd701a478c46678cd61b5433350fb8b664872847cfd3084e3f627e5c085006202643bb87730ed61e4c3be8071048204c27d4c6eb0e653e3e22a8676934b1c1c4d24f41a1f61c72796c39308910c8e26884f5101e208c2c5832322ad3b9e2d3872c9dc702648c081189d9f003400191d89d9b1bfc3914ebb899e423a759c2db071524d646e833d129d228649a88a093bb1c141948722913f0ba44cf41db84523aea0ecc1d9113e076c83749ab935615242aa89a6935726ac2a589c49147153c2aa88a3133622824d1c25f04c23b32454c0cd019201a403285f5115217ca4cfc61524ae1bec85c499b80d2019426c8540926b26f4121892a83b70334064870303b5227e0ec9009113e01947a0489f913e146449a49918dfe41ba49ac0692009249e034806500c63b9c75985191dc5227e44f832d00ca0764034853d132a0d04477489f83b2227c03280690a7a019c7ee8fd71e5a3e3c28c87250e021c1447dc9c9125e090c45148a989c2150244fc0cd01921c9495781db8dfe17d20ecc1db0a8e01a403385810af215c4493832d0e3e0cac0b58171113e076449a88a90cd623ec34089d1138a1bdc76748fb8dfa01a4033866b0d0223ec4d18341123123ee767899b068223ea49ac06900ce24d4497894512761bd433585fd0d023ea441841d98c920764121893512564c8c49749278ae215e42c08547248a4b7c4c88927127526460ed92df248a032406685710bea16042a380cb264227741b88fcb133e264437d83f925ed26464d8834f1321267e4cf834f13dd277606481db019a15c42fa93210b02151c391870113ba24b297bc0c9019a17d403389d1138a27242fe8831202a1ccc3278fa693bb0d1c99289dd07f2274497b89c493bb27bc97b89dca64b26c497b89aaa64301a47eb52f78dd23c3e43f87369d9f1ccc43fc87f111926b612f8ece934b01a403386970cd5251e23b872c918317bc3a348b7867a256a456d2f7116e089411488c0912716ac39643f792e20cf447d434d867a251a0edc6ff0e4615c42bc85810dfe151c06680bb00d2019c196832b02d605c499088ad03b3019c03181d9135a27744de89c91276133c37e85fd106620d4408881d09ea148c2138ec883b301a40338065134a269c4e28893125e265447786fb05d23d547948f9f1e1e17f40ed81d901ee0fdc41a879f0fc20d3418249a5a64a26ac4d29323a64617f2992c06900ce0fe47cf5323899e20d440e908f13220d0446e5321913e4c844548243124f249c49a892f263624aa990c0cd017601a403388ad8cd61a5c26448a9933e0d0448348a780d2019c98f489f80d2019c45388a3113e228426785fd106620d4408881d20b6423c1db88ad11524c7e30f8668a63b48c4907531b899e423c2fe881b10614c66033806506be0c7298bc01704a919d633986750cc51d3e3a78246a62b16ac0d45313871e10941ff5311854e091a987c5b50a094c3624e841aa617189c33f53098d46189c331512d857244b2983c473260b0e6422e53038e161d122cbc597202d4c062f09016a5ff086412a4139836a03ec09c43a7874e1b8297ec1bb02714b762d4844f23913116071808093971bc44e585d7188a4b7462e92fb86822d2297cc34116614b769758be4988b1bc44e5833b0dda31126d5c567250a4062692c4b501a934260d291cb185b03fc80b49cd8ac24b1c4af814d25b9272e37786e90de21bb44e58d09067632824e5cc2d1b560d7c97585dd0e8a1ab42ed89cd139603540ff8327070d311644291a5188a0d7c3508d24988b22143508c44a5ef4bdc454822512014bde115822711314bd6438883f0c694bce34b92f18e0e1d0a977c4d925db1c443705161a2c21112974c6c705f54ace0a2871125664ba2975c70b06be1d1a974c4e10b3a48e42a25091876a18d2361c6c3108618dc35f86c70e32424417d46c38fae21dc17d86c30e314b960e29280a46315548c5c3b724553e1642c86b89e8706940d1804d015927a622a847c93cb187c3204943901a211249fc6430c82015c918493d8c4209c433c49398e2214ea485c5bd0b11232e055828e915f0f1c1ec802c9157024c048918a913722ac44d88d2915722ac45748b3857e1ad2457c8cb11a522ae46988ab067a242a455c24310f622ac39180c511a622ac011825501861bfc1b98091011e3e147a183371f2922ae062802304aa22ec969887b115624fc457892313d122ae45d8093011a02444598939230619f4455828f052219ec30982bf04461a0435a89ed0c6d24e649e88bb12721c64438883f0126023404891830cfa27941488613044618da49cc0c50046095445d887b1246250c049808d0122460c49c828f05220afc11186b524ae27b6404885a9287024c04886810cf522ce062802304aa21ec4f689431166248e1218f9091370cf444d48d39176023404882911246234c174822325ca2624378871910e21f5445f811105f54b9643d92e50e45))) (q (q (ReplayFast.packedGroup 6 0x4aa2812c2b320491d3e131874ea3bb193c3a75197893e0adc06a5193824a142a8c2c341067a25228acc1fd0c214456391906f0cca198c15c830f093614b48ef864521bb083c12a50c9845218da861c5630a0943064068860a11f0cfc468501d86be4c0a7ffc56f0a793f2e11392569f7f0ab412d411b89e6046a7dec027002a08da7d3c20f04b13e8622e91829f3f1ae4943871c9f3343040394f97871e100a767c27b22a51d3e767874e9ed7127c0e987410be53ce638484e10bc214ea782c54d099e149a77ec8271056202444686370d7e1cda77ac0eb05c9295e1dd83b714ad220601888808b2f04342cb4eb58c5600b2757cbc31ce30cf466043f18dd60fc24e2c39722e9220606b88809377072c1888105029643bc0af901709c24c04384853a9357125c2cc85f2909f18b422986768f971a0c39a88890fc220ec18286c70ca11e3630a92570d0649423b2c2ad04ad1d6604380fb036a43320dcc08700c214540dc87592625182e376861525ea1c6223dc47b137615444da447b8aae15344e244498c9e4c42003c0651d5e001c2248eb508523cfa224c60b000e3abc2118449084e11ec3b2872d00ca11dc79c47658846033405d84c28cd716dc0d4460b800e3abc2118449084e470423dc06525ee38b2224c0071d690fd636886cd0a890fce372901c87e31d94399432380724612120c68f0ccd076e2a28582813316dc23e4007800e02640ed41e18072032e06c91dc8133108c06680bb0132182c998409980c637cc3964007800e3abc21381db1ffe05c499d8f5a800f3abc213866b03b603dc21180cd0176016406e81af0132182c26184c908be11dc23d846d07e2001c1918ef51f7a12047e540999d5e109c33581db0846016404c800701960784120823f9d361cb20f0c423019a02ec261845f0992016400380dd084e00cc07b81e106463bd411f83f31ed50c8e0d780dd01ee1aec77e8ffd09123f2a0f0c4232671032e0d780dd006603dc00f80110bf2181c2b983f506460f9422f84b3230a032c7ae8f048197037406580bb0f261e9c0f0837505ca3bda191c1af01ee0c8a1fac5f9035e03741208323a1923d747fd4241a5ee3efa04cc1af01ba3abc213866b0066076c07b842300ce0904303857301320c8c7ae8e711f7e3e5a191c5f901ba432204cc1db0c0e17e40d7866b01ee3abc03380991f2e43247ae409983b6181c3358eaf0846019c00f801107ca117c07b8ef11f4e02648e88f5c84830374019854701ee033405d80670986117c12083f108d63bc47d080991dc612041c987770ee61e343c9879b0fde3d74191844887e3019c7cc4241819a02ec261806708f23e62003c1af01ba03dc3e5826305321d9c3b5878f21a2213c1fc83f5000d08fe04280dd00660164008801d135601c411f87910eea456404b423f835e037401980f710aa213c120823f07e20fd486649ab835e037401987690eda1dd43d488a3812e0d0c0ee43f3810a080c1f990c307e243721f9c20304c2021406b90c30ece1e3c86892a102660fcc05a82468ec313443b0460d91de0fe448341db8cd60444032806302ee228c30684231d5e4cac0ed48a39d5e076c2118429084e4ca406680bb1f3d0f6e032806323f605da0edc66b211e3abc28c8fff022244540f98423019a02ec0338063002200742619193135627144da855b0b66141c4e7850d0dae0cac8af83db11de08dc45188fb03b6271a8c9c06900ca14f487d85b903b24d1c2aa855913bd44560889342a11f19ac088806500c605dc03180bb03e6108c06684c30b6e4cba81cc6d70dbe0c927ffc063266e3b727dfc0cd017611e426193230e593e7e81384c29ebb06f428f81329d5f01a47578f5d211e4cec33580651eba018c088817a9ebb3d7403491151f7e4d54211919325ee3d743358eaf1f3e01a421180cd01764d3c81c4f9fa64e037c0888423019a02ec034806700b23bfc9ab8f9f1ffe0a643e587670ed21dd48cb929b20094d5e00f801108d640bc91683e4a53706f494d535582e23d729a9c281012d464e7ae8eaf00d205c47fb4ff5876e152c7fa5115a22a108c066902723254d4606b8001837600029a7c4791fed44560348ea29ebb44540348f5ca22b44540d7932780ca01a479d51158cd6108c06680bb222a130c993902702221cac0d45327819a02ec21184c300d211ec99351159d5e19ac9a787a70ed60374019806900ce01949a88f231cd603dc88a91c11f354d4606e8063022201948619351238205da9a8c069002200748e78e5ca69f17e4757934d81ba077a9a5c0390133036404c53498e220c929a3c9bb0ab626fa991c01f002216b4991534580720364771534380c601940bb53218db6142a757c06300d23b92335d3210cd64d0c0318eaea68719ac0318edc9d5f05ac757533da50e1aca75ac06500c63ad28bfc30100113c568bf80708cd73c5499b933d0cd54cde99b8069211d4d06140809aa67f21dc38e4f15884e4cdc9908069211e05ac78a42458406091299ec16b26414cee211933b0c164ce299dc423019a02ec261847726714cde211933726734bdc396533788464c8400f801109fe11dc1f253338dbe1b642a25321a64216c499953358dde1c6a3b0c76109e94cce9908423019a02ec998c5b709854cbe6f7872c9fef3fdc2159002a643108c034872d25ee4c84996cff91d3e) (ReplayFast.packedGroup 6 0x4dde9189376a973090c32854b7a0ea127c98854b582a2055c0d154b3879e50faa14d4290a4952c62f4840f0a7952be24b85eea73b12849ce54ad805613aaa55c3b716c952a69c9863ca5ff0aec97f54a78c82529602b8232a947133c36554a18b0226428f6c6ef23d9527e06884c2a22b187c88a549d81a60adca4e4f9f858e3e7aa4ed1c70bde1d22a4dd4810bf952663838744a92f0344263549589c64f2aa49c4e308160ea2a48c2c30d69523e27186e0a4271554909905aa91b0ecc2aa948ba106441aa44c0d90eea4a1aa43c32d1d9952162c09442a90717049b9548190722182a3fc3ab220d51f64578640a3e305c48f8547b8766416aa3cc5b90bf951de30f946ca8eb1a043a1542d830250b2a34c70d28d151ce9e6947185760952a37c61f0c8951b620993cca8d716e43a35469882619a2a33c46310162052a32c6f12136441a414c82908c5518e0a29348a8c30514699545f99ae0ecc673527b8dca187c93d48ed89a223b260fc6f10dda307aa2ec6f70e69516e6c4855b1a7550de1619436a8b30d1457847cb8dee1f2aa2bcc3f0aaa3022a2ac2e90de20c126a9cd5319ed4da63768bcaa5df4bbc5ba8bbb0aaa2e5a977d36925de156c5b3536996da15645c74d538ab6334a6a2cc1b0ab2301269fcc4502e934ce6998d4526d25152699cd331a7e354a699cd751b0e154c6994d3f8a9a156469f4da18832199a6a9cd530a963682a2acd790a9e34e2a29c6eb0de21bb462454518af22642a27c55116d14ee688685bb27712c9e37886ef164d5136a268bb30b762e9aa26c5c10b7a2e6aa25ca0f068627caa24c1c50345511e15580e505c5410e24f9042a377023c8dd544581a6030417150bd893e1d120efc119217a077aa21c32d0e5151062dd93b9201950fe2da81250aee1432a1ec1f5071150260929408a8771b5c27e906ea87317247d45437a51243e2a1ac6830d6550ce3348665093a1062a18d04f046550be0c0858ea85b075c0d147278b021c9aa15c4f51026216aa14c81d104d509e092850c9b2f16f46cb5425869e43c2501c22b0452280aa11c2ad0d795086387862b0dc1507e1158229140d50762e485bd1b41464e2da919295a70d145694a0184562802a0dc5c91b3d50662a3871ca82f154c6cf5415844e2892a09c05507cd504638686e094ff089453f540f8aee141aa06c5a709b6015c029850aa817417484452d1a5a221124fcc22b045227e2550cb5d06862a82a04c1f10351501e12a866ca80b015c1f4540385d221949034b03868a2c0aa00c3bb24554ffe1a28b1aa7fb0d0468753fb8d9a1b3c33153f9844a29a29fbc22914114fd600b90fca6eb1c049ba53f38b821cca9f8c82f10dd4fbe30a86ed20454fb617486fb0ea92cbe3768b2ea7d7155c5db520b8c8e190c1ef920aa7d320e49f3c5c10bf94f9638881450a7d4f8e38684130a754f86270853aa7bf1bfc3a153dd8dda1c621d3c3a5074d4f6e2a685571b3d4f6607982e0a7af1bbc686532fa4564cba9eac22924ad4f4e34086bca7a3370c2a48da6a79f0eec82c53cd8e1a198a9e5c7090dc14f26386866ca78f024c80885050a0e0e64090802ca78b17242c453c381a20dc26cbc5c11b2d2d3e9e18b4ea40316cc1ee9200a3d71bac8f553c386820cf462653c1800e26ba9dfc33d19154ef619e8c5ca77707e468453b9904a483a9dbc0ed01014d6619e9358a76b155c8fe871c968f0cec5a34b5996860cec5ac53b3867a32529d8c341067a315a9d7c33d18bd4eb619e8c60a7570d049d4c33d18a932c619e8cb0a74f2d0419d8b56a74b009c80b53a383e20e229d0c3411a214e7e17482faa73b12c406a539b89c600b29ccc1451ffd4e5e37b834f0e694e560f280d4a3fb16dc4388879102220e48fe5393902e21129c8c7070cd94e3e9b99339a67222229c6c4e500594e2e0a2853ca7130f444f25387875619029c2c68321554e0e1d589e4a7031b2427b537f825614f29bec8710e314dee438871ca6f3187c9b6537790b21aca9bac32d0e454dce37986830e654dc692b86b504be19422b6c7030ada14ea9b7c0f305c94db63808662a6d707ac1c353698aa2156c697536789a2242a9b2c4e50dc14d8e1a39324a6c30edc9afd22b10e14d762c0906ea6b7006411b4f3988263ce29acc34118bd4d5e11486c2a6ab072c0f381a4a6a70b64149534fa68e0cf41a08c50a68f2cf419d8b528997180c265871ca6870cec5a6488391061c6a9a0c3b720b54cee1188644a67321cc87c53378d064a620e0c1c101a94cc6193831ca65f21c4844532b800e23726abc5550aae355a994c6eb20454c9e15582e4a6470cf465153118dfe1d1a6a2c5550aae15246a253018dd61bc459a52f78aae15245d252f5865e3a2a977c5550aae2dd25a7cb4f06762ce278ac0dd1e2934262d88d08a1331bdc84c51c581b247123e4c1b30f9121a606d88688237010408d41b9890e06e2966c0e126a50c8e06c8322a567138495952a1839a4c02782c6ef1e093fe601d93409fef3fe47fb49e98b5227a294ec6e725dd25fe0f9897ea537122494e5297855e4a5a7a5c56b1e95060e07d8182a50f00e404b426d854209b22e5c1bf0b95218e0188862935707344d55251865a4b32896c1cf225947ee1a79084a27b074c89e485580ba2152426c0d71099165e0e68596988b011462251df865a)) (q (ReplayFast.packedGroup 6 0xd2c5ea4a35997217046514a33806601ca514ca3314920d2452a4a27946a289c514553b96a60cf462855398ab63192a9bcb8f2a6b0cf4646553382121b82a98c71126c90dbe1b78af8aa5f19f434a8276aa4f2b7c2ab8adaa247188433e911b0c852c3e178952695f301448914ae395c62c3c2aa8af8aa5b2aec19e8a96aa570cf4560552989c2547aa8ed51d0cf1549e179802caa1312442614a35869e0d4451a54d78576095a1b7c6e506de0a2492d80a10156487e26184930d79367624885f498bf1b0427a4bfd98be0d445fe49e38b8236721b7c05101560dba46bc4f5220e133c6ca41e5831207940d1436f8dca190c31183a307c90b361b786932a3a09cc13880910c420b34321828711ad276e4f189db0b76274246bc641069a22bc90f84bd01a90d3646b83410699516e76e8fb904c63e4290fc187023a07940d0444b8e22139417986e0859b1b94a8e82730c420b348b385b50c82487c82b94c305ea112a166c6e507460b329d6c5b5202200b409085068ec31d8419d834114191d86a848a0e859b1b941b7925b0d261a3ca8e867304e609c4340862104f21904321921f050e095c3b093ad0599515e1a08cfe859b015c1f28397251e1ac4166520998e6401e19e8b749f8706a40d388a783ca405a166cfa51e063f0c801900700be0a6404280db090240dc2618ee9017a03c413192091ec20b340d88fee8ec3015c1f28397251e151c1d584c3017a03c490485f31aa60cbc4538fb91f9a3d5c1bb87609a3316e499c4d179a32345ca2d53499ed617cc2f681d126914eb667f834125dd4e560a08176a44b4ecc5cb509783ca075284ac711212d364e9ca8c9699df333c19e8bd0914f229c6774d5d828a0c726a9d2250b05347e1a5834f17b53086a2b8c2099ff354c66f8cff0aaa347a6a9cd530ab2155c66c4d199aba364c2aa8dca9a2f15642ab8d54914f229c68b88871a320cec64a4d17a72e345c3798c469a332044883833b195d345e9cb94d70e69229e84488a7215533be6778d17275a42244388811220e2fcc9628c548ec334ac6938d011a321d8484a55258ab2319a1b7c62106de190aa91c2f520914ebe9d7834106762d2a9d7d3af16c15406628835117dd53c61a794d786962f9a9d6cbef258a31429cac33d17314bf62d581890b45345e68b85bd1a3d4a2e27a9107099e326293dd3ad16c533be99c8cef1a3d41ce3f08888914f5404438834b10222f648838bdc8e9f16c48b3465b8202040c370444b87da1b821cdc6eb29e10dbe225836f06560dbc225839b0052547414382710c421b9408e865b093a1abc38090730e9d043608686e08e9f06840b8885e8cb75474138827304aa112c31095230e0219a2225c39b2a3a0a1c138809106de0cbc249811d05e6006c357927b021a229a1b7c4930736006ca8e8287251e19cc13982710122188437282790d5e1d3c1b786d70cb63f6c77d8fb91fb2036c24083930896117ca6b436f84f21884a8e827104e619cc947828707361abc3a780f500521b941b7836b04aa3bec7dc94331f9a3e4406d850f09ca1b84080810725163cbc04b830123a24bf2492c1c70be9229e0d081ef83de4e523a7c649084627947ed8efb1f72036c453870f0cb619741b58fd91f223f3424082a5087e1d3c76e48a79df60dbc12a8669114e10d44408edc86df0bcc93d810d0212040c18f81a1038a0dba453c6691f2210d41318edc8737547411882730122548c1cd802d00ce032445392090e021c3c197892487371884a8e809104e219cca9186a30c821b9400f83c707960e6ca6bd52509821814a8f444b8896535c04e55258982131405e9512aa475474138952189261abaa61c7052985547e2d5859caa3b1884372867d093219041cc9027291b224c22e489d867a22724bdc33d12f525c64b885c112c524960328fcd1f223cbc180891f124a0d2c4a248d7919e0cec46b4cef99de345c67f948d19bd546e19e8cb8aa330cf463e55178b7a5232a8ac0a10349544e0f480d501423422a88c4e90b3d543e1a58a0ca6d31c6487c9368aa1b0cf4665550b867a291aa84c33d1469541e58f8351166d54163268754a6734ce47d45503868233caa80c34f215553fe05082d9051d53f6008801f00c601a41f58444a9f71c343324371817e02f41b854f9855e0dc2a7bc4d1099e340aa72c11129c925fe2eb897ea9eb22249cb54f3868a2e22a78c6f50dee30ba91dc57f247553be85c9256a9db0ed49714d2d877634b2a75c5db0e9134b61db8d2ca9d312d425180d4a9cf15446bb54e5812a06a2a71c70d0dc23ad63148eb491071bac441533fa67e18daa70c4cf280547ae87891eb1111536e2a8855715dd4b9e973886ea7ff4ffc5e84b07a9b62c1a8f6c55123d9537e37786f1184928265128345141153761a28b9890830ba437b8840a1ef16f447690f72109536e1a28bb0a9b31a5c97991910d79535e3f78772a67f210c99f54038de2500aa6ad43d01a950a626b94290b15534e584834517694b6e96d8856a9a3104c3334b0396062ea2a5bc34517794c4698894b70bdd533e053866a940308a450054cd85d21bf442054cb8302068a98ec5552639505658a834517894fde9fb834528294fde9fb8aa6a99315249e754c78b6e459aa62c32d1259530e1958722a9831b042c554bf8302162aa5ec1250af2141aa5dc9ed0d71) (q (ReplayFast.packedGroup 6 0x1544374806900ce27ac1778f9b26564cd42bb886f11d2206c17fc4cf0a450bbe1fb894f1162276c4f5870b118e1c1c48388ef0aa21ba403380630e3621bc3ee881b07f614941778ec70e761cfc7658ec10c960bfc3aa43fb8d92147418442ef8dd222c41fb894f11de15444ed8707120e1c2c463860d11ba1c6c437881b07f6224402c8525025a1d3417788e88e9b253c47788b107ee15444ed8707120e27ac06680c900ce15dc7d185ef247e0eac48042ef8aa221c44378879102220e482c85ff006e037403987670e9a0bbc30e875493d71c2c4638707120e279e121889893b70fdc4a788b111de154438a88ef123217044ed49af8d020fc24a0c64f07e122d697393349163253c1fb88b1122223bc0ec86ff0b822462458c94f019a032445a88b1133617ba45ac94f116a26bc4f3870b12821c1c4f589cf13be26fc1ba806900ce01949578f9b1e46160c09784231d863e2a786c06500c604440f881749d8701a403180671d8605ac0b88f0d1ea204544f7c0dd03ba439403948b1935e253c4e788b113ce019c032851f1e521c1c4f5870b255e2502458c94f116a26bc4e789df07ee279c3858941137e1ba438389eb241e0ba4267889506ea01a4033806500c601644089255022a044c0f888b104863e747638f271ea60fec097886501ba077430e918e93cf253c45a89af139e0fdc4ef89f12b8a276e43f86e900d2019c03287370e660d1c340866726621c4a4d7c94f07ee26bc0ec49b187ee276c2e085bd138526be37f9485128b001c4d848b5929e0fdc034806700ca001c4d781d90dfe1c143808945136215d47b185c113ce27bc45a82432b863c927b1c6cd13a216f477389c293cf01a403385c10a3e145c4f788b504863e6a4d8c9a70b8226c24d7c9e7000e26bc03280630aee04940bd49e7929e001c4d788b12b8e273cae4857700d2019c0318011003a11141ea89e7046e08a47b185191ec957264588007135e253c1fb80cd019201a40318011003a15dc193844512820f5412189e7046e27ac11487070bea57147c055c78aee01a403280630022007422283d513ce08dc1148f1eab8b27c42e089ce928b24bc2e0894492030f543058900929f033438480c9129e4a142f9899b8d9a224a4a7c94f0ade4caa4a7c007067a15bc4a745638ac6266aa97c75f11653cae034806700ca3cac18e864f2a5d570e28a8f22ab830b6c35e55bfa11256f69148870a6e318544438889111620fc41d875f26e14c869908644ab770f544f249df8a1e11ec4df854913bd56e632f94d68f1b1bcc3c652cd80724b3204cc0ab013152f62da94bc9ff3036c7fc528781b24a1aa88c5ab2a2148fe2d3923e939b16b44e6475780ba1d5a771c0391dc544563809114ab6f06bcaa155b580e2000c12355b385b20b4c06a55b1907e18f2ad7c7070d5a1d12ad6c6810d6556ae02a83e4a3ef03c4876469d8d3a47da949c2b1252556a61b1836101a907fe0ff8388ab4f05142b7817aab4b16f4842535381424d4aad1c679204a19b2ad0c08d012611f2acfc08f0126168aacecff71dd1566e0a48320aa632c3ca9853cd828a4f9436f92228d33105c34c93ccab331b5c36c810e81c7038c05655978c460f34320559582de06a2ac7c5ab2b1d1e763ce87688cbb1974370559383f2472aac8c4d109f1563ea8f85a32392073406a558d891a130a6a2c70f0cd130866a28c20ab17136c26f9016859b0b34aa5c5b52405509e312822f0c85278ea0e89e3284d34aeaa58d2aab1307140d0558798d2561619e8b6a859b0b34ac1c5b724050b361669202ab030cec1a78b1caaff138c1d45195817e4652166c2cd233d529eabc92eea91f023c80b80c900590dbe388948e859b0dbc2d594a7059a529c1f2957d846225f2abdcb8f220e2ea2166c399059a4862abcc33d2a712a3e19d8a8eaaef3dcc77d827f1f6555d619e8c86aae71a3c33c53658e1a4d929d2d3a504ed557e049955e95530d3c1a58aa8aae32c3c976556f867a314aab6c349166955ae33394fb209954460c59510a5db13849764da1a9f636828a8d1510b4124e66a98938aad30aac1588678aacf18848ec868f251e19e2a53d4a7240555961558276a94f16dc2da94a6aa5f0d1c1b651238c42190cab09122a18b033c86254a7aa5e25f21b7c6e524b61b941d186e50e5a07c41b751e58dba084ca53436f86de479416d828f07120ad475985b7064e0dcc05e921eaa5f188449f952eaac7072c80b51e58b6e25f48f28123046600ac31283e50c8147962d585b712fa0dbc0d091e5202e527e05e949ea3cb009c8f2556180ae1902aafc399005955761cc955b891a1172a9cd53918d6156464655398aae54e2a95c3452a5543a619f90e8aab32ec419e8caeaaaf299c1218d84aaab098488c554381ee04caa8ec2db0525546e19f8a9ca84f546c5dd43a5874a117293dd27b06824d0a7dbc6212a393e362da94269a8b35142ad95429db33b647db82631f19554e15c8256aaa306440ca817eaa9f126c20d554d864a0cbaaa3c6e5112555061a08b4286df551c027954106de08cc3128640aa97333c1a48c4aaa5f188490c867d042254baaa4c45b24315506372925b01560284aa0954786de191aaa2c1890b3d550e5ff8c050aae3022aa0c289243d3d163758f45211153c63878b0f0dc12ff6a788bfcaa7f21e441c8602aa7b) (ReplayFast.packedGroup 6 0x430a8d1c6830de641828c7c68f2399349e39581a297f3349c62d835117f145fe24491dca2e7035c03a516f891e107a8b3cf731f72097c7c848238b7a405441194c10e6544dead48746a21b03c430850e780320202865c539029600a48ba4a07950e288c1158a06955f08941138bc2951b2a345968225155d2a36114822715191e9606c934b0f4a078a7afc0351ebd40ce01a8072862b096c12b83150431400601880969fbb3afc2148f789f8300c401d8ebe826703ec0994f998c423e627ced04f23b53e6e2d691bc84eb1a9413a86789f3355a489c4f8b892e4c127bec1af13dd0e761ce83e6843b08748314f638f6e0b2a7afc26500e13d4e21889c49ea30e4c24084009e7b1bbc5b44f2b8de21bbc6004f29817a03442624f27a58e16b42b9817f0c2205dc283832703a204240a54f25867a2b1a791c31b06260e0a790c02b0052548a786c0490c8208da784c1d120650ace10b82b304a93c0624a839f08413b2e0798439010121763419337058e2172763c48b0bf93b0e02e805f06113b0618489c900ba45ba4f8c45523c1167e2d285d10b3d1a1e34385c50e6527ae15d825a93cf173c246859c93b70afc35c49d9828a05f211cc0570471275e128823293a315448f546298c52105433449c9860a0c240dd8132938f16ac8b349bf8e121d0c2f089bd892e11724dac3b513671acc4f68634936332cc1a88c3c934f189c33249a1a02214124cac48d0d2619da4c6c4b721cd25ee0f5835d070525c622d859c929f0c9c0f88382928b21dc3af94349283015caaf493b88de48f2493c54d2b7d24663278fd8920f20fc408863d05f213e23aec6f70eba4212480d1d5091e14ea47dc1c521951e0602d8780912f0244046828b112d1e7601980f901ba06143ce807291bb06f428b9542919f121c98948b181da018c0e99136914b12041c983fe914310ac23091a2843f09dc10f8676912b17ec0d9934c8f1700cc3c54891a696474442a47ff888603b430395088fd3188433c474d864e4c6232ac6910d79193634886788c97075c1bf946b0bfd180612186548b7f20443ff4527836227ba104c0df00e901661fb80590412146c29389190a8e16fc99a45c381ba21540198f988a4f0164104851b0a8e0fdc99a85270b7f17042a3905c841308240ec82ef930a2442104c05907ee57142c0894480b316fc06680c90bea0fdc034806700ca170c02c86eb0c96422443790150c02170487890011f463cf478482ef054a14744a080f7037604c410491728c0316fc477806500c61802325c05907ee16fc03280630aa223bc300c177079f0d040f8899480b30fdc2e180070b7e033406485f500ca018c02c864b0b8215240ec8927137e24449e0817703ae50fc3008833100a0eac1e789b308d20d14431464b85d6192a02cc5c30b7e033406485f505d60164325d06f139d01661fb806900ce019403180590b821bd40ec892720023e8c79e8f09112a00cc28e80f702ee075c32589bf245a27642ff88331062209480a8209201a4434878839322de4442325c51d0dea17042ff88331062204480a820920b243c41c7916f0ef5170e2df82eb00ca018c0bb81d70b8641bc4f845c393a20fdc2a8953f266916fe2df8527123116fe08880cd019217d41fb806700ca004400e81250a36170449381d913be3e8c79e8fdd02c6001c7af80dd0b7e0bbc152917f23523f047be823304f20a244318f008b7f1704441924d137d146e28d88ee85d70bac1a643fb888e19da175c2eb129e22c436b83958a8e11ec1abc5b523e90bbe03380651f460c0479e42eb85d60fdc45886e920bd0bae17783f71162253c1758357072a1c1c4bd86e90e16154438d88710a3e06f42e185bf07f622da2dfc33d0b7d18362da8125281d170e408855124aa170c19e891e8b87001c1ba806900ce3c3444e82431d863e6a1cac70b0e0e1ba44e4892f05d2183438d887110ee21bc40888490fba170c4da8007125e27240de85b911f60c141a387490d02195432884870d8a0e5427b83ff20aa550a2e1c007134e170ca1f460d800e269c03480630a8e11ec22285c3800e269c1d583d50c16271a2dfc9630b7625a228dc33d12c50d5e177894f06ae146c4e8435787ee170429382ee85d70bbc1fb82eb06ae1704293c33d13190d5e4a788b105de0bac1ab892f0e1e27244e8832700ce01947958f208a370cf44b8435793a20ba41ab89a106a225c21abc9b10a8e11ec092922c85d70bbc458894f0dd21c1c38582eb125e0ba447d8fb106110bae38587070e5e0bbc1fb88b10dd215442e185bb0b7e0bac49d89d705d24cd44d0886f0fba0c241ab84cf07f626f21abc375054a206c00385270eaa0e5420087f90fd20cf41ab42eb87ee22c42a882ef0dd2146c38d886f0fba206c29382eb05d20c24326940285d71ba42a8871b10de206c29382eb0c1a1ba4a82460d80ce019479442eb8e160bac48f451b87ee16ec385870700d2019c03284cf0a363c8c30683fb11411836034806500ce3c8c3858931048622921fdc6cd1dcd0bbe4a788ef07ee0bbc4ed88b10b721544374871b10ee21bc42487dd07f627ac38588c70e0e241c374830906061b1c1a387490d0219421fdc6e90e0e241c38588c70b72147c4f385510e3621bc3ee887710920fec1a388cf0a470bb418243fb8e921a0432a42ef93b622c41fb894f11de))))) (q (q (q (ReplayFast.packedGroup 6 0x37a41448237036639fc107911904c639a2277c0650a8e1b9436686d10a7613bc72d8e4d1bd23a5488e8289046e037473b83891cfe083c2148297208e39a461f8e9c89df0dd437286e707d60f8c0158423046e13bc1bd89bb051908863728d74820b151c0bb8d2724ea0724082872b03520cd4371817f065e019436686d104420e245018a7f0a76390c3f5912b052a0ac457c8df89c87177c80b4a038e561b3436895b3202e177c2ce84950a750886111927503920ba4371832f00ca151c36686d106f6088429d8a7f051a280c18590ee94ff1b943ae85572bc65732501d35325020a323aeca0314fe2c22110c37b068e088c93a81c9020a0cd4032812b0d9e1b4c37186e70b7214e495089bb051a0dcc89680bf052a0af41108df900a2297c01683c30eba345a6fcce4d1cd23a746f48e9501ba10a46b3c26122fd04fe09f927494e704442a3811b02fe0c9c0bb814510421b8c5398d0b8aae0d046854a738222151c08d817f064e05dc0a2882109e60be439581a9012a576c5398d4188f23a6a539c6e50dc637e45398da71ace341c2ac8d410972369416386b9218211a26fcc943068233924a1c469128618f20f1c8210a8e044408d817702fe1cac0f195f2827f050c09f872b0c22173480b94b49b0b0a2411a44ef9bba390c2938e5883c71b8c0f18557067a2f9a0f1c1110a8e05fc27986e3065e05dc09f8d8506ea045439584ef0c2214e472a8df31d460374214807321ca078a6c3c72b0c22108c25d95c9208e0a5415c8e551be63a8c7398eab1d0a037461fc26322fd13be27784f30dca1b8c61e8c3f2bd231026c2c5470e561b3437186e70da23d2c6108d272542578c29d48218a8e044408d817702fe20846c28d870dce0cf45ec4d878dce05146fc4d858dce2e2c0a28b249043151c088811b02fe05dc410806502561b3437186e70da20bf419783351b0a2e2c5cb81430a761bc42dc871910de40543ee94591b0e2e6484983511679361e1c486cd1b0e1d12a2cc6e70dc62e5c3788347060e0bb459e4d859b0a1b8c37393b29b0f0ac489c4d8585d2151c088811b02ee208409586f10e3221bc3ee8307068e0be417e817f02ee1cac36686d11b0a14ecaf94d858dc605fc17e832f071205dc19a806503a2124437295b31aeb08d473048219042151c088811b02ee0194095817f0dca1b8c37383ef2be235d40a18145065e0cd4afa8d871b062e3c60d86f105d2361420b8fb1060e0d1c1c495b328b136166c295570c2a194c184876310a135d63738d752beb39542fd8ea8abe3151c088811b02ee05fc39585392be257ce93a94b4abe31b9c5c58df9864e540a410c8210dce2e2c19e8c889043151c088811b02ee1cac30885f90a72046c72a8df31d4600cc06e842900e620842ae440381ba01ca08dc11b09e640dc74d411b9caa37e408d84031dc7056c74744038806151c36686d10a8214fc21c8c451c0a38d406c80ed2a1203dc22f8ee288071b943738a631aee08a45c5411b9caa39842a386cd0da257bc2118e8f02b638d407b95b70f221e643f890bb0ffa40dc21c8e9b1d4615041c7811b080557be3728049046e084411a8c4522ba0a3a40fc7f3103d37e62fc95f11caa03b4af78783188a020472b8df9005e056c06c81df1c4d57c62fc803f1caa57bc6228e8f1c0a056c06c81df1c6957be211855d1d1e207c0ad878f2b6e38d2af6c6e50dce360c5338229171d57ae198858aa9ab56cca6a55e98dd6241c9be45d588de039c24684c483ef57246d581f70ba942e685c86348bab175406a55e78406579614c8246864706cc19150b7a16e01da239c47307d5578e2188e9aabc318549f655df8376550aaeecb9d2bb70d0468255d98e5607b42ec8610abaf1cac0f681d30c2157562f491b2920336ac66386cd0da2240406a55d388f6273aae6c6e30dce4bbc3728ae30456355e6c58d571b85353e2ac95cc9a6b353c6ab8d34aba31b3cae7c091012619f2ae6c55b1b05572e37286e7224136ae36686d1038e070c29f45d58baa36aaae4ccc70e5618442ec9018ab8f26c46e251338d9a1b4420784910a75331e36686d100ca01a42a04bc9887231123f5c72b22651a6e5e4833d198d0f0634d91f682371b8c37384f300820e3c1e0811b1af2298c30a86ed228d0d6639586d1018e567c2f743018f2e0c043f583589d43146428b8ea0ab8b189c33c54b98df652e2926c691249a1af2ae1c9eb1f7e1af2adfc6270d4219e2ab9c44723990e8e37383a2aabf0acc336553f8a5a4132a98c65b0059548e9159206a9831b843368219298154163508662a2d3005c8b454c185720c5c12a54bb80560952a35c6a12039445683a911527bd503ea98802ca527127c94954038d424f7a9e0d4bb0c794cc638485eb0e8d26761a886f10a46267487c532f87664cba995c49f092e4732989c7070d421992291c2430a4526b67c489ad1d7d3e267c4826304c23dba7c4cf6704ca3e22758c05b1d614b9e4fe82c715ed3ac602e80611d6121f61bb829b10f94b1e10791da9ec73d7c1328f62a55f1c440a285409dcf1b9c773524da7be464483a523d8b7a3ea24d0c6ef0b76417a0efc0f7035e077a071c5b51341011602280e2a3eb4b1c2d6856123d70154282506da0b2133c83647ad8c4e55ca116c7b10f661eb43e7822ca3c311bc0269232a3bb16d428550c389b2) (ReplayFast.packedGroup 6 0xa14aab8dc31cf238c410280f7016a04c43c887c5050a39e436782d504f2064471f826d1d22193447d55ed816601daaf4c0b304f2577e4318e04abbb3aac751864f1ce5576e28c8104ab93015c1f5447380a21b943738472ab2b0a1436786bb0cf111ce1cc8472aabf4a9c33c55578d761b3c73082830cf1450e37286e7002e450a95bc6e505ba44bc898808d256d541671a90d51c814bd6829876d1d4302cc03940b585fa02d405781bb23523a441878e6e9d3f1b8c97a4e278dc61b9c25484ab1a65370e1108104909b389c28c8e5c84431b8c3738221109a15242a88b96909b0884371884d2bd9088637286e3044257b42a68dc304522a0a110c6e50dc61b9c2a48551044138ce28c85151c6538be7178e9f1c323a84082409b813637526a9c6e3065e3792426c54d177520b695392a50521078e36986e30dce1b442c18d532ba2464490d40b38166108c37286cf0dce3a6c1f186bb08d619da059c6cf05b609e40f1842b1d4e02c435d82fd1d1e057c0b581711c6a387c72a91d301663812346c48f0a66050420c802510a5078e21186cf0d9a1b4c16d8df301621aecaf78c452a0a198c1488ea3254e1094753817302ba0c82059c2850cf102c637181e281371e5c41687910eea1cac13c86b108be11f404d884d0d7648e405880b31bea1924346554da09a19daa82c42305ba0b5413c95ef188a0204023829100260064a82553d8102011c622872b2b29541662286cf0d9a381470f86bb10a646dc8ba81430cca143c71a82b3020a0bf475391d302de3952a81c1731d1d516602895caa8af1c044d3c68f134d002e00583fea6c73dcc7c882611db94cee2bf906ea0973efc15987ac83db07b43084f8b83b21b8c396860520963e2c837473389ea40543608732a3cb479411a4f8b89223e2c2b885a9293e17d2985c34b069e2f7a950c3511e1d17ce2f98e4301a949361a7953ca43b308c64b83491a0146366528c31069234328bbca0f13f2294a8a8d5690d2a1af2825c7030dae124482585f5293e07344f8512d99ba0d045b850cba492441a861c32b063943060759093809602027c5c57f0ae217b249fc93f07c5359e23885911f1508e61f4802b047107664c88faf0d2249349ef85b90c0e076246dc33b067a236a4a3c9470c3e1a5c3838d670cc5251e30f86970e0e251c3314f0989b2504274cc4310c8139de267854d09ed39361ea90c2928f1b9405c89e50862251c8b64e43818e030c049808f22a137e696a82329b571c049ae4d87811a023c0b181a49aeb23e41a089989acf031c0128697110a12e420c4d41812602449854d0b8db21b743314c3fa31a19ea54cc7070c4e541253fd21d05f529ce015802905e9280e30f955e939f07c4092924e8b9f113c2e7859c93770b4ca7448218122024c8c147a587c24cea277c5e12295103e3728d84878312648b24395a226213208dc11b172d04fe2288676826b083cadc411b87762e1a082c11b020a3a3a08dc13f0a8e1b8c3688cc7072a273a082c7a5023604142a381110d9a1b4409a84ef1b56150420783c089df041409a8381027e1b9c2779503027e13bc082813507021b8c685813f020a04d41c095dc89df1b8c37384ef17150cd62078540826b04140b6833502361b8c6f98e351d0a00cc07b80df02691e9609f81050dce1b8c97781f128ad0f0639580ef23760f0209ac0730ece1e3caef81351d260bf41be832e87831b3436986e3252e0e04894954c866b046c09f81050a8e1b3c36686e30dce1b4421180071a6636ac2a0853f09363a3c0b68df308563a6c07895d1099217c41e086bd22521992110cd8b045229b20f1c32f1d1d04fe0f98104823704140ab8e8e820b151c088872b0dca1b8c373811b02fe05dc032882109e6041409f82210bf218440e889bb065e0cd41ba8a030a72078c72a8e9b07c6117c6a087a51c09078e211901903c60a5415682b11caa37cc7518e731d5603746b34a038a8e1cac30884910dca1b8c5cf8ba5142e089c2ac8a9916d256ccaf181e293771b9436786e3028a0c4c5cf8ba50ab22da4af1860b1a8a2e82110c1051042151c088811b02ee1b8c110814509df4bdc5ce42219042041409f89bb0dc61b9c977822309e6151c088811b02ee01940bf86cd0da20cbc19a95e304424bdc0a1853b092256cc1c4828d0526039c940422180ca1b343688b9d028614ec11084911e1256cc1c484ef052526ee37286e31376155c5e18a23044e2a924ddc6e50bbf286c5da8227153904fe082882109e604442a3811b02fe05dc37285df027e35d22efc6e50dc605141938b9f25ee2e9450b8b55173a15645b484b917460b1c9e0413f820a208427985470222046c0bb806502fe1cac371832f066a04fc308849103a256cc2ef95e32195177e03286e50dce078c74d8e6100ae45dc1f441e387120d1c39586110b72124437184bb1b0e56a45d39325174904fe2a38111023605dc0bf8821027e078a277c0e72b5108862dc86e31776177c2f095b3177a4d8c1c441e389e60cd4371832f02221cac37286e70352349c92780a1014a49d427780331bd237748bb83ea827f041441084f30dc61b9caf192ee820b208427985470222046c0bb817f0e561b9437186e7022a29cc197833503c60dd40d48d2724ea04fc0828221249e028405284ef0a7226ec1cb83ea93771b9472d8e991c9a)) (q (ReplayFast.packedGroup 6 0x4a526fbc0e5009e409c056427f9bee3eb413f8f6e9bef0a0413e8f689beb072cac44de58d5e126433e445188a247326f0d063202e16ac42a4ddf817e09526ecc20f1555375e2a8855719e5370e1cb841899f333e43964bc985562f22695c2b3215e0a42136c08124ee09b256bc0ed15ad33e626285af099101de07980768cbb196433086e08caf195c32e4cc98e86312636a867698431c3c12886648f73098c1044077856243b2002c7b921a21ff43b38401000a01da5fec6bb09911e6606f8f5e880b1e643fe840497f3147c2024bc985060b8a55ac1d315692c6e0e7814a95af10e487390308f6b09343da813895ab018c07580d4959f022415090e2849742fc1254ab589261d0430385f49557412493e4aa98182020247dd317010122c69fa808090ab02840d4484d9a36155c67c482d816a0cfc1a18b36900f2fe4664834918911f166218d230692330a3cbc79717ee0d4462c4797869e0d2c5f0475797f20d3c1a58be28a6314c429586e08d1b1a345558ab506a22b5a346caa915660d24565431197fa34aa11dd0131885086e5fa835118ad081e58d8b110aae2bea102c33d1571078e5668acf0aae2b520b0cb0f244504de2d59544816b0d041a2833d156902ce015821b0c860faa04dc0b5013602cc6ed816102c605c40ab8dd71bde376408285190a2e37ac6f88069026d058605a8de50167026c37182db02c20cbc72480b302de3a7a059c2db0dc60584197809b1c92055471580b31c26018c08285190a2e3a247468137838e04da0b0c0b300c6026c36686d302c205b40b9815b1c1639447128757020a146428b83251c9e394c0e9813682c3026c724816102de3a2a0b0c0b31c26026c7248063020a055404d8e490d9a1b4c715831f0a32145c0e28e891d1a04de24d92b68167026c0b381611c91026e16d809b05fa02c204dc205016602d436786cd05aa0b6c35d809b026e198c12d815d0626379209bc533086e12743468d528137081405981d7016a0b540f1809b026e3b2c6f941378d9a1b4c00b8255063e05cc6f9409b80ce123c95b8437016a0b7416a82db040e005c12a830f2a7a10dc00c91750a1e00bc0d580b505ba37640ba856b026e013402a809b22d9081e7658d53061e37920f1c6bb040a02cc05a86cf0d9a1b4c16e82d50cc64a9441692a704ae096c00b8201040e0c7c0f184b9010237ca103c17302d637646f58eb11bba37846eb803f011203dc42a87910ea20e3c1c98de908e637b20f1c067061e078c2218de4840b02cc0eb86cf0d9a081411d86bb040e05e40238ecb0cc6557a103c6bb00ce1b3c36682d5040e3a9c18884a908724adc331814104b50c4637186e728c2308211dc1d7062205f2102c205016a37ca102c1671c3e059c37182db01660cbc187831304f21d5c718823b1d22215414282890f2239e472f87c5040a0a84137475785b61b8c19783130d9e1b34082850f0d76127433192a5105a311425c8dc31099127681680191d9506e624e81b889571b948a041b9ab72197c0158420816702d413c80b31bbe06e47378e6502ce056c7078e29020a474c28c8dfb179239aa0dcc1731cc902ce05a80b303720c440af8de48623019416d80b51aa6050495b81451c4e37ba0dcc0b3029e056c70981d701660b6c0ae820702b60b540dc8e8a840f019439586110956074495b41b984f2370c72b90ff050637fc73a80d90072081a059c2792b2a02cc0dc831102e638ac8e9816902e6384a188c1731bfd06e6059959505b609e40dc86cd0da63a7c11d8167064106e605990370d761b3418886d10a82018caca86d305aa0b6c71392b701861d5c05883251162072c7178e330372041406c8df6837338cc0828e211c2e387470482a703711d5e36686d302ce0c8405840b38622565405a86cd0da60b6c13c8d531bb237ac6ea8321035e474c6eb816b1bde146409b87990ffa1aec059929b1be90c4605a8df30d9a1b3c16e86bb091e10e4332808104db006420d423b9c0638c48e98e1a830703dc3ab40b5816a037474782db0dc60cbc0c18311061e0bf4af482852aae02cc81987670f1e434411d8261100e39ea11dce2910aa435470781951c7102d674782db0dc60cbc0c1830f016a0bf4af482852aae00d47238e4504c2201c86887672bd9060e05a8e551d1e060c0af8e351d1e060c0b58e1f01ba555c16d86e31d1e0cbc17e803525ea21520c1d5e9050a39ecaf4806b0dc60b6c74780b52aae0a141978183047605dc0ca82fd04f208143cb80dd04d91e5e7258e250f2e38da136d5e90dc60b6c74780b52aae0a14197818304763a4caab82052bd201ac37182db1d1e02d40bb8195065e0bf413c826d1c6238fc3cbc8fb21a909b6aab82052bd201ac05a8177032a00d413c87971c4609b43e3876b1d411e5e0d895e900d61b8c16d8e8f016a05dc0ca832f05fa1e5c9a687a70f2654123cbc1b12aae0b6c3718e8f065e0bf401a85f904424bd409b423b85fa05441898e0b1c22385470780dd054246a20c1c0b505b61b8c747832f05fa57a4142955700d604440bb939500ca0c4c0a292b71c4e394473c8e6f01ba0a7c8d440b583e63a3c37182db02ae05c40b1832f05fa57a41429557016a386c7088e070442064470490d503061e5c19b823b1c2a0c3c8dc8e0e91f71e443e2826c816b3a3c37182db02ae05c419782fd2bd2) (ReplayFast.packedGroup 6 0xd449c245238df6148a944c697203946ce2f291b2a4fb16f4787527785b638dca8e52658e024de498f91d924a30aec86e50e7a1ce4162920c12b0a8947ee2ab905ea3af136c30651d38a92417499a46018dfa0fe430051b98d064dc49b951a9a4ca485a8c3d2890e314566268907d0b160444a65513f8b624562436c55910d9443630a94b8a203124c6fd50ff8ad614f2876c3bb279e439e9c98634a1cb15cc30850d586ca4c0a85fc559265d3b2e88684c48473015c11c4bfd89262ff2116c25f04060a0406d803b04591276386854084db10e424780ed00c60ab4765849d04da22c4009870d252e475418f853ea07f06cc0d88882a0673eb406a85e7226d3eb62f291a09ed3563c22c80d51ebf178c09b4f458d424732083c10705e93c5631082cd07a2190277bc67d0cee3bce15b86ae9d634b6c3594ea18d060e7274fc61f28213a361638fb89cf318544994e758dfe4942530ca610e8d2b2619e8ac89cd70bb44324e658bc2394e27092149c9f216c724c83b29711f6e3ed82fa9c8f0fbc2a04e4581b6119a71fc551266938e61a590f09c6f08d488f82369c67455433e4e2fa0f20cba522c33d148938ae19e8a429c5354345e64e2798e2389619e8b729c47133c377909c9c4306bc88c4e178dba0bcc178947c9c2356a4998869c8d571aac3a14e0b87a2191a530c387070a4a4c3a24a5794ae1fd453043a187421062704c1af1e2937665b78db796ca296e1dd8b668feb1fd452b83b314b5295e52b87f4903f1a4480e455d890e17ec28a83ff103e15720e7c1cf05720da2670c34906a2338244ac42b112a43942014db581f21e2a6ccc427114901360d2804d03453496029804f034d22968eb88a49963016c13182992165040e081939a993315bc89f4c378d22471a5f8cd1f17e1309e33e829109324c1a60cc9e31b95272e4e58cd69823174c09b4c0f805609dc15b884e960718bc6ff4aad907e1f54974863693ab1a443a24675a31e1eb42a18674939b1604382872493671c64880826892bf1a548c34933877618d2356c6f1136630cc4af86ad203a24cc68749b392be1ab437786f10dd222143a28c2506be326419d8d02933332c45d946ad8d5a257a4cbcfcd1f660cdc7a6495f8dd62ecc3758cb090e71b0427b47c388264c7a356c9b30d2e1f0c43986ad0de230cc653835f0676343a356c9b30d5a1a5c3e188730d562ea49fe86ef1b2a4cc458189d507ee5352499c341175121ce35686f110e6257c499893129be300c2eb91a50826159c29e81cf2031257e356887312be265c2eb899913970cec63449998826159c9c549978d5a21cc4af86ef067632624afc95f0de2175c8d289cd25d60d9c4cc8997139527368d289331262300c5f983632031272e80c8cd690e716c4439496986be4692439c6ab0d5a1a0437886c110e6257c4e691a512d224cc4988c1917e615641b18d25181e0ecca1586b292d346944e685d708461b04975836719ea156467a8997133253a4359945f2855257e3778c99067a2e6a439c6ad0dde0cec43991a5193121ce3778c990de21a04359885b10e62f744b4896d06ce47dca0c895e93671bbc37686f1186e36d46cc85d725d6344c19d8caa8f87272c6db427f8126125c948427b84fe3bdc777827b1de51e6e0e694ae863f1b5c36f831e88cb535c33c43f185b60e121cec61513650d5e90c839d0ced0aae0338dd8825f03cc81f412d87aa490428441178e1a045c7088c9a822f04b408b85b5155a382436b8357024a151c09783f10b72167436b81170c1a464c1cc812512ea16d41fb8e0b08b211941f38051281a2d0c1a28ac103520a4c14882ab03dd119636b81170c1a1c1c16684c087e3382455681170b6a04b409286d706ae151c097908910de405443888050c1a464c1d586d507e247ec3408c5703e206a404a80511c1631f43cd9219088e11923cdc3e7030b116c33b412fa11221bc80a8871104a329c26b85c923f6315c0f894bf034504b608b8aad1c121b5c1a8812d06ae151c44185c9067a2ea2096caad1c120d4408b86d7025e04b4441412f822e1b5c09681170b721b5c2da859d1c122ab41a882ed0dd24224855886f0d021f74182823d0c1a1b54ab5412d8a8e0d5a08bd5371c1204b408b812f0daa4e1c493412f99660cf45da412d8e1a385c64d41178dd24df45568e090dd21f9c4088c112a6e309c17683511c42153426790891e8a220c855886510de04bc09685c90c321f7418282a7067a39dc49383bd022e1e243e1879b04de061419c4e21984e385e3868e11867a2e72613c70d182254dc64d8811184e2b042a688111836209470484cf194e31f42e491070b120eac2238098984f1c3464d8c1b1c1631f2608c3451c1d2ab63878c111559306e2a693ce98231c3c7088c3d1c1243e4438882510221c3461383a3183615349e78c110e1e306c7058e1728fe30ca70bc70f0e1a309c60d84cf1c16385c04c48b3ab8a0a3434088b29c230e8c708870f180a1c3470490f910e2204461386cd183651ec8138c109c3b04749274e119c1243e443888110e1e1c3461386d527123044708920d1835385e619844727893846267854d09ea0eac1dd864118792ab6556833f17bd382e38687070dae27c490a81891c15383e19f8b429c174cac2fa4e098e0e2ef4383833d1975381e0e985f49bff115433e4dfb857a))) (q (q (ReplayFast.packedGroup 6 0x6a489d80bb00ce018c00880ad115a0dec4d648ada276382c39688ad1cb13cd61a681a92276108c1ba8063068e0e2449592030e5a3cd445681b11c1a377401989ee92570d3406680bb05b602ac263474d8e5a019c0318011003a473c6f78e6f04c2397a28dc6050e9a0fdc03280631bbe05f40ba854702220bbc38e922110e224ac408851aa443404c43888110a3622de45b88e88a37495428d51598b7a45627c9c2431f251d36302834d0e9a22a289dc011003a473c39651298b62480a88ac2c325b11816256857d222a181437386e529f9445689f834ca1f70afc96c502b8afe0d34032806303fa05f24e1d07d13853d562d392269e6b019c0318eb99e9e3ae41308f549e6743443b387b89d8b161422e45198a323cd2708c0ab052522a6175806900ca01642b788a91ffd02be05780729bbf0194031856f02f9270e73b89c29bb3001c49a4d419f1e1b6c90a4d0b84ca3b1257ec5191e652b360fa9514925f1bbc378892e8db31b7436c86df0cd24bfc6854aa9888e403247dc6a122291d762da850c8cc31b54906412d8aee04b232cc625041e190a2efc367266109b670895a9238d094ea6d8afd0a9a2bc2074c557152d01ee823827f0ced012e076804b008e0202025c07b009603a40b7815504da197c35e40e9809640b407684170cbe020400980e9028644a435e40e98096197c07488b10d7903a6025902d082e01ec07680810026197c031825301aa1af4129841702f215ac26180e905c2026c396846d231d0a2e3ae85de8383023c0e042199bb22e441d98b80838b5134aab8ba881d30d741c3404b8096094c0318219051603a40e28081002644ea21ac6e71a663a9a145c04b04a201ec32c8661086a3a3c14544358096086418d807b02f203b48ba848f0ad6132210cd02d0432198432c807b009609440a292230da60a2c0bc856b20550a2e02395310172020210cc04b04a601ec03180e902de0204009902d082e4a449e6404b80f622c4025838500f622c415c8255002e0204074838a809722c410c8c4504660acc025807b083209ec14584351bbe0954017804705723ee477d8fcd11f605740b7852d1e5e3d5c7f081bd06ee032a47dcf111fa648847ef84f325ce2b3221ac017276d086606980c111f501ee9db807b188a05b40b3848f239619ac261411f867a2aea025c397206210d4025823300c62aa41cb95e90cc2197cae5841909b2159487d811f0432350401650fbabd243ec8ec83e6abd347641f4540f8e860dca7f6c33d16d116562ca849707493fa6388854123021b7c1b74c318dde30c27f3d0110a1517de1a88c5c86df0dbca0745198a32147c28b8fe68a333fa428c8fec846740dc10785f7041e095ca6b8049046624f411b55d9824e142267ac4d719e94e3637084e789d2139a786cc9909c64e32273c4e7005917de02482370c3e3c32202c7450bed04c6202813094e315342ab8a70880b14642025479a6de034ca6546b78d6e1a044c893df0a8e51e2aeac62128563bdaacac74722021842439c81110e5370602782369b4b37046d285c11b9d563e31782730cf14a162a3928508f55626274810e9e373c6ca7d51978122465aab6c5170265557e1c2838b03f637ea31cc615045218e2aabcbbd0b922e72a0dd41b1b895516a3c9214aa7b15642ab8ade9e3b06cc0de8f1c9bbf377c040553180c6011ca985523844e08a4553550d823a0682a82c04b07d53f8e270853e92333f8c48c8f90a9bf2e9c2a68b98a9ab53540d054d9834206a42d5956280e300cc06e8070a9ab4c540c7429781120a5c87154cb81e61322a10d421284e22ba798c5150a2e3cc22dfc54b20b616fc21654bf8c2a4242a5cc70b0ba21d1aa57c45523991f36ab4936e8eb73fe43e6875aa93b493463a547f8aae41f2a3ec0e90f05518698194d728c5517e1d582230c89511e24c845ca8435084320542b8d4a4732a10d1ff0462191a869c543074a15020b0c0c5161e1c448698160a2f3035c8bc541989b2491aa08d56d16994ff6172828aa01f403c5a253f598ee155c63e53f3a54e26b2807c33b16b50976807825d05761fa23e2c6d90a811e5e3cb87c4a7d31a44277430b8bd20c2a9e3c35121e14f161a89084a7372e7c19e8c9ca7170cf46424c318de21bac618538787361bf46254dbf93c636fa093c11f024e00b2880c0f122014e162a593e899331c3464c479d835a1e7244ac03711292fe62438bf8a6fb1bd49f94f098dce3c22793c1fd1e4d4dc62d289e6934b26948515307819e4c1a796c4811e592ff60798bfc939b16bc92c432b865627320e7c31b039d4d7e1429446916303ac458482d84f220b22e7c5a50b9d44ae046912aa627189c98942758c5609d29a4c56b2bb14cbe16d828c86b3030c1ac5173806245ca314c70d0c5124ee246893a919f1454467497b864e25ea8fac7092ba9072626c91f4831f07240c75317893e4d223acc05d0eb126964d294d8a60f0d84a4e50878b6a4f1a0f2c5ab03c9368617894208cbb10c48b6452b892a48e4826852b0cba36823cdc5990f3540060299086826706d40994df7851237da13ec27d20014bd60e59280a5d30ae412d50e78c2a153487344cb8776155ca91437986f2132a96dd35f0e394ade30a94c9272624ca787c5c11e1d4a963f08304a5371bf41fc86150486194a840c5b521014a5e15f9186a52b) (ReplayFast.packedGroup 6 0x1c84348af800e22ba4c2c00725c925ee003913092e3001c9404963800e44ba0f4c00703d1256e00391e292a7001c8ea4935800e411a498c007232124be0039148925b001c89c492b800e41a206ac00701a9247e0039018805b001c0164911800e4042477c57f132123863169494910b22142eb84931d9516662e89214879f413433640fb969e0f3c07d80070b561a447d7872d0d9a1b3c8d989d50e8619dcad4859903ea349c56691e10349173e8fc83f68a371a442e883f70a36453c36b870b0c9a49b42cf45a9867a2db2227c6150df253ba1e7c3cf138e03ea1e7c5cf200e173c71288e111de173c07d892b169e0f3c2dc85e11a660cf45b6844f06be40743408f3d1221113e795905e879f247c975833d11320f3c3788b20879f0cf45b68717079e02ac2d4887123fa20fc26686c50b3a18dc227822329960a4a495c00701f623842e8890d169e12d425191370dae4852470c8e11132173a470c8e10981247e19e92ee91c303ec5a788ef0b9e0cf45ba85d111c2231c5b248ef8c0a173e47785ce91531b1449945cf8b9e22a459c83450f962ada454c0fb18da173c5a78c7318ca318c4548c65077631cc2e885a525e631bc8738f4b18cd22a663595390e4b0eec26586bf0d824b4431a45cf98e631b407d8c710e4a22a42e78bd506be4bac80e85b90ba217843408c6b2a72319c3778911a1ea1c5c0eb88772a5e0e222e7c5a918ca254c3788b390e320d144388ab7107e1cb405585cf18d64ed436290c9146d173e00386cd0da217442e784b5226d22a63928c6501f6318c45492eb0ba21302454cc7318da22a45ea85d10de22304470c547227d2306a009206913f08a444f489d888e463a3e5c007204e026c96a88cb0d9e1b3434889d5132a09c44c687428f5702ac04c81a7088e50ba3a6c6272b451c968828c4c8cdf0b8c4bd44bf847e0f3e19f833d152508fe55b8345167103ee11f86e3204e03ea11fc89d169e03ec1e7900701f62d3c1e7833d16d60cf419f80fb09a2238454980ab204e1b3411f93b516d908fe003823e879f31cc0038c6909a2254c59c8345156e02ac81393b50d9a31ac11fc1f91a1202f406885dd226d08760558290839f001c8f441b5856a087c2ca821c81f703ec0ec823e826346741e7864c81f719bc11f88c101f604c4383869725e6428c80e83610c4e463c9958543036a1172098c0070262073c4d48d311a9a34b46a586ed21ce132c69e8d4923ea12fc13641cf8262001c7d781cf0e4a135c69791f504da0b7c32a4725903e2ffc1768d391a6e185460f86910f56210c92b8a592b82089c56d41cf903e0eec26881cf1ab2302430a82ed0df642e20e7c81f0d2213441dd81cf180e0bb437890b90996184c6a88677110a111c6a194671835073e1dd86150dda439c85c84cb05da30144428c00836b00aca0341318d220cfcae08ae081f723043e588c10e9a08fc348872507c60eec26889110c921c1c31392f3231e428c3d685b9137a111c2a1859503a60ad42c480292722530480b8369104e073c74e8e2d1d2a38f417e8813091203ec0da8131220d244639283bb047e1a444888cdf19ba1bb48738cd50996221466c49118676230247ac0070d2219547d78cc90cee464436a89d48e4b1c94460c23f18da31946348c7307762d3c6328691103e2304a328bd491df521c5a748e9804e52b2463d40126f5230663295390a9a221463348b79532150c7a245958dae0e942ca91a0915b1b44396423f847e16c4260423f847e19ba454cc6d18e62f5463586f1099508fe11f889d98ca226619e8b66847f0f8c11f864a8f970cec66b47c598d20cfc56e474d8676334a11fc3bb047d1c9619d8cda8cdf318c19e8b648c9731b4302c33d16dd0e761dd839c8ac7001c27389710059146e2d285d10db61b542ce866f07ed140e37084eb800e455223dc44708c50fde2e8874287b70eec66943cf8c5a26f21a6c55120bd0bbea4086b285d740a490a40ef86be24b2064c5d10c2101a62f0853e80cf1a84978406581de4c9a008d33d0e2d001e1a68011065a004481582eb000e1c942c0893480c700d471040118022227444c40598dbe1f1200fc5b9227d00460088dd8803b17f4359801b8b7251d2008c0110b5618144548059069a0c9c175801107ee007400d891111d2231c47a8557202621c443c8811107251fc08883db0ade23bc2dd91d2803b01a403185630aee032428184448037261430280110e5601641a6832700ce0bac0348065003e006c00e85b91ffe4a1427582ee80cf0d343028059064e0fdc033893113721bc48fd4067869a004430281f100b20c9c175872b07ee007c00d801d00ce13ac23d82ef85ea1b84309833d12b6247ca70896280cf0194031856f02ee044419e895b123e155c4c9405980b20d340f88dde80b3004430282ef069a016498c82eb07ee019c031892f079e1c6c43c88390a3615dc32581d70bfe516c2dc837f0e8d192e1a68059263224bc38d88711022019403181750b5604444e188b68a370d34033806500c605f43258ed8879f0fdc03280630a8e15440be83cf11dd03362a889a081930d3406680c900ca018c0bb922d06fa2302008d1bd002111ee4ef95d280230d340f880108177090c3e5401185de00442b78cc70e590046302913b0a3611ec3a6816b03523cd4008892b00ce018c4d64011869a)) (q (ReplayFast.packedGroup 6 0x2a3e05a882d151e2a42911ce990ccd104620885eea4430eec67847c38e1a1f0a615c6ef0de230aa905c33d18dd472e8e5921ea40f2cc419e8be495632ac419f8be4a3ff3c841f251fda20e2eba11fc715047d2b0e19e8345158547ee5028345143947e61c2838703d624aa0b2c16502d60e1a4efc3cd13bd34c6372863f1a6147de37786ed174147ae1e58640a3d31fa48c186a708b94406880931e83ff2ffc0ff51e3809e014c0d451d58c3e4c7c1cb9432a397039c14751bd8dba1894a3050ff828a43fa8d9d1970bbe12928cbc3650d3e4c0a3f3c3cd232d04f609e811d0fcd3c961a28f24a3531c6c43888110faa4e0417d42aba8c6112c15546118ff60e1c4988610a3430cf451d519d819e291605e82e2944329145104a71817e034c2634a6394e2298a2c9c5930e59465e30f83e1208541c69519071098d46463728621089535962ab854d1ac911969538464a303075c98a515587aa50fa349c693260945264d689f6a277095ca6b9422866b15bc19a513996aa0cec59f4dd7a9be375c19e854d194944de6448551191944c6ab78b549baf36242a88d7a9a0b375c682854d19ed44be21e89e49a6313f437049af8b7226ba53ad21314e90fc6ae08d3107e1129625b84a501a93c3638583671e19441619d8341168944061198444a1f70d045504c4d8aee48b4626923ea1eb0f144ef40ad802a02b2873d41b1b653d7e2708f5e843f087c33d49f7a1ce0cf41a289f6a1cf283419f89f2a1bf292419e8a24a10f280450c506b80a206a2834c6e709b61b82823c5c10699410e3738911183d40ce25484bd01a940ae9148886a0330eac82c4d838b3a1cac3704a67a9ce360a531ca630aa2299a809c0b5289529561b280d48a1b28941a08a54824f16cc28685070a0a0f24093450d8b661374488812707ba1432808c5f5039a168a803c28d1b820a3a800c5c115fd14d636d85350cc53f9e04d90c4839307247f34feda3d6141a135c6eb04d53fa60e485611fcf0f9ca0c45378db614dc6a24f9983a603527a5c4130e2205142b78c99064e4e648c084e1063e3dac3314f17a5d6127c80e4e098b82474a077c32701dd37ee0a48dfa99ab175c6ec45d38b4a18442e9891e98eb2f14636c33d198531361e2812697ab0c9c2be8d2c96ef16c40f6c57d03da247a44cc2511a891f9e0c595888c670d7c7a5435d86ba0352302c4e319a91736375801f068e43ec87945a98ac2506219cc5cd1fc508fe1d1823e84d716f482f423f8c0a529c3198b4f0c0a06d45bb908910de405411f83510b525694ac285ab211221bc80a83510b525694ac290990b720bb443887e71132490ca948181067e0cf419c8a9304d60b6c46594ff2b1922662d493c71fd908fe3198b4f0c0a06d45bb908910de405407d8c6d18ca31ac0f88c4d068e220c4e895a50b72319c63485ab2486062487792710e4a318c465823e8c0b3e6c5a78633036a2ddc5ea83510c0a22642a3801e91331bc42598899067a23045b24bd583f203ec6368bd5068e31368f9823e97ab319462681f90b6242244388805102212cc63183bb08d2539427d4b7781f6443a5b7c5ab24852c8605585b703491d56159956a8c670e8c90480fb169e12fc319833d16ee2d9c5b78b7316421bac1a88bd511824a54855875516ca2dc434094af16d52f562a3801f25dd1d5626886eb1182220c84e8b650b7a0444055959316d918ce25f8b4f01f631b46328bd5167231d437b82e921f221c4437863318d21d542a3854d2a72319c2e6913e8eab23049158c63075602ac4f44633904a13443aa89070c660eac1dd8aad1c12318a696c1f9258234b489f4e0982221eaa626c5472a7231d400fc01f26491eae2db87aa98171a8c35280d497d7302c6268bea99c300d47044c4d9816338462644958d464c2424a91cc981752741a4924d18150f3e1e791cc82631a4409889d4986f47cc61b8f17229d07b62ee81ec9ed31c242f08746836b2c8419e8bd4826306d40984f4b8e160c9c5304dd99bb21d0a79ec6a1109e106454c4f358bd2035233fc4eb0cfd28de19e8a369e5722ec58749ef835e00dc4f74f0d8bba1d1a355c7090bd21aaa76cc74720861d12765d563071103ee1d180fa9d6b176c2ee836113413a7622a8f449cb302ac7e14e3d81ca0b920f4c1e901aa039c8e54e3383965122712c2df1c4938b635d874884db47d41364e2592561a74a754e2182d63a9a03dd13f0bba24b2003c00700f5385e0038fe69c17001c8cb41c1800e07026fdc0071fd1377e003938c89cf001c2734dd9800e56521b7c00706dd356600395d89a93001c7864d43800e557a69ec0072001049e00381269a73001ca104161800e058269bc0071ed134c600391009a5f001c97a4d2d800e46a266fc007206529860038a6099b7001c7194cd9800e385a13fc00704fd040e003810299af001c75a4cd5800e538a663c00720d5257e003895e84db001c1364c73800e437a555c00715552506003894080ef001c03b4c71800e37ea4ddc0071375307e00394f09813001c8ff45f3800e17ca0fbc00703ed1fae00387ea980b001c89b4c01800e3e62071c00701c52ffe00395b2961f001cad44ae1800e47da34ec0070d392ade003929283df001c0f74a59800e55c24efc0072759270e00394e89373001c58749a1800e544a4c9c00727392646003920a931b) (q (ReplayFast.packedGroup 6 0x51961dd8afea7fb02f4a4b53658e164d92613c273184d22d637788b484f7024413d45298e8a1d1c2948656a7a3189c35094fa84f7023413d48978122023405c80c527f909ee13d89ad112d104634b8410a7872084516536586ce051c192530d94e24dba770d1b71dc1290e24984910e910f3e31383ce947732e464a85491945198e3318a38945b1aa435380d48cc728b419f8662947328ec5218a410e4a28e2873cf351809294e41988590039281602790e68cc728144fd89fd280e27fa208c70725e251b43a2866303a61042525ca53149629443928a4c9f930d84ad74dad8de20bb47e44d8b996e320c65f87251925164638386a10b223d126b6c7070d423d140338745092e0d8c2f745918b221cb26b4cc89118e31e2516c6ef1459311e169891e986f35a46b64c2fa7a2362a541d229186d1bf637e8c2f0df2311a37ec6fb0dfa36b253bc65904b129b65318a8314ee15245364d698a9235a2985c2c3230d0bbe1778602a60f4c1c946474b895a556a258c4b114e919361d3847c869319f433b86a9251904c647a813106921b543264405937a1d0a13bc27720c6033c06986a9080a1d2a952d563202e07343a452478bce04da90ec45723931a9c33b519b8e7626f433b518d888a3b8407d4a8192be19e20c2ca81012213ac0c2802c8b2316443a15137893e3bda66ac56b19a9449689b854d0aae326a1a4c6552aca00acaad41318d2204c43a1421b86924c2c10d4f878b5a491c7f691249a8316e43408d409b7f304406a4d578c4e19e481286649a9f06340874bd797ae0d441a78c4e97af2f5c1a58bec9883034c9e14c0f8c5a303c6df4349997634841a48c4097e32fc48c64d1f8dee1cd4952888897e32fc41a88d1f18a534d669a8d4f1aad10261cf84091ded35be7c38d6f1b15442e90e950106960d3c5ec4ff78cfa0adc33b4d6f87660edc6b74f87876a0edc6b1421f88364c3491c80d3043d36ee8858dba9b7f114c33e4c1988b247224f1c9e3183236fc2dd8db095cf125c3a145a9a8a61c622b0c3b5076e2b9a0e4c5610b520e5c0e44f6d91563db23bcd19b0ef13dd624884c48cbb03cc32e4ee19dc256727b6c6270c0914c629886688c0b4d94302802c9ecb071c8754ebda9b20e223aac68f231e1d543d64d0b8d1e1d32609cf751f2a098476f467f9e5219fa1f8c3f11d6519fe262849318e6031c33f4c0d9bca19e2545cc0d18250ade15b8276950319e433d809309d5268e54089a31d7a098c7b64a819f0e342c7b24a7580aa0fa21f8d2d307e111b6236958c86ff2a045358a75151505f61bf817c8f9f037c14c82cb0f9e1dac3d995b49dc33fdc7705461905e203a86dc0d321b5512ea4d86b8a89303c426353778b921cda94ec3b729524d0200dd37700364c72522c38b070e49c41578a449c9f393c35945bf87660fe42df43398e2215ac0a28338981330244dc929ca85f0f840948f54a7e34fc438c532184ca378267bcce9077633da70bce172641508e58f9421867a2f4a5f0cbd917be2f843928bd6a8372c94595872516452c7619d8b1ca8330d4499b40c98b4a0322034c16b02a2138438480688c6b20fc4088635120f1b1427c48a99152241a863c6b30c0617f435c8ec7053a06cc86354078a9a230270bc2311c2d1eae83e910702221eaa9f5c55916e50f6e1da83daa7b72de42ab8b7ea79b00c406553b796a20cf462753a9a7522d5a6b0cc650aa632226afcd610aa2357a97ad2f5171615445c74cf3a9ee33ca9dac5bb0bf94eb61d581110eb94e761a08a0aa71b04a40908c08a70f090c5ae51eb971e23045bf49f993f245dc1138a90a373276c7084f358bd63cd269dc0fb1a7545fe05080d49143035c45045358e1a14d266ac70919a91c962ab8724a1671bbc9c350058de646e213ec0d704f902ce10780b293233fec4c84c4da57e3132610c62b18410c2e384830a928f251c4d24ffb8c4647aa295c39f0a5508b614c822c984f309c33c4de180b642ca658c0df196136660e58de0914300f44504d3789c234da3fac0371b31159e22f87f48167005c05941f78ace07da7b1c0df1ec52bc6153917e920303c44804ae395e22b8a600c82118012bc6a93953d0ab62bc2775cffb200a109c7755381a0924dee02a83ea981b0edc6065327876e0ed463b4cf599ea351c2a68d3a99eb154c2ac8d7a99e733d4679522f972a0cf464950fb867e0d145a44ad3a38e17a4587411f823e2a5c19f8b3c823f0d1408f4aa1a1f62b4c5504d07973e0d0468347ab87561eaa8abd07d245e455c476531fa5f64ef45af52fb86764bea98ccd1b06822ed2882d10518b20cf45ad53098f8651c4a3b525d812a11a2873c28924b905f60be90e7163528b63788a2ca5cb138497252ff9436155c50a52f58aae15345ce52e78922124ca0752e58ade4f8a968cbb90aae2e52949c6ef0de230a2948c413284e187ca3987c2a1cf05fc07e817c9b2f365c8734187830e04ec84b5285976a155c5c84b47968e2d72940c33d0682316a403c33d068231623abc757100d1b6636986d88d3b4cc434e91c694cf4f6c5334b2f8de22cba615c6ed185549aea6a81769b930d1419f8b449b2336442ab8dc8a49b4fac5c950e9a1d249aa921ccf10692321a91fc1431931308e6208557184548a61b1836120652b0e5618b45067e2a7a913c0bf017a03040fa8373198d) (ReplayFast.packedGroup 6 0x2554114914727de2ab430c81f11902044408988b3001e09cc3ca915718f616ac98a81e528e6062c0d1490592fa43e443b875f10e2201437588a9067a48bc51c86b30d72451c34082bf0c260a4c48286769427081452d801f12fa284c19e8c7e942743e443b875f10e2201488b86b30d721a0434182bf067a32f450982929aab15442fe4a93a58216c44f38dbe850b081492d86cf26a607e42d88a5b152618d4142867d0cf21a0424c93390b722b1262fc33d18f52ece87c8871115254d25b7cdef1d06099472f48a9907e22a25a2c2292b61247634795c0803f007c4be8bc5171224745de872517322ace0f8908120fe06045d391ed1dce2eca48ec01f12fa2f141028a9317120e8c5cc83bb24b6247416982db25b6151ca6f81f71aa92a4ea8a8a9291cb0d4484c8dad0b72490200fcab3040a007c1d18b7f11ca43e4438882516f22cec7048b7b29ca2df447685bd06624c9200fc2051566296c00f83a321f221dc3af88ff16de276c87c887110ee1d7c47f9435102220141468293012a119c2238b450d020db41a3894e968b2d148e692a696df43e443888770ebe23fca1a8811100a2dbc34089db051a0a4c159809516892dbe99e90f8968b2d1439284672ae62e4a5a2cb8f176e306c31394fb17392ace1028a5b24b618d492d86cf21f221dc3af8a9305a60a1433c8c0d0d0222cc1b68b3106a22d22142c2d30b6207e41429593034a43bc90b816b125e44fa549d25b0b621fec879828d056a43bc1b991f12bad296e10282db27460d1c9e9836c91ff2ee43928b94803f081400f83a311fd284e8e68905812a111c23348ff92fa24145c888ff176a4a147048b9f04d653945d549fb85b63dd247fd25b0c6b0c9c747401f803e43e4437901512fa2cb45da863520fe2d149e38b9e8c6b25f400f8bb5040a240c47f90f910f220e443b875f06ea4a1431a90c7178118d659690f910de405416d932f27460d1c87793252b4a43c42dc8bab16de2e7a00fc20512fa1bac00f8bc10b9a15f45e093e91439007e2d881f9265e47cc759834721de47c400f4205840a43a2265c3bb18be2302102c3a30409101ea5f8406840b081487c8871156625f4265834513f60d1487c8871107e0cf4114863d15760eec55c44cba1f221c441f86eb152618d452d8a130996285252dd0f910e20cfc41f92e3167a0eeca6d4635952643e44388635044e2f5452d4dc997060eec5c94a93a1f221c441f86eb152a2a5c4f98a9317aa132a559c97d211625f46e44561868a0cfc5a6420587460812203c55b0bfa0ed42de85c108c6101c21642058ac225f4102941515665374a798725296d2ace5888aed0e4a2bea102c97d0ac22b0c102834529b60d1437590f910e20cfc41f84cb167927f616186b8840b25f487c8871107e1baca9684cb040a2a52265c4cb07760a2c31e45618ac225f47938a090c6b43e443888110b6247ec4fd8345142a284ca008c1b077618d4082872c93f720fc4fd89f313fa22a61dd88a88ac33c9c2b0897d282a548c55990bf25c653741dd94f295672acc5768afb0de20eec81050bf908621dc38c83452601296e41f834514b618f22b0c5611e4f15cc793456192fa43e4438883f0dd615846e4834525c6296c85f83bb097244545c250bf8dd612e488a8b9494b7296ca558b7894b753b452d4561a11643e44388561107e1bac25c857d003e0d1c87982bf25b22bdc5518aeb04522b661dd863c8ac320fc2b08a9315b215648c54561952e2b6c11485610c792a4e1dd90bf0c7a08a4549506b9e4241ac1f34f27824a34b4aaf8f26aacb4ba49b140e9aaca0a2c074855725fe0d144fe55658c7a495c9268d9121f221c41a28aad09e62bd2074c28b044e08a40744ae38e2a2b8a1c2c25b05720e12aafc04502ce564aaaece611ce609846f95557857a0e221d3ca73074d54f6747872caa63023c04985a0aa5f005c12c552586a24c926b0c33d1ac21534a9252bfa57e136c60f4ae3a5de0d1457151358b5644d2835c12320d5549e19e833b16a14ace359846307f71a041fd4d5989b215946ac46938c4219f434987e8a26b17849594f75864e44d26d1d33921d135567ba913e98130f841e68c089a8f35542a8855b1a8d35566d18d54825316d400a81291f8550262da9408815b02b49dd4f4383f216c47a14f7581e63dd20bfc17f02ea05142c145458c0a00b436f84150a89545619387faaa2705140bc4da38aa6368aa80c1f11d7953f6892833f04a5093e1278c0c83ff0d7c80e8f171e1a07fc5164a6186be1c2c53054f7a0fe513a4efc7a513bd53c682c8ca0a9df51cc605958ea1cf1aac87354eb823a05daa74cca7220e3232a73c33d224953967af93530b56306469b8bff04e20a32a71c33d157d5386383801ca3fb47f45ca54db952a0cfc59d54d795360cfc5a054c1971e2dfc5b683b32af5383e7078a9ca90321dc3af8871100a5202a56c33d18ed52a61ea8646a7d34b6415f8293051a311415989ac9c5b1a4490c93e92ab9389671285dd1c5952765ca907d175d4fae9f58b94a937127c90c544fa936156ca27517983d607ec9e14395872a45e25f5cbf117d60fe43ab549b973a154c5b65497839a0352a4ac17f02f6070c0a5548188c61acca36c44728d951d62a19218a8e702840528c0b0309076e0af81daa8db1a0490c4b17933a2c5aa33c559220d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4440f8922f0d721acc15f86810cf20a1c75e43b1a6522a5213ac05d0a8e18c40078d410caa16c40fc91e3046e084410a913f092209d4ac7867d078240ec879430380ba151c007822326021c64438883f0c7a0eac7c6800f04461954980871910e220fc31e902310de405443b875f104a1b1430993ef00ba18c46a08dc904ea0c0c3ca81f127b618c41dd8b8f07f61acc5c686810b56563c183d1e3046d09d64598fbd0b6207e492d91e30da208dc108827529fe19f433f8a930e950176318800f1f7a088c6a0871d10e220fc1838aad02224cfc31e8613075601742da8f550a16077e7e182870cfa19e424c83a480bb077c00782230c62350438e8871060e4cfc362861327de2ab4088833d10de40544128fbd00ba31f41d883fb10a922ce015935a90ab22fc0f88c7b190216ac0f2931510aa53ba02ec3070caa077c38e887110220dd426588b3245e21e441c88770ebe1acc2fe805d0d2a1cc44e048b38e3a21c440884cb17663622183c00f044619540ef871d10e220fc31e83ab060e50fc26043078caa077c0078223267e1b1c36286130c621c74438883f0c7a4fbc980886f0fba405441283751166506c3ca91eb1b920fec761869516f22df49188e09047e2dec38684e10826239459d41df932a18c400782231a821c744388aad0222564c14483a3001e18c438e886f0fba21c441f899503f217e411193a3068e4cfc556863d0d7e1b1c020925b13de08fc1da918b1516395474281df060d27be2be8ea6932b003c31881f90b62478c11b8211042a00ac96082231a824c0438c93ef10e220fc92d8f9b2b1e18f433e94ff0da2372424c8c0b182211724c2c1f9258244fc87980c91d6924a6318833d1b150c0e4598ab31779017643787dd10e2500434a805d00be0c0c494469590f220e443b875f10e220148f790c68cc7395474d8df313de38d2056cf43015a405a32ac6310cc6350416d86548cc718c434a800f1a823ef495a82db1dce4e8c33190db2ac6570463890808d2b18c46b492d705b6003c9d183470d2a489c90f89850d020db41d888b2930b3ef416d958f095208dc80380a500a6261475e46959f7a4b5c2d881f924b6478c36886cf239e49dc4ca802b2b1e09cc050869519b62a4c22e4d698c62350611a800e910742ac6a088829a3323d4a7d4cdf839a3ffa664cef10c9e3bfa626cfeb0c9e3e52080c10105e9242e31386a12b7e104c1599390815302a41e989e887f748f41fd890a98472ebc52d8b94983f136c5bbcf8f242a2ae63408d18952b408c99f86f11845296e1db946681eb3f2403386a10b2203d46b649d19852274461e4a5584862efa51cc6ef280d284e786870b145a1d0c98185db14a913e61dd84f893371b9c26d8da11899073e3858f0d0d223ebc0e749058c4e307a0e7d197039e1d0a47ac2b32b89077e07081de919b033c15a8a8091672ef45cc87251711226e5c98dc925b51f26a958e0e8e7f0bcc9b246618c5a48722b1c50f2165115e330909e886b16dc72c407ba58201ea129d5310ac506663718434821f034caea40458dea3c3a00fc40f1bed003e00780ef001e043c350800f008a007c0878363113601da00fc00f003e4b54022810f0e821cf49a984931809043e007804506c6007c087819925e222ac9958bfe8333003c00f8045021e0d841b1889b17fe24b42468cc8821f094c0078045003e4b544be935307460a4c58780a508ae125c24d86770db61b74367862d09d61cb486b83eb0332067c1c5810f02be056c8c644579992115caad4253801e01141b08253003d198e050940884a716ac9a9872d25721b3466f42058dae547a022c01f001e25f49d182d305b20afc45983a3008a1a04350889b145a4cc46158205230e362c19e8795178108165bb8f28808b4e8c16c82050e8a1d2436a8677092e131a00fc01f1166003c35386a10d5227ac0228f2b0f920dec0769148808b007c45993a32556467403b401f801e22cc12984ef003e1cfc331836106c6011497385ee808b003c459825309de007c39f836106c617a407a804513ed03d63138f4529f652ec4de404583e24ba407a837b135a01140ad816702e6068486993a50cf5007e00788b304a613bc33180670e861b5c384801e8f9327dc07ad2e92aca42948b3401fa5d227dc4be8ac303e2007c1148f811ee63d3c1bd89ad1ede01140ad816702e6038478f94d91efe03d43e4401f91660dd400f860d0981198e1b193bb01ce48cc7a180152ac513be9d18745238e1d248ce94450d9a496c2f7425392fa003c45988ff120a2b0c277837503e2266c39f88f5003e0d14331825304520cf499f8d6915762ae435f9406803f2c9c38c887710f21d7c41c8795003e0cfc46888cd224a431c5a148f58b5623d24cdc99b0e85241600788b311fe4e8ca2292a291ff49a41fb48f58dce136c8eb906b232522ce007813191ea195434882db05ae0b7c63983630e8a453c36685e702611e5647f8b84850b155c00e4205a932226c3a485db0bba2ffc879401f953a2a543928a96801f003c102801f050a0e8c1d8d575067a32ec3928c96850b0814007801f1f36496c19e8c871492325c11488c70a9a04143614205801e007c4be8c6c801f0e8c102828514b643e443c883910ee1d7c438882510221bac00f897d14262414a5695190aae48ac19e83b1077a28e46c5895912ae) (ReplayFast.packedGroup 6 0x302c33245db8dd64f5a2e6c63113f1168660586788b3309cc0d343d7828a104c64c939909c20c7c7b5853483bf16d4092943f23ae18341eb86db09be24440ef8c268253029409443a5ab8a19f435183a48a170edc1da8ce2804b004c01283e92b4113be36f836e81c743d407144cb8c4e1d52258c32f2929126636d84eb031627c2206d1370ced102610e8e1104e24dba1e1d281168d0f06889917286171c5401f832f1d1e409a181c17102d6493a129c03f151d069e2d5951104a5059622983c30c5a524a07ac4e116ed028e2709544813b1b5c4f340698b6e19ac0d2811d2ac501762068408807f01748df805d013a00fc0f880638b6e4ae483290290156493c0d280ff00c612641c44063aac63e3c3a09214807f07c404e805d0b6e1cb40b2838b0c6208d41e088bb06c60d8407a81a7007e018c79580a30cd60474034901680c717a496e830b031e0fd201fc05d01ea02741e0836106c622ec318823502ca1c541c585b70e5a069c1ba94fd24ea1c74438883f007e0e2c0b58062807f3a9c0b9858308460c0c1d5863d1caa38d470f8df3007e3df2181c4230cc5069e1c585b70346419c4ad91f1296a044403183031e6a0c2c1fa40638716059c1ba81a700c505961e0805d0b6e05921e0c09d00ba0e241e080a30b6e419492c956913aa0b8a1e0c05d013a0e1c09f83890b6e19ac0d28d87023a0f0224cd2590e8e1d140e682b112590f0627592592ad224bc3a343b188aa405a04ec1f1013903a64598d3c813b017407480ab0b6e069404e90ef02ca232a181ca6326ae4bd204ec05d01d202ac13c80f508be0dd431883030a8e0e0c1d88f571df63f340d880d90ef202721d8c0ab0b6e0694927815107620b64169902924b2150429f81cd093617ca1d8c8cb1c2208448ed43038156493c13c837506063f7c7ab8fcd1df605a40d880cb00623b72181c16702d63d847f78f031dd206c49e6427586f63a3a0d3c38b02d62dba031ce311bde397c0318e5082cb0deca9e40e983e2017483280e8827f048ca6740e991760174607813f01ea18c4074816506060ad486d8275034d03a607488bb00ba303c07a86310a8e2b8c1c184130e1a1d3434083b1028614f42dc8da287631a8c3528c0b12b6028c15a9017023a19aa1c1d4e725e90c0e07488bb00ba303c3188235027e03d42db816508aa3e3c6ff942b0d021a8c15982b505c6302c0d381cd03ca16e499c8a09070647c40b389a2856b028c98a84b113d103a607a863128a61c64438883f01d203d409f805d02ca11547c7823f89263bda0d3c4551f1e072c6058ef682cb16dc38e88711022209415a871d10e2209440885b702ca0cfc0d34165968605945a641cb8b6e11540c485a0834f2a745538a9722b22a6a0b2cb3d22b22d0209fc05d20ca573c913816504ea4e8c16b813f04fe2adc33b413f80ba03d4832816504ea4e8c82595cf244e18c411a85b70e5a0dd41c3813f035607340d191f102ce069c2578ae282cb017483295cf244e059418188cd06e6079c0e5823f0715072e181805d20ca573c91388cd06e6072c2db90db234e03d439686cd205247c429f94fd1d4d0c0e02e906502ca08fc9d142b5868a0cf455f8ac11596456455d423f8d7611bc33b413fa0ca573c4af813f198d059602e90652b9e489c2db8165119a4d541b9416580ba40a490a90652b9e489c2db872d2746412c0b281e712be04fc49541658c6208d436680f500ba16dc1ba866b034a0e1c07f8167031e405c0b281ab0a7e53f40d3ce5f1cde39446f780352aa903d602e80f5034e0c0c4e682b5047d0c0e96085b70e5a40a43668599047e176c2ee84b51e5628b4277423fa58212d42518c04834f01740d3823f056b07e42db80ab034a073496089bb119643cc15a89c2847f07e4927913f204e05ac74741a781ea017431881a70a8e12b411f855906060d1457b85cd15f50c0e2a393eb0b9a2e620d3c1a701ea01742db872d0c6208d40fc85f9148a0c0c89f817302be38d472a8df31cc208a467041a7a6021c5c43b875f10e2204407a805d034e0c0e83285b70e5a4b0413a90f3233a5114ab487eb02ca3a9a13ac1d306e60ad415e8678834f0174814906501ea07e42db8631096a485425684a3047e308c96c86b3057e1a0487986790cee34bc2ea81a481eb12cc02ec3a30c62003c11188b300ba0c0c0d38275067a4fd4318800f044622cc02e8303034e09d40078223067a4fbc3188be1224a1b0c378850f020a408407a83bb192109d62a3871525de4bd49f7924d1e721aac22e8f44834f0c0c02e8631001e3ef41118d410e3a21c441f81a7155a0cf4088925704ea07c4640885501ea1a842c292a51a4d09d602e86550e3a21c40078223034e20fc92b833d10f220e443b875f10220c0c26589291922538464641a780ba1c74438883f001e088c18186311a8209d492b82b304e60a1c44d823701ea019c9e88f4500a61cac3cd81a686073e6c02e86311a8201ec2a3800f0b6207e48f1823704220c0a03dc98505a601ea181c2230c621c74438883f04ea2ab419e81112b2618f41449327130a15f407d42758c7a495cadf8dc880bb003c111805d0a8e0c0c13a83b1204641fc61843b18d7e1c644388aad275a56c213ac30300ba09d419e93f50606003c111865504ea18c47de8d410762184c35f871910e221dc55688a90ebe)) (q (ReplayFast.packedGroup 6 0x1eac05589e9175d2aae1d18b950aae2f0401f87250e3a2e1443c883907462e542ab946b0c4e2f3c4d780a3175d26be268846489d72ddc5e74499a14e446c7d0418b89b6062c60f920109d50f9e02b83e70aea57220a4d2d70c6503d6a228148814f029c24c80f490ff16dc8dd887f135e48523d5c4d10f55194637693f10ca1273606f9279006a43823fed5c31ecd1fe64f291d924ca015c8b546dd88664992226c32d1f210fde16282c3141d0c86ade8e3e85c717441fb82bd0e8d05261718b0f235504e60a2813910421c4466c8320827325f421f850f0846083c0a4864908264c2417e89cd089a023c048808d01263bec76e8fb31fb63f647a680d71ea212043fc87f720a604e4797831b1f9a06dc567444d8dca052430f897d041e4c2422588af13c905264be8fa7089a031410781490c8225f47d390ad0dba486a3b8cad3229510fe21f919e88931bb422440218042009c6fd40af867a2f8a020c04123121fe43fe90530ee202bcaa147a180b610ac06e87a108052a7680885ec91bb237482a88ce950f03dc7ae4403806e100a331d2f50cc5297e140839481d34ad407446598cb251c20c2c019005200ac42795c50cee06140e182b30a864f22503ce1f0e59280e456840c838307d40e049f188aa043a15ad583181e115415a82eb20ca40a433b867d25fa382a15ac1f5056921fe05589e9031611547c7958f0cf61b6c36e86cf0daa09c44f8887f15560a4a4e2c6cf1f1d13a627089c48317062c27489f08b330a4c14680a50b3124be0528292920f152c75d46afa7861aba43fc5b7125e16721e4c3c9012602e406392c125a602641e884c8879307c41e446939e2a1a4c8cf48178c76205c4834727a196569228cc32d0e4d112637d86f31895100628c8afc8547170443f937c801b034492d84c2800b12447cc40038912193c0028449001a000c85b840081130224151493f8b0a17b249ec1f501a9195e54e86428b3708d42c9ce610a2b281c28a8aaf283e2a9228aca87155e2c4a24bc715092d12c63f492190a86280a24bd4f725dd0f3e37b830520e6421218ec61f0e0250cc86e80d3057610649bc424186522982109c223001d07ae1a8852283ab0cb41f841c3ab8a0acc1e7414796d20cf463341418a2a147c79f413b951e0426118822f005903f68cf897d091a4c1432b8621012624fc084813b0e1e05044a0814701fa03fc8a8903303aa058c89d831c831b30dc6b141478dae188466c8147206655a40c64147828e353a0c6c4bd031a56640a3895f0d79063625e8621233e25f402b818d2066257c540893d22350506084848d233e4c1449f897d0cae12f409d86d7012618841088137150104ee8cf897d00ae1b94049862119b212f43708ddf041e084481c8141150104268cf893f087a10c424693050cae04ec9f08093091a25f48cf9305073204ec0f5893f087a41bc25e843f0dca042407e85931a7904268cf897d00ae18843728109020e377c10886210fd22a0435d81c30711042608386e50dc2042425841078426041a0f5c93f233e10f409d906f12fa195c2469305097a0904310843f00ae024c37281eb1bbe125c4be87e90d760a3c8f244978ce6097694786bc83d7467c4be825d0c42024c372904f0422166c54081d502f607ac197425d80ae0e6431080930dca196c0168d3d0422166c84b8a808483015c52f822f034d04ee49f84bd0c42467c4be848d260a195c24b809304ba04ec1088a810dae04da09dc431048210f42469305012625045649151206604ec29e81d52b321c4c0b1872895930634564425da15e083c961825c927f12348cf93050c4224fc2d39202959345448194657a33e359c9014497a29e1a4424b919f0d7a4c142f38c00836b090c0da431585760c5432b830d0db12afe030808b0902438a122c29904be0912116c203045a097caf245cd8b9a45dc5ad822515a12aee57993f917212ade11a800f151d2ace76b8edb0b0e3ada513ca271b2e36a254ec235042252948cf458d888e16324f6c3b50d6627b431e410fa306043c9464a9797ce0cf45994a958c2a194a545c28304691196438886f104a40541fd424fa54e093c232400b8f1e1fcc28f848700163d72531c8e9209d28a62c08d3e944f365c6dd4a09819e282228ccf310a31282605e82e4940309c414849f9944e28a24f7c0d3224d279e91b850893af4ba44f59074939b016c0308ed4938b104c0a2849c82930f641e38149115d26462da81251c2d19166cc81a087933fec70e8161a84e00b41188990829305241e4816104ad1896312822f0c8927062de908320f90f2638883c8937715ac696412da41a4e3409649a38c4230324cac70f13ca47648ea805713ad26161d5919e92b7136c373940d286124a62de88cc91cb1704466c5fd24a64dca465d385111922fe107846491371904321805706dd0f7e846838702b2430a1e5c3cb07be26e242ac09526291fae80d958a88a71c3c3d69025134d1056a5981de87a7421c500822715350f26179959a814f0f4c05389e88753189c20a845307920ea23cac5bb175d1de61db8b7881c73fb407147558eaa2a9419f8b4a8eab0d14564474d83e204fa3a5d02b26f91b2e26786f90d951aae2e0906c8cff41344e2847c8cc72eec97b8b96881b485422a840c8cab35946af431f828a40741af90a11aba0c7cadc92ae8be7) (ReplayFast.packedGroup 6 0x97c9f744e9976e4da443b875f27de088c38a821309d202ac8dc951d177113a6318828a8753383c87c886f202a21c441288110e2a23f42e7862709d22ea42bf812907522e74a1c8681109e563c82143a98dce13641d489048aff1c54a9b87ab0cc63d2c977421397762dfc2bf8bb901de2ef487c8871104a084c3368bb720fe13a43618ba88aff2dfc2e78bb70afe0eec2e4421397761c5c5db821327dd1c5e5dd8b9d0dde1c64437901516fe501ca9b946b024a2ef47738ba9038a135caf587368d8720445dd953714b650041dd959116da198c088832703e2167a274cbbb21f221dc3af887117723b9ca9b869316fe50042a3866309d24bba349d5ad295d19b64a290f88b9f24743e445c9874654da2bfc60b17750f86310801907c21e948f48647251a0d24069845c885f1b94310865711261a4a1d6ca7311c1072e38e84bf26c2047a0b0cffb02c1049648681cb196e04945a183c9075a32ca0e5c17b039615fc65c83c9196610bcadd9536885f072c2bf8cb9079232cc4f283ab12ea269465d861f02f64e2409284ed124e326c98480b328d10f2609285ce8397290465a8125168623fc3fd41258f92550462b89fb121a2d0c0e583c902f616d4193860d024a07c43f581a2879332dc0bd89752a6e0f241938a6103e232ec2178fdf0d861a043418cb50e1e189c2e4914502e91726313870f0d0205ec0f8859f1936133c4ba8a61197643e4437881b0256535478288b507de17246538731110619b400790d91e451b0e375836d0c030d1c94b894e8b3f15bca89442f8a8e544c89243c9864e04441e495371936449471143c982222d0c1e4897d1966167c36143c982222d0c0bd82230d8604e4659417b90aa05ec65b83b9ab0622b21d6c3c9148105ee520857f19720e8ca9c8c6b155632d4376871710de206c43b884910021efc4388811154654dc4b789731486326c2c18e7707f2241c82d8f05075a0ee407b81bd0c0210bc5ef812b022201ac0bd832703d118061fc82430c0209a41338653053a122c037861d2199290e2bf8aab196a290c2bf8cb9074654e45558cb50dda1c5c438881110aa0b342ef9197155e44d4a744aaf874654dc63589750766129463e4aab90aa25d44d282cc9547088c4be885494871fec5a1485599662d0c42a857f1972173c5218111039607c4927926694870d0462b80ef197643e4438859f1559215642a890d8afe32e247fc34102d2315a42accb30b9e21545a189750c66072a42accb318d631f41da8b43197643e4438883f0b3e18f21e4c1cb0e2a1fec65a8bdf259621c44088345158223fc30f88770ebe20144ba88550f4a25f4117891123260f241d592b318f9215663595372a7207c41e48c7d076613eca7484690222215247fd5bb25222794a9b8c9b224a4062456c6b109811fee65c81cb007e32cc65c8bdf04861924965897d10ee21bc53b82230f7e1f747c8826728aa0cbc15f85d1868e4e8a2e7cb43007e072a2d2c68f28ae412c35e459f845229022bfc16903d10e1618e91d885c70b6c8e541e99686072e1a08c5682d30cb41f687228193090c7c880ad9f7e0e1204ec09d0ba2019a04ec09d03e615fc064409d83e603242e8857d013a02b40e58f28813b23fc2e8890d02d207cca8885a519aa02740f494b902960cbc0ba80ed145907a647f890d02d20b8c15e81e8881b332478342e38ba2169424684930b9d05a60b486cd249505a60f980c902d216942e8890d05c610342ce8c11123e270c91c845b24b63e6c37295ab01f6146e6f984a39d46109c74d440d8da2496a056c51b013b07e42e8809d21e61d1c3a482b101e6103204ec0c9015a027448683631e560d840f480f30ff502b604e85d125d6034c06080d10946290c24980ac813b167c2e892eb121a01ec0c48aa306c202740f48bff0ff705ac3fd409d8b4a0274973459f8b4a22b42cf4aa3a1e6290c5ff4a93aad238f2544c2b321620a3252ec023002637e2517d5610c8516b62d690e493eb3bbc77882611d5926ee2008fef028e3b7c2148fea84bb09743f448cbaace4b0a1bfc37f14b921fe3728e9e84572a3450589f5045628ba112d3f715122c541128bc48f2b145472b44eb8b6a3932056d40f015a103636b8a9287fb232ca1242ff8df20ff417f40a381461b9492d83a325a2028c206871d10e220444c291fc881b16ac90180a2856b16e40d340a3a63e028c5d183a3172a10345dc82b50f2a474a15ac3a3172a028c5d1854d17824cd4438881120b20eac9e78b85104a2abc15a440d9782028c5d183a3172a153499a8871102210349a08b72881b028c5d183a3172a15345e0933510e220449e784ad1709028e5e080a317724c7c01f8149864e26ea051c4eb07462e542ab8bc1178e4f74392887110f22e14408883902920444051949c829310345e083a3172a1c945c2830b178e4f74438882510222d2419f8aa310fe05245e7487f87462e542ab8ac9075647f4270887e881b2f045e393dd10e2209440883a3172a1c945c2855716be2aac1a18aa315920eac8fe84e1081a1b3c83d4ac987462e542ab8aae95572d7c1d18b950e4a2e145e393dd10e2209440885571cca47f41d58343155e2a8a275caab07462e542ab8bc10e4a1c745c288711022189c56483ab23fa138474e84ea95930e8c5ca855717821c74438882510221c945c28a8f155f))) (q (q (ReplayFast.packedGroup 6 0x47c7048b3e814f029c13c83450f92047c39294da814f09e41ae834521f21f2443c833f023e22ec2ab88390396029c8548b4086bb15841adc82d01de00fa18fc327063d031e1ad835c818b2e7c5c885bf1701024e0488093018a031c61f4623881608da302c3972825138e77382db09c5130e00984c289d3447c14944e3914e3b2a205c02b0815130e011882107b1102e317840a882302441b34215846e0854205c27306cd0f6611b92bc86cf19e4a23867c86cb317c5be42ab8dca0f2c31f836e817302e4716919e8273188cabf40b9817246ca081c34119b902e6ac180b923ea130c09c835f020504ee30f8410827304e4081c10311b64ac209cc103018e031406180b9203a04e435792d3257625f209cc6e50f86008409c830d09d1040e09d864705560d7c09d81030c4a2a3a081c10305560d9c1b281450ade52c406a807f03de05da081c70b0dca014c081856f255e102c08e8d3c85570aac30f91bc85570aac024805307b20c9cad343d984622a3a155c2ab0816138c2b792ae85571b9422589b9005a083ca31413b8e161b941e383d9137204ec4be863f05550e161ec83c713721b94209861f0ad2181209dc6e5070a112c1e3835f027625f21c2c63f12f9008638886e508260e143e1861f271251dc01083c707b215a409c9051115e0c3418783130172030c976853d098e428c87547718dba1c2460287710d523cd22b1c1e7071106760ce838a87370e6c2b18db090bf083c6e04141a0060504804485585663efc146484f8936217a417c33d1479206e8d2836306c2247a40bc9330d8a13e23ecc3e900a20a4a3ebc35101750bee11483bb05f61f5c3ec8843102d1fee19e8c9e8ff3138c2728109125e00b2095c2e90df61f7441793ed0612194c266812b1c8d1fae2498ef28f9f0a4c0248e368f4b153c022478d84861e323a5c3411a091cfe26f84dd021225f238bc64b0ab61c5a39bc33d0682314a38bd4170c951a7e16a869f0d791bf62a788e48dbb030406386a70ee11b0e9188f848d4315243a5466d858e1ae2286c35128b90ff651083fd0cda0764286461393ca1b7418e43fd87fa143c89794c306390ff6a6185790cda0ff437a85c10a8e484440886a10d86133c82c83ab0c82184c36a886526ba0ba41b9931b14611b0e515834f14991a8637a85c10e6e223436193850d411b0e1a08a4c87fb282c5078579142a0ff4350c58106e519b62c0832d0af21c8c1f8866b8daa19043218a2f214e531c1f246518b6e068c3358c452aa228a42b892748c57114479e462984ca2732010c0150041173e1d992128b93573c54043df81a20f7a201c42b080515a631588988a5330ac37e451981462f32228c6a308a113a63838528896300d4990444d8daa466a20bc6e7257d0176316805c87bf034c97343a984c61f3a1c2d10128dd0df630a83bb21710dce51b8a10863b0c744f28385079a1fe2122c0351e66091212ec25d12f90ca619e81c284bf0d0468e41d585b612f40ea93a2842757042499195293e21d48f9869106e50756ae083f105b64b4c8ad837d233e15a481b921f1a7210f4a7541c78386071619e812483871f245ac811717720b6c96181c30f922d6408b8bb905b612f4ae0868109264e8c0c28bbb16b223f41a38b0f06da2ef20e1c18517762edc3768b590386071401f8bb5030a2eec90185b52a8e125c84d94c0838b1f245ac811713f62ee20e1c1c7030a2eec2748b58830b2d6408b8bb903aa1f2208bcb5911fa07145db8627022e1b8c38081c304821a847a285912806173c0c294c71379070e5ac81c5176e045c28c8bbd04be2cac37b81c5176e045c38086e30c4e084c445812506a21cd434086790cee06140e182b32792105ca63948c84bf2d640e28bb713ba045a0e2c25f176a0ca45ac8bbb038a00fa194c21311162d641948b2b290e2ef4a0c8124865327745ac425f8c92084c44586b116b223f4310825f17760ea41948241177a093c3419299068e0f7a1d4c25f1776286c5ac8649165629dc226425f842621dc9ee421396b21efc2e48bbb038a2cac01f8bb5022e2edc092897d0446286c12193dd04ce21bc15f87dd0ba2148a0e3d5831769045e5dd81c516564b2c437901516b200fc5da86e5022e2ef438386a10b22560c2584117824a2d6401f8bb50f922cac96293c50d0216e4ac79583022e25f42588231034d07165dd86b116b21f240e38bb728d62ef40e28bb50752084a0e3cb590c921bb412f81c717691726a6385c88b9f1c846b645c996fe17245da862916da18845ac875f10164acc1d583b313ca54dc5db94350b9d18a6a428b588b932dfc421860116da18a449985c88c532d6430a8519176d18063af880b108642441da86132565173e73a8bbc8b1b204441287aa863b47647fd831c8aff0cec0924545a32e34e439f9032889b090c22644e984be00fa18cc3c713c907164be8231045e2ef487c886f202a1b9447e81c5034e139c2dc89051f521a04aa441c5977a43e4437901510e2209409288fd175207147d493250d020cc42c69218838b25f4118822f0e1e187c37285b9038a46447b6854502120c6431441c78e3221bc80a8bb9176e071c5de93370d0618020e3d01d0d024bac1af86e5024a1bb4a8d881f1772461c15f8389287a435c0e38e0b051d097e5db84e9203a1a0430a86ed103e286c5dc91870ca2) (ReplayFast.packedGroup 6 0x13021d7c9990dfe04c400d923b23be3652142c9990dfe04c45c68b57003648ec0e14155a8a2266209dc2c7143104c60aa822d13320554098813b01f65284aac413b850a272c6ba8a8f225204ec1d795c329421a6c53e832f124630ea1d7d42722761512142c285075e4b4c54143afa90a2c1a142d4871a9904c60c2822d026226a45b589a51a961bb43e282db06e64f7443787dd103e300c17482430ba20c1212ec17929ad04c61168185095e04c2116cbaf067a32b20ffc69104b906169d593a682df30d46dc892314f505564cc818502de05520eec0bf018226820b7c1ff02de07741a08c5483ff05bc0ff833d12da32a4319803e83ff07fc0ee81250407259c1ba83a32b06322c63d85570d2a1c720ffc16f22520cf44b68ca903fe00fa0aac99902aa077465741ef8afa01ea0eec33d02dd06164cc816f02f30d14a71416f82aa2dac5d88a1902de2d5c16381790d5a4b620bccb571f3e155c1d18b8c81f3090c07c416f976205bc47c8633007e45545d5416f91f22ec45c6816f0c662ca20b7c08306ea23cc47c82fd259600fc43b887917561d7c41c816f1736153489490c7038505be384816f1036070a0b7c879107221dc3af828482ab5284ac34119874e117207cc2c322064b2a04fc1051c2500e60d9888100720d0c88c404b8ee61e8c451402f81da020c6228efb01021e0c84980471ee63f4c78880f91fc200bc7ec84870f6e1ddc3d3804b1fbe05740b78f2f1e3a3d5c07b851f01b24b3494381dd0f3e3ee413c8375052a0b82025c38f09e6109446e855d1e5e05547ab402f810603e47f08081008e3c448498fd30f063dcc01780190026311477d809f08361064025850f1f22017c10181791fbe05740b78f2f1e3a3d5c07b95b722e21e443ba90bb26960ebc08c41799ee63bec3248f91045a3ee47f08547030a3d5c0bc81b30bf6050c8e2897b2aed06160f7815505623c6a07cc081008e3c448498fd30f063dcc00c8013002e124407c8fd922fa14e4296954f2552356479781791fbe1924a37804b01ee07bc0f98f9122c60a549778d3504061e241148f1881f31e0c8498081008e3c447e98f7301f23f7c0b794cf0ffd03e62a384f3084a1d741b98b670452191c325409f8102011c78890931fa6311404f8f4d034203e40b7815503e63f7c3ae8f2f22c61e243c781330a1e1ca4699409f81a602040238f1121263f4c3c18f73005e004c6228efb091e3f640c2848d1fc23f6c23087b70eee4d2c04f8ff91eae09e47dc81f105c11ede3fb8793119e3f7c0ae8a871e5d01e63db80789133297413d48839d923b943278eec8cf70d8c16c84c3161e28b433c867b0daa2b9a43ac5e70e911f9619e8a3a8d5f3c9428c460b90ee1d7c4ed45b393fe0d1450b4561a77e2e320c2c491292d022e2c6920e810f171434493388107021c3058082810f0d04041408584522882041c185010a020c37888c9067a2482041c18501061c62042c185010643e40428087123502160c280830ac251ac0424087830a020c87c86ae810b4f74484408390e220944028561030a021c0458083007e16cc3f283a32a8e0cf4042447d844625f2042c8eb23ce23da041c083068a423a041c561110621c443a808307460cf40c28825100a021c045808512ba479c4b585ab11320f24233855708fa255a44cc33d0116021c41291e712d6061492d809d0da21b3c4c78b771152255a041c87110ea2094041808701160e8c47591e711ee226492d86d126e230445ff95149133022c043882511d6479c47b85ab100a061404281c308ce155c471847da45602ac22a83ab08f9220e45e833d117121d62d9887510e22014045808508ce560c471487590e216cc19e88050fcb560c8f789568d5f0cf44c74185830a461446c860b867623422d9c979067a240a2b0c949067a23620c2c18524c615820c2c5b3030a158430588f7067a25aa305d4430af2160419691df0c160cf43f2460b8c16209c40e88f111be1abc47547e58c16209c40e895d12ca2544357c5bb120e4b7c484460b810e022c8f3900d136d06164f081c5030916ce4e3856192260cf44c344dfa5a6024a1edc3a306150d6e26f84db09ba102c094802c86170d6c129830b007e1c5467f85610b66338c5f78cd307b61bc4305871b19f621c443b88050c02118c44e8cfc8b670c2c01f872519a2142c96d456184a600fc38a8cff061633dc96d953684a7094c1d18561061600fc9db803f147254ea2b0c03f039644c4129c35b0616094c96781de86b70cec1a0830b0386158459d41cb807e0d6c0e5907f06824d3c39281c2839741fc1ad81cb007e16cc69087251a0116ce01f934f06b600fc0e583bb0c161c945fa8d1d0792086c20988c7264a36b42a385b926fd0d6e01f81cb061618c41ad8cf119d22fb483f8ce30aae42244379015189e2f5c9e295a50b72339c9728ced133a292a2ccd58f04bd0d6e185834106b5097e2d5859923c6069a0e5c30b007e242c83f81cb0386097c1a08cf684bf182c12f41cba0fe072c2b0c561067a16cc392803f18a116ce1a08561807e1c949a341cb807e0c2c0e5835d96a20d6e19d8b3a839700fc185818b867a0d0462740a786ba20b4053800f04f218c411a40a7868a029c13c87c903160cfc5a085bd0dd61f94a598b388317029c2d9835b1c86062a053c0a704f20d741a287c9067e)) (q (ReplayFast.packedGroup 6 0x1576824864c87b3004c1ec449f97fe0b642ee8c0485d74b5c5ff42058b5608142f385e5093e0bac2add2b924b228b4587874485d7081417595471a81127e10281f52a8e0bac24f83890e8216ac2f0809d11261b3c33b879b159a350224fc2d91a810bae2d585e70bca178404e855d0e5a1aa424f835901aa03cca1e420585d6551c102855b1a8215fe0fa80bd25c22ffc05084e904bd156e10292e1161e30143a486d7248e28b2102c459040a3eb229ac03f1585061e8bc83888283061c92f8141290a0cb4335872287fb100418f81e3989a3fca0c3ca8f02831884ac18a2f0c821b94a61855b02821bfca5091fe828344a4320855b298641e44e381d50bda0dac0f181411042454481981871a7105060ea836b225217b4ac18a2f0c8214d481b905722d6527c0a589bb17e2442c2a4814083c7530cac186410ab641e43218a2f0a6a509c35886e50b02184c81b83e522763c8438f8fb7251e516c1fe882f03c5156ea1d94bc8a6b44a40e3452b8d7a1d14498874283c744a435881e30385127601085a888a74ec40e143d78466283a109cb330486288a0eac9fb0dca1cb40ea8477233d07560ea91290425075689481d487731c54294871910de1f7419e83b9019a0c7c51e907717b50ee65ee8a3f20ee32aa1c2c97d045e1c7443b88790ebe20e45e386b90c0617f415f81d70b72097a18fc7fb17410166397894500b10c6e7f885fb1eb10c36313918f0f5a1a3c371915f25be515c9b682b3061a10dc2954233a70e2c7a0f1c3fd142d03f60f180fd2a963584ac1954b03c603f4372802110f20cf41198c6312b231dc63c8341189e18cc6439385063d08ce07e802110e20cf4aa581e310220d0418d8233059a269440f894a863700844388811067a0c6c3728879107221dc3af838519124d3c008925b0d0205ec80e85fd0b82325a1c2c6e5077251ec4a6838487731b944b083858f020c7e92d817a86371b043778c8910d6051a119cc93194251ec71341e383c608cc18cc327151d078e30f864107560c644be822f2afa56ec0f180fd067a08cc9c486e51042241427388b7064e3144629892718c1078e1a080fd81fa56ec18d81e30c3e03f44be870f225227945ac944f2b2e28bc8ea8417289a17b48048fe1061a34c218dc0fd0c3e0c6c0518995284e565c51792d320850c6e07e8f9b07710c5eac184c083c7008443b875f03c6407494486810d66028a0f1c1e3128e028a0f1c0fd12fa008443b875f105a078c548866d13e5078e11792cf0fce264207ed58301fa251c0f141e9941a19b459b41e3814644a407e870f03864bd401081df90f220e443b875f003903f689481c325ea25f430f86e50e1e0084438881103be078c0518a2f231e1eb433a89a72b9e03f410883171bbd078e43c883927ce2dec9c1948083bf2e9ca6f8b99039f4e0c82c4021839e1c64377802100b21bb45d0946b2271073e02c80210e321bbc0e7946b0e6d073e01087190dda1bbc3fd405980421c6437790f9174e1c7487c802100b233d46eb871917aa073a02cc71921f21bbc01089d3174e0d145808059068234344e781de839f0d042ed4059804243e438e8f9b1a8d008683f871d0042016403ec07d038605262ab934e80fb0cf49a7855703d100860a4807d00421c742a385d721fe4f94209901f0b6222120a4c0590e321bb41e141278ab654da03ec05900f902e61c289e480b30c9c0a4871d0a8e1c6437690f90e2a0c7c68b83d71b21008602c80210f0e1c7202cc05900fb43e493d4059839e008602c881f0042016438c86ed0dde43e440f8daf123a114a02cc05900fa1c647d786ed134a4a048fb407d8e3a01642a387190dda1bbc37490f91a8e375c4e98daf13361a3c33a8c21024d016605c8021a0fe1c742a387190dda1ba487c87151a2e36440a2802108264b242b4939900b21b44270853521d63d940618d4900fa4e5422284af270102e60f1907f0afe02e438e85470e321bb487c85570ab634ec18d834124990c6e34b90a325e6104ca688535063612720f1d07f0bbe02e48cb871d0e2a33fc42680a703c64b5c81947878a8e0c9c696418395c25702041c08303051e1604187a08963020c25847818106431a3bfc08319611df60418de08ef3020c760475d81061e023a9c0830f3d1d4604187508d93020c3c340b7810602da361c0830efd1ab6041877c8d3f020c3a9463b81061e12167c083059d17de04188668ba3020c85a409f813e3a2a24fc49f0e82381a119c5d112fa187c6a282331dba15a49c484230dca1c3c4108495145e0c6466c8ddf08ba0d9c891911d04f2218c77d45d18862467a2b0cc63115231921eec3dd122115764e2907a85f70eec11482fb0d8e1b2431d939309f115367d388548a8b17dc69444a59a46488468043af83e253521b4d29b28c24d020aacdb7076a1de200dc01b290e2a3a00dc72f00361bfc1b481550d2227540e993de86d318c496b41558e5e006c0aa869f09490a1662287ce82ab1cbc098842302aa23bca4f4155884623bc8ca907926223b34a61832d06d104ee9d08baa803704ec5d78341003504ee0aa856100360d0400d813b133204c436188ef0385006e0aa813100362ebc6c08d15144208a48ef929d1b35006e1428a4f02aa29944cc86ff0262006c91d8a78850b04c40aa842313320a149df8229253a0ebc68194c712fe) (q (ReplayFast.packedGroup 6 0x8443c883910ee1d7c031801d263d049e2ac8126820f441408383290791041e882934f0e4a04060c5835c813b031449b809d00c616c4058872c813b3c3404e81dd142503860b9802e818b018c5474007a4d2001a061c063269d001e0808007018a54ec1a080c30202001c37f80c50dd21c6c385953b06162e440ff851910ee1d7c3368a14818b1c2c080830b000e030c38387090dd21cbc08381390e3621dc43c875f1072038409781c3177e2e7c5ad86b30d7217f430180c50d020afc16285b90b76075c0988599153d04be08080070e160c2c070931902021c2c18580e102721ba4061871b020e04bc19e8be110de1f741748ec306821a52097c007068233aa070c6e90186040400381390e36041c384812f03860d7443c88390bfa180c0d988770ebe21c440888050d661ae43408ec7053a03841bc921911aa2d5422386c324aa119c1fb9488825f041c08086e90186001c09c871b10e22044384812f12fa088c26791a909e20d04a408ce482731c2c080830b0272001c05181ff201d04e6080870b06160d040038807000e07fc9de412f930a13d2083c70b0202001c083830b01861c24374812f0e3621e441c958302724ed468341398e1604041858007027504be080870b000e041c06187090dd21c6c438881111ae0eac8cf830b2631041e36a86d71f1e1cec90a410181861bfc0808b97020e146409781ff178504be37f8a230e161c1c34d8709174a2ccc30a836921da2dd42578b86820f1bfc38587070d3604041098a23172e1c245d281c301861b540838aa5058604bc5c38139104e216c35a86811f1e19dc5548bb08273288c161869b10121ef47e5826708fa2f0a097c2c3256e27f45e1885910b620443de905904ce0eac1118646820f1bfc0808a230e0e1a6c0e18b970e122e943858b3301861ba45a581071786551c5d885bb02334ee42fe8331106a1f84291410796960bb42678615256e113c7358b87044621648dc4101838a040409781070232030caa386ff27161bfc383869b0e121cbc99181390b7e04c209cc6ff0daa16eca20944b26b2111c15f86770e7a4e8a097d5830201046637f93b2820f041c37f8e28820f07fc080c1010dfe39c2080c10702021bfc383869b113e046426793b282331bfc3849322820f1bfc3858a9682031bfca8540c38e121bfc06187090dfe198c003874a81871f94331408f8caa063203dc33d1921018e0319129000f018c003843f00c601ec00380ef0202023c09786e50c42208406183ad22ba51f4084838b020e13940b981c70a7e1c742dc905c82030404047806300f60754102871d10ee21e43af8839067a049408c80cd040632b208cc125011e04bc031807b03aa0074650410180c601ec0e181d5014604bc04780ef164e077c38d408f825e03bc031807b0a8e188441080c3045e023c08c83830dca1cfc1ea86e10202142208cc715074634ca047c0631042001c38a83a30ee201fca53400780c601ec0ea808f000e0b640618bc90cf5043663b833d16f1030e4be8062800f018c4be806300f60e8cac180ef000e08c4117808f15124b541b18347025e075437282050e5e188498980c3161e02842608e99038e108c0988119021a0bd40168503115e3af409c84cd019a0ee40888c2b25ea42745c5410daa1a49fc08640c38d4e198420291c8800f04bc047807b25aa018c310836103f645e40038742811f04bc0318745030e04bc3a3828900c6480c1028715011e3b642f780c3070e07340b5817d04ee0f444be8a05034105f68cf8062811f01ec16c82d3025e1d143a380ef26623cd4705808f11a621ec4cb40c380f604bc3a3828901de018c37282051db217bc06181d102ee05f4790897d0dca18fc32d810882fb04bc1028ed900c601ec3a382890bde07440bb80c30c4a01ec16c812f01de018c0ea86e50c4225f4abe865b179200b41d39182825f018c36a864100c601ec0ea86d50c8607e416c8bc9040a04bc1e383d123d104be031807b03aa07e438492030e2a09dc09780630daa190c0fc915d0e1203bc0be8bfd0e9105f61bd817c84ef13fc2c141f980c61b5410281f90cee40bc3204107820e54ca03dc0632b060f6403186e5040a25f403d8621069216541d38543209e1b848f489bd020e4ccc13b407b87be25a410283d900c61b944be83e114c609dc03d43e180c63c5c4be820507c212621efc20500c625f4983807a875f0ebc0ba43d980c644a403186d50dca08144be90a706924c1c8f4872d08e2467a0fcc73d030e018a03dd0a723d1018e077803f00c60d8c0f3807b15862c8481381cd0d9a1d1a03dc06303ce0d8c03d8d4123e64ff2031c0ef007e018c56141f5834a30b40d44063840a07e41b080630d9a1b5439e90270cee130caad8c73091a2ffc00c80a11c6e4d4a031c1f906c203bc10283df00c6102c1ec81f117fe035400780bd23b6028475e40638b6e018c0fa855a889b36cc2c69536851342f43a341f9840a07c496b838900c62ffc35386610e8a11343a441ef8512003a05ecfbd001d01ee07781f9017a01ec96082050c0e07740f7874707be30120f7c1f900f61b348e040bda58202f406883630ac638940f7849f0d9a33e20fcd2c11a8216a40fc8361138507e66a085a903f216c492c87448b534b041b185631c4a46720fcc1f90b524b044e145d7a80a1f622d4c2b12aad) (ReplayFast.packedGroup 6 0x1e52011c6e501ea08d40728117010a008c37186e70da204bc73085151a8200fc55d813927c612b42dc828b0aae502a09cc09d0ab23a9a097d4450ad615bca6540f581ea04bc2b79132825f03d404295d100461b4491f8bfe81eb021416c95d1022e04bc07a8bfe825f008c366849481eb4d2426440e5810a5744072802305a60b6409780f5007e1b9463a412f8d9a439a07ac6e319dd039604281170dca1b8c11a812f0a2a395c1bd838127fe467404295d10e561b347b480f501ca07d2097c6e50dce007401f9414822f021416f95d105ae1b3c011869901aa1b4491f84ca81b30c441ed8796810b021406c809b0d9e1f3206cc0c50dc60cbc37286e7046a395c28a85cd04560074a7c8225069e3a1a062cfe7141102163698085055e0ab4a314085a6de026c9ec4023818a3a3c1c08e5506f63a4c0d886e3010a1a6c01186cf020609e4169811701a24cc481d8c0d1dee3aac953935f019239cc7028e6100be193c01d80d91d460e7c09786850d12374a097c2a901a2143c3d786c908be1fb422e85850bc6172c7544117818a021408182d31d1e0e041bd80232ba21cac36786cd17fe0a246068c1926be07d2081c6e50dc6166a062c0232ba2282405880c500ee1b343a190d51259031601180b114121b3c369824f2212518a042c023010a574406281030d9e55a4373801d0e561b8c24e88711022045c28c8d8f115207dc6b8809d1406296c6de41178dce0074305849c82071b9c081807b80f62e4a081c3db004221c437186e7003a1cac36781030a3237446e388a9135e35c45018dbc82070f6c305802081f72e0c19e8c80818b008c04286e7003a0afc3728dcd246a1272042c0850d9e1b9c00e80232ad23034ae886e5018a19cc75592a71ce60a9c3278ea324720e7c0798c732bc610dc818890103563a9c6f98e550f0a1a143448dce81931b9454540c58dce007401186cf2ad2548433b40858d9e1b9c00e80232ad20214a908eaa810b1bb436786e7003a008cab48c0d0a1e0afc06292d90dce1b8c28c834515ee0a0c0428e60818b1b3c34086770dda1cac37286e7018a117c46083bb020a3a6c503839926f50316373801d018a21c424e40c58d9e1bb4373801d2ad2303415f80c50506398496c80858dc6021428c40c5902220fc36786e7003a1cac37180c50a320d1458c8aeb21f2280c58289af14b62c34256809c818b1b9c00e86e50d06089492b40238d9e573c06286cf0192008c07d956915a903ee069849110a60fd204fcc730ced008e062814f02ba032406280230a1e1b3436986e30da22b5c29d8491126224aca31832f013d0326062809b218a050c06480d123f2074c56b83f4819303140a186cd0da205cc56b8540818b008c04d86e50dc61b9c06280c906ea0b5c16f95d104da08d407d809d1be6557473080350a2a089401f8e8f14d24a7c2ac8e55207e446207dc0c90dca026c11a86e3095e35042c940c9818a008c04d86e50dc608d41978d531f22395c1309012818b026c369802328c60abc84a832727b1008e04d8023018a0ab412b8017005615bc37286e7013a0fa474d8df3236e109c7514023855a1b34368876501d6005c011808104b60b840a290a1066a031a062c2ad0136096c18c86d313b246c490d40af84e255a4147409d818a0272045c5bd0115027604e94c3013a02bc9ba8b4e815f02bc60380c901f602bc6ad86f7013a510c2a380af1aa2356c3718893298a352c1a3927c81f702bc89640c9813a03ec47d80af16e2040c05780c9022e482c5b84117813a0c7407d40c9a3be0272061c649019102be06180af221d030e0618e27013a1b8c08b8b4f2886151c097889312522daa097c09d169e510c2a3811701861b8c449833d1c4e24a463441178186031471381c5022d03163a7809c818712fc04e86e30282192c0618223169e510c16d85471f7a22cc9319257108a224c8138839042a013c0298ebd03ae180c0e340c386e612fc3248b4f013a050416d932f050a4fca057cb4f013a03ec057809d06e619244eb832d036a3e42057c821048102765a7809d0b62482492d92030c9618d401f409d969e12fc062920901861bac1ba809d1c4e02bc32586212b0655f40078719045e21e441c812f0386125c5b389af0bfa0ad45b5412fa4120cf40bd894d2a721a5463140af897e0314061809d1c4e482401f8059004202bcabc8496815f21dc3af8871104a204406284bf015e0cf42b08c6518de1eac3498c68815f21dc3af9209018a030c37581c316ce2dc4460862716ca26bc3498b6a813b09e4061872f24120754325803f004202bc438809d067a070c5b3872516c9031609780c5038504be19e8125018b41fc0a3920901861bac82340c3969e4824031910e815f48240109065205227ec5728adb15be2ddc4d78adc813b158459c407d81b60a04165401d813a00741858063220a551c09c801d018a560c205812f04aa4c4c0318715065e3e4404e80c300fa017c38a80af0de21c6c43b875f08a604ec28c81e906760f5a09dc6f10e3621e441c88770ebe0d043c0931e815f02bc38d8877240e1d843af866d284502be37680af165d04e604e801d0616018c882412f8d52030c04e8a71018a560cac78271043a08dc7de80530869030e00386911f5e14aa00ec09d003a03143e581ff00c6041a00ec0c300c602742298557000e))))) (q (q (q (ReplayFast.packedGroup 6 0x39847498ea90062036c140805b053606fc3d740238d9e573c24885b90002007c01180331d3637cc7428e611d26037c132829b016e03c48208609098e108c22f80750ece1da43b587f30fde1dd43f88ff91c0a24ec7528391077e03042a384371d462afc3fa8f511e5a06ec0db86f9285103063958ea709e6066c50340b7803e3a146f980011cc2099406f8e9300463a6c0198e550712010c05b876f0fa220b48a940b780ea100c21192731d4d010e0d8801f1d0a0a6c13280df1d46128c03a875d0ede122424087d11d563a9476786731cf500ce0728de900863772011c5f10002007c6f98e851cc23a4c75180df04ca00d4004904112a618242118a7100ea117c23c87691c0a1dd47fc40099be600d400f8e8504ca0a6c72a81b100121204752847310fa3812004cdf3003e3a1406f877c8003026c00040038d9e08fc33b4001816e108c747801f0e561b9400184372bc637cc7428ea7006e008c50392c71ce61ee43b387690ede1dd43e8801f1d0a1b949638e730532098c06f800106ea46b416540018f1e4344019801f1d0a054471a86e5258e39cc0b18e5500120bf413180df00023a4c0d7829900b603040998e41032a49b4702827d1cf5030628785171e023aa4752913d090a3aaa019c01f1d0a1b949638e7304c60a6432482470402476a011c0b7000610dc75381050a1e3a3c372802311664582011c01f086e3a9caf18df31d0a037c21186490f1603dc0118e34800702dc2118e8f0e5637cc222816b140e000c0af8e348017401c11a400380060bf42e181711ca9000e751803300063e9c7394003803e3a1406f8a330ece002c754878f01ee098c001877b1d5645ec74940338d9e1b349fd92510cd1008e01986e51f7a08d400f815701d60bf418980c11cd2008c73f40eb84f2007c371832f01d60dd41c4850f1512041473783a91d050306019801f05fa0c4c0608e6f00463a0a060c4f3018103ae00f86e3065e2c6c1c440c18dce0c9c9a740b7813a146c747809d003e1b942478df31d0a016c07a80df1d4e08d4459827908361064324850f0a5a14cc7548e35037a02dc32f8e7304c603042418ea50baa19cc14740c1853218ec2e882fd06ea38ba05bc1bd003e3a1406f805b0e561b3c3668eab0cca0a7424580c1016e281c829954281a71b94373839908d60faa062c6e50dce10c4890409b80ae007c37286e7046a22cc8e783eb08f213a2011c2630532092c3dc401f803e034c011809b2ba237cc4588635018a01da011c09b003e008c36786cd01d650cc6f98019207903ae06995d1003e1b3403b86bb09262ff4062919d093e40ea069c09b003e027401180d31be603ac86080811d36006420e8ea3084a540c75340d3803e008c367954d27f5026e08195d1003e008c37286cf0d9a03cc8ba916f091e00ac08b84c501361aec33282ad21fa4f646a080d2822f040c00f80230dc64134373809d1ea603d4753858309661cac33f935f0d9e19f2081c01f013a008c39586e50dc61b9c25183e308f2117c7028ea31d1e10a475385830c0e183c2fc816b1d5239541918a0681eb10ac74d40e5806e00d472d40c99c0a2be428d401faba2007a060c0530955027e5338c2e810b1b9437186e70cc629b4110822914ce369a00fc0f3003d0176aef8df2803f021402e801f084618d404f810304f23a8c367956900461b345ff80c10192192433490af056643f47308e7b0402039413a8e9305420cdc1378e410f8e073493a87f71d522fe471a40e58dca1b8c6608b4b0452291a064c10301361b8c34d825b207639cc3278eaa818306ac1ba86cd0e5e2c3c54c87471d26096c0e681d101810176079805d0c6a021606286cf2ad2035425482e480bb03cc367805d09720214ab482e4810b1b9439584ad03fa129c5628d41188e07340f781a480bb017409780b080bb008c02e86e7003a30c437283db14ce1b3c36686d30da2032482f85b9010a360c24680e5173e0d1457f813705d6201a072c0230dce007461886e507b6299c38d8871102239dc08880230dce007461886e507b6299c38d887910721cac36786cd0da61b4482f86030b7202142e081d71b0606a4207846f19860cec00784a480bb1b9c00e8c310dca0f6c533871b10e2204402e80c90dce1b941ed8a67003a30c438d887110220174190939a81931b9c00e8c310dca0f6c533871b10de40546bb8d8d183a4f1c647405d8dce1b94a9b90591b3d007e3679569003e0314429401f8d9e55a4395801f097212ec25681fd0afa07b44298439091e2b1430885d32bae01740e8832706ce4d7c06482b31be63a4c71a8e052aba4d4473940d3864e039416c8bff018e4daa00fc11706ea108c01186e50dc61b9c31a801f185e3a9c21d84331d1e37cc74d837b070200dc74985271ca9007e08b80230dc61b9c00f8a6d01e9007e08182d900461cac36686e31d1e0dec1c08e93003e2ccc5a5835117a20a24069855a803f3a3c37380230e561b8c1148e61067a007c51d8e21035104be373801d0dca3a3c1bd83271d260f6cae341178dce008c3728e8f064e0f6c53380f5886e3a9a069c1ab06ea1b343978b0f180a1d1474981d1039a06e4060ce351c8239cc88882a50601027e06880c101a61b3c03b809e810b1b94371808481b31b9437180d91d0d02164f183db144d008e01186350109039637286e3046a) (ReplayFast.packedGroup 6 0x463c2f8403784ca3982019c0231be6000474d80330dce1b9404e84b3084e007c00186bd1d46295c13182651ce604d47304033804637cc7478ea91d3605c436686e30dce1b440ed858302be143c0b58e55007645b407381b301ba00dc3958a071c6a00cc702403b9d1e05ac3958a071d5206cc01186e30dce160c2878e8f02be37cc01d80710ece1e3caa18e3480773a3c0af8e3508be008c37186e70b06143cadb87910f261dd49a58e05003e11bc7428ea9036637cc06e805b04c6099473086e5223a217c7318e6d09060a5a019d5b70f1e012a011ce8f1be6008c754843d086e108c0af816b0e563a8c74d8e35140e121c28f80408047000436886cd004614ec75384b9088a026c0428e608047000401180332bc60d1c36686d10a7e007c35e8681095e12e437286e30dce3a9c7548e35013e023c28b83bb1af200741b68dd680673a4caf180011be6008c75481bf0d9a1d1c368853f095e12e4211805b003e1b9437186e7006e3a9c71a8e850a2e027c04780df05360eec0398d7b2a6e1d9c2e286ac80473aa46f980231d1e055c72a4023abc62254753400b8dc61b9c699850f0209002600f8e6704c639f2002c01f0dca083c0054003803e3a12000c001003e00240118423000610dc21e80331d3637cc7428e611d4601543b387f3000a143c7cb91890c92121c2448ea922f63aaa002c0230846000c6f98001087a00cc00f8e851cc201543b387f304ca037c21b8ea3001200ec3038ab506b23aac5788e7305720014073805d0502381201dc4371d4610f474d838f08463aa424383ff0a3e38d40af8e8e80071b3c01d8ea71be6008c00480010006010a02ac2650411010e211801f1d0a398413280df006a01d43b3878f21a2579c73980e50572007c10b804301ce0a4c8314043812200148d38d2f1d5238d4ab68e40800737cc01184230012000400f872b0c92010c21895e31d0a3984019826501be01d43b4876d0fe21ea40018f0108423a9400c838d00aa281c27983bf08be118470280e7246638cc4b8828c80ab3a9439586d1114238140cd81951caa39042d18895035a3aa49a681d32331000e01184230002010c21880331be6398400f8e8504ca037c03a876f0fa21da43ba864900121cac28795d1020a281c03e80e700c20154739824505fa02c4587800280fb398400f8e850dca1b8c1498e05151e14546a0845f1ff1018600f8e8501be099402a8e730532091417e80b106ea0b2c03e827923c2381202ac2b904b6240418789d8808737cc01184230002007c3958e851cc21114751826501be00d4021850f020a22945038ea500aa034a021c023088a000473086490012007c39586cd010a12b48a19553113257748b2917b1bb100ee24684930ced008e00080231be63984753803101d5008e04e80090002007c39586e50dce008c6f9805b1d0a398413280df006a00ec2518e9b14ae159c02180250f321924247801f1d0a1d9c3b490d10eea579c7fc8e731c0a0ae432f80e70baa3aac06a8ea5053a06ac2424043891e007c74291b524e6106c91c85331d5200ac7528f1d2aa6120c3bf8e728077007c74282650dca1b9c1f1847908be297c702402382b200ea004cdf300460024747801f1d0a3a4c14d817107123954547837704f23d8a01dc6e30dce03c4820860f0992160c24783f4804700047304009800239846f980431d4600d4011804300763a9c2118649003e1b3c36680c51d0a3a4c33493fb04ca037c14d8009057601d403080f10ece3aa43f9827f1ea23a92062c043088a00ea030c1bf019100ee0218001013a0314753809d003e1b9437380eb1bc6379c6f5829b00c210946f483e308d611e422f8ded1baa120401d80db05021ebc0d881bf1bb641046f840eb813a007c37286e7085610a474a8e8107c611e4132845f14be3802062cddd1cba10a472f40438046000402140c1813a1b9c09395cc808737cc7308ea70062578c20980851cc200d400f8e8501be099421180750ed21dd4749872b0086030450391c3229a36d472a8e0503223902060c0c10c12053475485171c69030601a801f1d0a09940608e928087398401a801f1d0a0994749872b020a281c021819b0183470c72a40439cc2007c74286e50dce0a4c70282811ff251945774031891e1cac04e80f51b8603142878055020a281a011c001003e008c0188df31d0a39847498ea901be0a6c1328035037e0304256809d00863a9c06480f50be23a8a021c4ad003e3a146f980011cc2099414d860f1caa010c8b792390a663a9471a84830bed010e72a8df30002398401a8042818300040188df31cc200d4749801f1d0a030430783891caa0ddc07580439d46002402140eb8dce4d3c37285f1086e3a6c04e83b30a1633aa060c02300021b343a38ea91d2606fc6f98e61006a007c74282650536037c75380c91d4617c407a80c10fd603963148e7a819310a4243875c80631b340118747000200c42608a710846548406040318d9a008c3a38001003e00c4149893b0005030600f8df31d0a39847498ea91d56037c1328035053606fc245875c806300c436680230e8e1b3c77b8c0f08d6030404e821f0a35030636786cd00461d1c0188ef71276117c000801f084637cc7428e611c0a09941e08ff8816f007c06f80d71bf900c622f80230002007c23f848f094202740648df31d0a)) (q (ReplayFast.packedGroup 6 0x2741f78133085a151c7bb83e30c0a072491684c1205e463a09bc09d1eee3f747bf81358aca0f8a099c5f11eed04c67e88fcf0b0e3d1a097c3b70a96528a08bc35501be0b3a000c0010ab904160008530820700041d340f580020eb2079c00106290036000800c81e3000444d40e9800203a2075c00112090396000924a81bb00042c840db8002224a06cc0011bbd034e000836e819300041d040c5800233e2061c0011f3903060008f20816f000486b40b18002112a056c00125d9029e0008a58813700049e540918002413a047c0010dc102160928c3d278a371203ec58b285a17fa03cc0010db613ba03ac00120f501ce00091c080e321cc8d44061a37e0182034c0010e59018602e8f9b0981017602a83a3003a0b3202ac01b0093000492d83da8037006c8824041a11208ea01fcda92132327200dc535003600fc020809d0062011405e8055024e012202ac1f12102138c260404980020274018908910e22044022803f0076224c6b5953710da0012022c001204d01060318c6c8037018c01f8bc5013a43e44388811003500ee000803a8037000439683a3112616dc00d8b90807709ac44980048063000492d401b800a21b45c0400b88b2526a004c65911e900160c280550016510c2a3800524be477ca6295371ae60d1c004804500362662002c03100ba002c8ef8a6f0076010402a845f115a015401d8041013a00142e78a78800b002c4cc822d00360012018c0550076002c0248041013a30cc8ef81f1065a30941c5947b0b9e0afc40a881113321d7c419801b0d6e00c202ec05d001601248ef832d25be030c18f405d8076010404e83b309da117c005804928f620540f8832d0ebe0e2c15f805d07c6018416d92df046a02b40b783d31ee1018602a803b08be0104260405d801601240a092df015a3e4412186b91b790156931800a807701541b295830076002c0248041003607c419694c50ca201a452281951641015600581f1065a3acca63817916f90106005872100165214005805508ae108c09880411a064d3c02e8d0f0a920a8c00581410082345421181310d021a0c689938928ea4de202ec74f00150156005948500ba01540208b5700822fcc005858126ba457c52786d71a2652f4679889e80bb0cac00540558082002ca428d108093530c005c04100164ea2020c33b06822d02005c0010016409caac8041007e18c40078623009e014c02481f1064e0eba005c0012ab20104318925b014e538c005404ba14e010e310865706cd010601d825d00825564ac18063133243e443b875f00860cf463d86b329021a0c1d589e51955010e43b875f2b0626645be9481286a0eac4f28bac80830754116403b99520cf45d540398aae1a5201bd4c924924f1a019c3b7013900c661a81411871007e38788ab1aae1a9425a866f1815002e54d80a717550026a42809d24be54dc8ef832d24be35f46b9814125be36046bf94870dfa2662002c14114f500060008e8f02ce002c004800500021cac21c8ea31c6a576c503400b9dc60002004c001206e3a3c0008167013a001439586e50dc61b9c74d8a07084a00240828ea31ade143c622867e8013154c08240059d1e00040b98ea6800756dc8e8934a800300e40018037000a1b4c371800128c600ca000c01f000639f40028e670532379c06f80090016108c00086b106ea01e41684003806e00040058003003e1cac36886bd097a00c4acf85e312bd00c6000801f001612e435e86d3000a000c01d9035262e0e24018403b8002002c00f84bd006e0014372869d256a09ea01bc0010d9a00e44ea86d30072000400584b900061244002801f0d9a367449281d107120c9401880371bcd00e60018001001612f424886cf03a625c42e440378016000425c80030922108c00f8d9d0bda249470381cd0b0a0e240188e4b1c7600dc3ce8e911c2a05ac06c40378dce1b94371809f0cc60c2c3f240318dca1b8c18882530f2d0016000801f0d7a0004002868f254d001600186810b72007c002828d1cc21b9437186e70a2a00740184033865e3a1a018d339044900962118072801700940058df3000212cc0194025804a00c46f9400b8d9a00942a386e70dc634cc3688003013a37cc214800b00621502005c00b0dce1b8c69985391c32054474440259be6007c37286e7004a00e401d8e831d2e0f8ca2c839708be380ca02803714be397a01dc0030c0e00ea01cc0250006000401c84b31d4e00ee37186e70a5a160a01cc6e70dca1b8c04e8d6f003a000c0128ea709361cac368953f0a5a181c54e4025804a00ce04e86e50dce0f8c2514025813a128c22f801f0dca1b9c0128e8108f23804019839504f20a0411c8e5c8067007c740826501363972012c00109661b8c37386e50e56009475380030b0614bc000801f096e11ac23c80b70d7a3a1471a8ea5126a1204749829b037612c404d8e608047193c34d400380021b9436686e70da237cc011809d0066000c29d932d07c612cc0cc40038066008c04e8df300021b94373800309660f8c01c40038066008c04e8df3000600e607a8ea68007000c0198ea9004637cc00086b1003e1cac37286e707c611e41cb8f5308be009453a94050bae00dc01d80c11c06386c3ad8039052a2404728403b9cbe002c706403380461b9c37280331d1e1b4436686e300020f8c25981db08d6) (q (ReplayFast.packedGroup 6 0x18c2b485ed07ba402477581731fc102a6a57844701520012058c011003e1c542c180090c4e114400080fd003a00f438b82350e1e032404784cd004221bc80a8871104a355c2b48f7f056e04d4112401f88a2004438780c90002342c000801f151d016658a94911b9d0006018800100b202c40e38011001200f406985c12735034e00e8009026502c600080090042004402c803d14ce41740e340ad90f220e4437901510e2209401e8005144e162422391cd0d023ea42fe8dc480b3189c3878059011d02a651385888003004400491bf000101f6004803d0c56289a000c6270e1e023c266802110f220e44388825007a007453385b7015600040548005144e1134822807c8153000422888ab0c4e04ec22a89e90152463ca6585d6802300440698627015a0014784801d01621c3c04784cd004221c44088009007a04142db80ab1f8604440e3947f08ca363205fc6272b9e02fc06782710b41041600886270e1e407c04740d38c4e002478480ad0e1e023c26680d3006203f601e94d281a7189c002801d0042002401e84652829004600880310c4e02b4784870f011e22ac20580d30c4e0e9405880a501fa003c94780532a0103f6004810680232adc004d1291042002407e80b9013a008443888252322143c38782fd1196189c324897d233e28bc604812709823fec0b082ab079603ac0539123223608041288105099a14dc00284471e7e3ed47d2858f053e1ed2004c0092252232c18b4009a25256ec8ec81470706189c00480110d02488a008c8cb23b256ec0a389e507560074618871b10e2204400880a3067a53c46494011ab7600748ec8147186200420a4cfdf0882516a0a3d309041e1f0a0a2c781198904de770809c82071c4c081412f825e32fa099c03d178a00f4636410d807a2b0a06cc063012700f4882403b807a036471580932a96036401d8557234100eeaa5801d0126036419e803b14910366086954b01b1043601e8a1c81b300f450e801d012617e497f8a25211221e441c897d0bfa27dc13585b9045e08c40d38004812f394c002407b8062070a02cc4db09ba1b6c208835a80ab0a345498290807b0e8c01e40499eaa001201ec049008a18c40108871107e204406c803d00f6016404b881718362b6417c8055167d025e02c804502010166018803d01b2011403d802110e220fc00e80971906321c02c8c81021a088c31e83bd0c6e185c30c86c50c4e25544088631024a4fd44d784f7000a2cec08985ab0ea20c9c0f887b123c604cc8a08f90821b011400740978e4a00c4092407b807a01ec39280938062071a03dc13700f6036400e8093007a008402286310e2a025c19e8519006201640e38b831c12189c5bd89af000a003c45985ab014e30640528d2523c602bc0e04097803a011419e8b8880f7036401e80450c6201ec51c833b00aa44c203dc0452a4d00f601e8045021900f603d80d9004221bc80a88770ebe21c4402801d026e09e491780312a6e1acc35c8681053a05145cc88e7167a1bac34391cd088e119c2318e45007a025c3b986ad06a6171c9924145804221dc3af80d9245e04dc9a780312a6e1acc35c829d057e1a041ba807b003a21e441c880110e2201441f8279067a325c3758407239a111c23384631c8a025401e8097052621a43bb822321921ecc30c813310c626ca03dc07b01b2007491780591b25036606c802110e220440a2809d01b6001452d934e828b12e402280d90c62041a06cc9fb026d02a605480d8827709cc58141398aae163209bca8f0c6201146a041359bfe0fec0024133804221c441f925710ee1d7c3df82fd0492093416080230d6904be19e80a281ef167400240f385fa442c1dd80e385fa2f5c92140838b6a15dc8df835b0816038a02ac05520fe041a02ac14500aa15ac0108871102220fc83f80830bb23ca487f843902ee0444882934f102e0402041c33920fe01540108871100a44149a78d09020202541dd846880ab07c4041805503e6072c882408383e241fc0798149010503ce0f981c6810741fc0f8934f220a07c483f801d004221c40eb8f410b720514388918b013a15bc7f180050b7a49ea037c3b3013901b62a5809c80d716bc0344023853a0a9c133400384523dcc0358f7f000605c47a7400380de08a404e806b1efe40dc75f806d00b63dcc011863100060e8c1f140039ea63de404e846b08f23dec777839302d6057c7858f1f269603dc00188910eee4d1434f852105d21864097406f845201ac7bf8f73004618c4287813508f23bbc0b5817102be3c2c7a780031e3d01ae81b809d045218c47ee8f53072e01ac03783e31fd21302035c63100d601bc1f1406b8a8e027481b82291fba3afc318806b00df11dc034406b9ea613648b48f870cba1af4adc8f888047027411483b500463ddc81b8ebe804708a404e845f076a18f40998137108621dc42387c10c6204e4214871d027601ac133823d1eee3dbc1f185790ae62ff47c18667004501ae09d8229013a0ed409c806f00d6117c09981370c620afc7b98f77135a0f8c8b484fd0a0203cc7858f83053a12240b8815f0ae63d3c78f9195035e095417e80828277027409c842904523dfa09cc09d04520ed40998f79026f3d4c7bb4133845202741da863d108a200c3188133013a08a41da8f77045202741da845f0c6240dc09b413388be) (ReplayFast.packedGroup 6 0x24ac1801d0076003c01088770ebe004401881c70aae008c19e800b190e262c01f402380820024007802110e2560c4be82230062071c2ab801110f220e443b875f0f7e2044402822f2afa09e400e8001007600e402b804b122e2e2435986b90bfa180c3408ec700460b242dc81b32432069c3568447000a1dcc233928728fd012e0208009001e00844be8031038e004411786212afa26bc9c7803d856a001201cc66d0d662d743418b6280230024894800f004221c4408804100121884410801d0e2a071c2ab80110a320b343208cd91a720eac883813d000900460208009001e0084438897d038e155c408822f0c42208400e833d00163334166864119b234e41d580f1027a4a2a005c00f004221c4020800912fa088c0e3855700e2044411786212afa208400e89af000a07940d385b900164ce42fa86812a92029a007c0090082003c1ba912903aa00e402080090146000400e945312fa088c13c803b093a3ec443b87bf067a33146668981024a2f94043824328aa0044134829b022d00e6004800f22520dd4000801d28a6560c4be822300761c6401c89b300b6012c01e81c30aae1a545918b89252a2cea01ec00f00020074a29803b0e320024ac1897d044600e44d9805b009621dc3df82670582037c43787dd202a1d7c43887d522520dd419e8125007a155ca2a82e9273e0c2434a81130376321c04394830ea5012e43c883910ee1d7c020800903aa44a41ba800100ae0cf40928557028900e6000801d28a600ec38c88770ebe0024007912906ea560c02f804b01f6015c19e80390249015e020800903aa44a42768621003a00045e5924d038626bc1c280048097090c01e833d286a2cd201ed43517d1003e020800912fa00ec38a8fb7065e0a0c007803d00ba3a3498f403d8076000402080090c4225f445f8715065e3edc14180310c82071c2ab8148801f0024310800112fa22fc38a832f1f2200ec0078243284208ca007c0010e2a0cbc00e836b0eae3f32004c041003a024c26f800905b6011406d800f017a102c3119007014a014c1388ebd03ce060a004c009007a04ba004c01d0002127443b875f0d6200f463a804b067a002465e404ba86a2efa021c62f2b1e09cc0578de4808300f4561801d085e44a40008043093a21c4412897d13e200142db810f088e0104a29803b0096479c0c08d2522361fa434080572616016419e87c926ce2a9a02cc12526ce2b2a02bc715003a10bc357404b808646fc08f404380021c5400e897d0082012c03084eb214e1c4c4ad80428097012c00e842f0002127443b875f12fa088c020805715ee2beca1a8af480af000401d833f17b2324c07c8c9080970074000849d10ee1d7c01d804b13fa007421790fa809700742178041000200ec0258ab116322c5c563404b951e44a438a801d000212741ba804b15da2c4446282070d29012e00e8a8f2252000424e88770ebe0dd4a1a8b0b15d2230c01c4041803a0104217810c808300f4561804512fa012c00e800112fa043c020845922361fa44d182bd2076253c54740418032036c021401d8746007201fc66d0d29007e4be919f284e44a4abe88210e2a464483f8079055634e44a0916b12722ae41ab401b800200ec5928b3d133a2e4a008c24322064f72004d435197d000601e800915860044004803d000200fc8df806b003e006c6218dc51b1a4b2c2ab887110f220e42fe85b91ca604e4002401b8012000401e801b003e015c340803f00d6004487c886f202a0104ae39339247a16e4972800480af189c68c4041a1f221bc80a86eb001200f4000801b003e104c38680bf0c4e1cd433486812b1e095200fc009007a0044000803f237e01ac38a809f008221e441c801f10de40542fe8084803f002401e80110002007c48e803f237e01ac38a809f008221dc3af8a270d26369201fc009002200fc072805700b200f463a80e500c617040e34063807a4e6a02cc03d00120004949805900c64c9438c8879107201f41a88d55185101f601e8d551939018e0008009007a26c49924059807a36a41a68dc480af00fc004803d0002006c313870d09c2104c36c808e807f002401e80010036189c205805728d200140048011007a0004949803f1b521c6426b8031015a15446e2403f800a0164004803d002200c4513803f2a4a327201fc031000a016401e800900024a4c008862709ae00fc09284650e3100fe455803d00360d44041803e80b300f400480012526189c614871909ae11940188c3c80af189c15982550d4a19e201fc03d000a1c5402b8a27013e00fc02084d70159015e01e89d1188500060188045001200f45618009007a000448e91048003000417982f10dbe008438780090c4e00f40e38011003e0dd400780e9046e015c02791dd00b20cf463f8977197e00e4647405990f220e401e8b91178a155c4d786032302001200fc0090125004600480d8800300240008ab70022189c387808f099a00844388825001200f400f91bf003a0164347918f097202a202cc01f095a00248df801d007a0004008802110de405443b875f0c4e00ec0318f8f0d0201647d48da5286e40045844063a37e007400080110c4e1c3c04784cd004221c44128009007a00144748a270b12111c7fb401f88a2189cae7800100221c3c0478009007a0274064801f0e2e02c4834807d151e)))) (q (q (ReplayFast.packedGroup 6 0x35b200bc01700c2146200bc01b002e03240168005006e017c01881c30b7a468c20580ad0086027402395170c021a040258837239a04a42fe85471319010e00b80c9003600b40028031038616f401b91a3015a01640218447239a1a0402688570d6501362de901510460cc439c404380be0014021907f0096024c41491ae8087070c002807d00c651040418662806f00b400286b1002e032400d80a30b6e02ac03581c30b7a46fc025931d011602742a3866302ca1d340f8924f164207d408e818f039a523c29e8413008500b6016807500bd00b600b80c9003601f422f805d00b2028c2d580310386020434095c52b1e09c48e6845b08b2021469b80d500c6079c0c4804d0346139c01680eb00ae048401b804a810b116401885ab159a26ac2bf40818062070c22f801b002e0324023809d23ae012c049807900c6138404080850b7254a42238463101a218435940858bfa20cc41888110e650206209801b0a8e4f8c95785b900ae1bdc83040798a920a8a02ec0170192006c05680310386468c75085c1012641fc031401780ba006c02c808100c2028c19d85190062070c03c80ad0de61a0c04280c5002e151c55e84e127ca015c3eb800e802f00c40e18085018a23342dc800f2a523d7c3418031038616ac03e87d705de015c3108c1908b6075c0538bff002e097a062c1c300c6198c472408580fa41fc03186fd025a027203cc0310386016430f80790096136c83f942f00c6464c04283cd06a2105c02b40798a32017c018807d09da01e44028811018a02e404e92ef076611a427d8095022207c498a40c589da018c33181ce80f313b40e1807d106601e405c80630cc64f9a05cc0b9252101e642c883309da070c03c92ef0f0102163d2915501390206030800500361464040807a80bb0fcc02e85190036070c040920500090176027805d06760162040c08100ae18842c2807d2b06017c2058085009641fc1ad8063018a151c151946d2881020631085f90b0a01f437b958300b2102c1a8927d0a8e0204331835b018b277c9874081a0fe012c02c85f90b0a13b4ac1805f0816545c04e800f010a015c37b83510fae020493e4085aa2e027427686210b7a17e403e808526ce111c90c8681018a223441c85fd0cc6336407840c580fa4dcc9be80ad0172018a042c5f900fa20ac412888d10664dcc2fe80ad0172198a040c663252202b2023c01b0d66215c80a8859100a0ed475080ad13da088c02386b1010a017402c850d00ae1c3c2118495010102161a580588103020416c80c4810349741494047936a1afc7584019808e0062006d07901c2041456b800d298603e4040872901d212e4042815b01b20dac4fc81e304b6033c6ce84010b65021625c84230e52059c81b906f0dae142483c80e1020a2b5c00694c30282036411a816d02b60dac0768f371e263fac7f78fe51eb213cc04240ed8f2e1a3410d910b17e2089c07d40e981da530c08280f901021ca40b3903720de1b5c284907901c22b5c006814101b2027408380e901f9041e94186bc81032b5c076844302e60204a978918820b457c0b992de81fb3fbc7f584251fc903ee2a48f7e81f303840068aa081c3510c023c44301c1003600683f102e6510a006c00d088600661f6906e801b530c81b814101da03640408783188a41e40098019008e40b414982d50d7603844f388b10cce41e41b580ed0e5203a40b6815b0cce0ff4496924f001903a604e8bf117d6442c7fa879681cb316c73c8c4e81b7007c19e807c81b3076403040cda2c204da063c5e1000901860518053813e013e018804f05b6075402281f127460b8c90f80e726a613a47de91db0c89013e027800f05b601a4029951d033a00c406681c6809f247405684bd009e09c407480fb01a24b4c16d8563018e0d1c03480532a3a036c00285b7074600c404a81d50192071c07280d90452134444f80610776250a072c4490036017c025805900ae43dc268833306f9014e027827101d20b6c14380e500a603e207dc0d125a62a0c3488b0f10e903e66fa856281d34b4c81940e5809e0a1c0ea9276809f01a496982db03aa0a3c146804f01ca036c31140e5809e11d47de8cda81b30cf401040cd83aa03240668843123a02b49ea80d3867a0042066c33d064e4b4c16d93a301b6001491483471116008cad280408003000491240c980023aba05ec001146902c6000839a815f000471440ad80021a6a054c0010a29028e00093ae813f00043aa40938002046a047c0011475021e000941c810b00042af407d8002245203cc001121d01c60008ca280c700045d240618002305202fc001170d01760008b6080b300045a5405780022cca025c001172d01060008cce807f00046d8403d8002372a01dc001190900e60008cca804700045f340218002325200fc001131100760008982803700045e840118002291a007c0011445002ea8880048013136c0024001803a0104004800b001e0e8c5cc8b3d003600844379015000200c40ea8b59003e2d4c71c8b8a8003003c00e800b07462e6400d802110ee1d7c0008b93286a2e52007c3a3001e0074000849d10ee1d7c005833d19220044a1a8c9280230024020800b03aa4d3a007c00b0012007419e8d9320fe329400791290249003e00e8001093a21e441c8009008225f4117957d0aa217f4066803c8017) (ReplayFast.packedGroup 6 0x3ca090c30d0001040600e8100823f00741eb411d8282000208dc01d0a89046600e83c2822f4cec0004115a4c20002089c5a5000104461f38000821f007471e410d803a27ba085c01d13f1042600e8a08820f49140004105803a1022081c01d112d03fe00e930c81fb00745eb40fb803a4a0207cc01d220903d600e931e81df00745474065803a0192076d265000103ae00e8e2e81d33e2c00040dd803a1e5a06dc01d0ead034e00e8ef4816b007405a40cf803a49ea064c01d2215031e1058000818b4d7400040c3a13e000205fc56d000102f61f680008173457c00040b18af60002057d06f000102b6382800081531c0c00040a78e020002051c5750001027e00e8c4e813700744a54099803a44c204bc01d19d5024e00e8d1a811f00745ae408d803a2d7a045c01d141d01fe00e8b5a80fb00745b14077803a2c7a03ac01d17ed01c600e8bfa80d700745284067803a2a42031c01d17e9018600e8d2280bf00745e94059803a2cda02bc01d18b1014e00e8c5c809f007462d404b82c604741d88b20809336ac000404794aa2cb2020c581000100fe00e8760807b5284000403b803a1cda01cc579000100de83c8000805f00741b540278e420002011c01d2b02541a010d4c30001002e2b880008013000402680090a0a0f1483f915f109e3c04005401fa69e00760b4800080373b34000401982aa0862003c0070261005e12d8259019e009c0a54015a5be0002008cbf122162fac036906c801f51e4a2d40079566024c075400580320002001c7290003028c00080070062000483f800300c6000c00d80030022000483f800f007a0014058833d0386015c04192a080070044000907f001e000c09280710082020c05394410d0255ca008c09f09be1054000400f8002003c004860c801f027c0008009000641fc00b833d232601140928071008200ec05e83ab010617f4419800f100a11ea007c009009a41fc005932b153900161938053008a000c9fe80db0c4e001433b86a300ee350a002c48d20e1000e000907f000a000c04f804f0062003c8df8a712a4252a43f4921900220a0c246803f2892433c0814011800252a41ea8821009201ac0908108801f0114260400b801202ba003d1bf000d0016001809f002e001419e8040800b00c404f8017006e02b4064800120fe034c802833d0179000604f80010006005a000c001000701140034001867a000c00081110146027c0188037024a0104010808f00e202f40f8924f007617f44728833015a204482c93cf07562794064400381a6000408880370146027c19e802103e2493c01d8003019202a41dd93c112860afc04a8ebd0526005471b4003867a027c05180310002044401081f1249e00ec08a8113003a010400f812501a60bdc00180230dee143c01b8005017202b434182430d66393c42d861b0c3a1f843bc4005814607c401b8375010201bc062805d03520254234880b101a20dc43087808007028c193859f005e05fa000c0d300620cf400081250082000c04780bd00e2420c92a4003813e00dc0518031067a010400f81250002012c00580c905f62ab401d8887001e4dcc056870d08a202fc06e8b21249e03fc001808b00ea104c0a18cde800703240238011000a030c00180988017007c0188125006e560c01d8059015a1a0c379803920c216e42de800b00ba011c084806b01ed016605c808100de270427d80e910320b9c3ed404b813e00dc0518031067a0074020801f024a00041ba82230152560c01d8039015a02e4040806f09f62054408875f10661e0201cc6830de6418435985b90b7a216402e8047100a03dc22384630756191a00dc33d003500b604087268023025c0308992801f16e42de8096800f001c28780a300b217e40778069005a0174056803900b2001c2dd850f0746004402592f7001e046402b4007806e027c008806300220cf405183a3000e017c03e804b00fe452c97587470d020d8c1b081f10dba1dc403380f529fe4d4c5ff808d015a19c4139839d019204243fc809b0216543203fc5eb00fa028c2f48bff0746012c06384d1002207c43b8838926a60d7c3a0822301ea015c4df921905da4734064899f0159018e19e806280b301ec01cc33d0023027c01880d50076028c0f883a300d2007c0778011011e01643b880f5033e0474091935305b2042471b401181b200e409283a3000e0dd400e8a530faa004441a885b0f0101660928021003e151c040808f00fe1dc2008c0ef004604941d1802109a2016440980f9002213e4064862101d903e603780f18102441a076d59128be4e7a008c01101de008402c801f0222045407687710ade01fe050807f24d503b640e87e100460364092802109a2016401c802d00e2023c29480ad0b7653349dc82ff0086512c292861b0c3a0a6c164875881d73f5c7a485871fa903a6023887e81c33f140498fc6818b16f4a4588cd0756031206ec1e712790236046917e81ab0174034408b8102022a062c9e5015902be02680f68153032411480170151029e04182a2813b0dc462084c8810f00240268506807f1234762403d810e00f42dd803e8127109c04e408587f20272041c54f013902062aa809c80eb161480b400588aa0012035c45b000901862f1800480bb16ac002404d8b4e0012023c4e10009010e37d9076806f0184057402d81ba)) (q (ReplayFast.packedGroup 6 0x5c0e1812300262f3c00680211661005e0058016801b0004121834f0019005e01586490012000c06c8bc50002009401080158746002400180d9178a2e440098015173e0d0c3508a9f002e0062012c025001202bc80580ad13d6011c7d2402b804a0024005800301b2009c5e28b9f00020a8a012c3a30a8e002400180af023a02a45c88b9f0a9201ea006d3971a3e22243638e488013000c06c802500420e8c0088013001204840069397110e2224408883b221a2e4c019807b07462e4c07880d4803716f4a4540138026036400d401380fa002c009808f004700840898002802701fc0458001004201dc88688510ec607ac02c400b823a000a003c6b1000700c401e802301ea001c010801b005e0d0419e80b5007e071c02f80130006560c0168fa701b60004121802a8007008c00380f5007a006c010802f0062088c0e38013067a0d0402f803f01ba000c3c680da80070e8c01f80f50046001c01e801b004200bc01881c700260374459833d0682017c1aa801f068a002c00180c92b9203cc17d803503c23d6a001c00b000e3ef401e833d0682026c05a80ab027e493c11b8cd7042213a433e81090005004e1d1833d0682008402f803f003e02f405a80bb01f6002c01688b30096005c59080130b7200e2025c3a300ae572404f83bb1fc900f603d80ef0bf203d40118021003600fc05e80e300960464005803d16420314260404b90ba02ec03b403d800e002c01e802dab0600b201ec0210036038c05e802f0bf2008c00380390b72004c0208017098100e61d180f90302007c1118ff11dfa165c476809100ba0c1a016c3a3046200844f280ed072e01241f2400781ea001c01f82c70682008400d80ef020a00c401780e301fe3eea003c0ef020a04041d1803f005a18c400f802100360eec003828d052600bc05e82b3012a26b401a8fe50182541201ac0e30452250a003c2790042006c07e80071a560a44500806501a63ae460989f503623f04065400787460424086810300460294050912b26be043c003805505620464316800107d63ff2016c97d01f100ae7d58a712a4100969a1807c8047006c067401da1be543c04540198746006200dc03d008a048c260401386363fba008c11300020462006cb1d00ed00161a0801c800300840068005273a008c00286890d1619243408011000200dc7808c49018900061d180c50daa010434084af023a1924015802d00362a340008445110600d400983eb073219da009c05b09521af4009805112c610340d580d7004900b602084af006e047445995c9005900ae02084af006e096401580b3005b00040664011806e0e8c397802f0c92008c8b7811d0de6570c6268731012e0042011c021000a1a0c97c800c80373d9c3278f78801b1924004800d006e45ba006c0050d06006c0068009000a00dc08e801f0de60264042806d2006007c036802100e601d403180330d55003600480050d06192483f801b22de003200dc02100e1003683f80990012021401c9003010616d400280af0dae02b42838063001a03a42d64009817a0312002c009000a1a0c0468681023a01fc17e86490e5e022c08f801b00ce563c12c802f00463e5200dc11d05fa192413c8227046a1ff2004c0050d060cec1a782fd0c921cbc077803103864bec034800900ba1534506893f0b7a00bc7c94009a0fe00c40e1811d008a01a4013805d01f205540168b3c800b0014121803e800b0d0400d82e905fa0014004801f001e005404c400f8066185403686ca8013006c002861505d21bcc324907f01320214329884b10a221943b184cd09ae0c24026851301ee00e480140058036185417486830de61cbc00283510236009c25780092bc220f4025801f01861b5c007404b8c920392007c0a30b6a14141d590b88013026426b84cf003e028c0438009001e012c80185131e75012e28e85111e7d001637983050fbe1f8c3b188651092223c266865307de012c04c90f10a3a135c2678511000a007c79f800f010d012e05f85b9079d00a6013809880371a0c1a080f9023a0cf402940038096000a00bc303000500560758002801f0544001400d82c6000a005c00302e202e2003c0a70c4e17ca002c0b1014654da001c10700060104003800d002a0014001800b002e49d40ac815302ba04740d093631b0a516a003c00d002a0014001800b002e01cc01c8007023a036400786bb12320dfc542803314d5003e001800b001a0364039800524ea05640a9815d002a001c95681a101ce1af490f915b08f20342003c533000d0036001800b0006010405b802900e6003c00d800d02163f32068c10b01c102de00a8017000900a6002815d0005001e20e841f005203440a54005802a000c0208005022a0114260800713ee047413c83a300d20f8c52b8ed3016e067c4408ef8816f3b4c4408175016e3be2003c115000a0114260811d024a049c11a88b300d2516c02e8003023a044416e91b708da54240038193032e05d2093c115000a01149b18125a32a096a070c0e11da103f60849270804b1ab43b3802481ef413493780f681c7008ca08807c8193038c07e8c16813b036486f4097819200cc06e406f803e00cc0378096803b0cf402f4011803a0042007c01d001d003600e809c8003003400040e5803a0392091c8ef0001015600e805481c7007407140f3803a) (q (ReplayFast.packedGroup 4 0xe8c049800f003e15240144003800a00240068001001601d412186490006003c02080d901aa12e401380610a9a024c49f85bd1f45003e1d1801f0006036406a806100620114049806f0102006a006c341000d002600080070006047471540058002002c56140018746007c003800100420012000c007001e010400080090c2a227c12184cf001a18e441e8341013202a4095400d913e133c26984d5048608a437d82e90c2a0ef4278939f14fe2ab43e9805b0f761f7c4258267008627241848779221a2a5406f87930376083424480888003001c000800d0452227c886801109e22ab4425400d801e18540038003004e0034267803a801b009c00086fb05d221940068887013212e49be806a801f001c0078037007500465a2884b2219003e00382e9001d0036000884129e9002604e8002800f000c003800d018e285c1d18007142a002408e8a1d006601b482c880f202a036486f86f501aa00749bb400d80060e8c0038a150012070c04080d921be047450e803300360352004c0070006036486f8049143e000425c83a3000e000c06c90df004e285c50a80790385001e0048007001a002c0248bbe801b000c0038009023a2efc05c80a701b22f140108117002200540e14007802e070c09180090026001c08e8bc5001a00845964007800e) (ReplayFast.packedGroup 0 0x70682008c0008007067a013a000c021001a000c00580010062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32548 : (runProg 6 (evenMask 217) (s32548,get4 s32548 0) p32548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32548 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,Z7827,(R u1 Z5 1)⟩,⟨Z811,(R Z5065 u84 84),Z811,Z811⟩,⟨Z1788,Z5445,Z1788,Z1788⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6074,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,(R Z5173 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5537 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6506,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R Z4290 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5284,Z1358,Z1358⟩,⟨Z2177,Z5616,Z2177,Z2177⟩,⟨(R u121 Z3046 121),Z7031,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4409 u93 93),Z599,Z599⟩,⟨Z1649,(R Z5367 u90 90),Z1649,Z1649⟩,⟨(R u76 Z2288 76),Z5765,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3385,(R (R Z7564 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R (R Z5085 u84 84) u90 90),Z859,Z859⟩,⟨Z1817,Z5471,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6166,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4150 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1143 7),(R Z5203 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2057 104),(R Z5556 u93 93),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u117 Z2862 117),Z6642,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4315 u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1391,(R Z5315 u90 90),Z1391,Z1391⟩,⟨Z2209,Z5637,Z2209,Z2209⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7217 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4464,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1700 65),(R Z5385 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2345 u125 125),Z5800,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,(R (R Z7621 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,(R (R Z5108 u84 84) u93 93),Z922,Z922⟩,⟨Z1859,Z5493,Z1859,Z1859⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6286 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z4230,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,(R Z5228 u93 93),Z1189,Z1189⟩,⟨(R u104 Z2077 104),(R Z5575 u93 93),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2940 57),Z6809,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4362,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5332 u90 90) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2239,Z5674,Z2239,Z2239⟩,⟨Z3257,(R (R Z7290 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z733 71),Z4585,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1736,(R Z5405 u90 90),Z1736,Z1736⟩,⟨Z2407,Z5840,Z2407,Z2407⟩,⟨Z3515,Z7727,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3831,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨Z1931,(R Z5520 u93 93),Z1931,Z1931⟩,⟨Z2659,(R (R Z6394 u52 52) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),(R Z4268 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),Z5252,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2121 121),Z5597,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6861 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4385 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1588,(R Z5350 u90 90),Z1588,Z1588⟩,⟨Z2269,Z5710,Z2269,Z2269⟩,⟨Z3337,(R (R Z7484 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z783 u12 12),Z4667,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1758,(R Z5425 u93 93),Z1758,Z1758⟩,⟨Z2439,Z5982,Z2439,Z2439⟩,⟨Z3575,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R (R Z7849 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5072 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1792,Z5452,Z1792,Z1792⟩,⟨(R u104 Z2489 104),Z6106,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5182 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5542 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,(R Z6542 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),(R Z4295 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z5292,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2186,Z5622,Z2186,Z2186⟩,⟨(R u121 Z3056 121),Z7050,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4416 u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5372 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5773,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R (R Z7586 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z879,(R Z5089 u84 84),Z879,Z879⟩,⟨Z1827,Z5475,Z1827,Z1827⟩,⟨(R u121 Z2547 121),Z6182,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,(R Z4166 u84 84),Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5208 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2062 104),(R Z5560 u93 93),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2866 117),(R (R Z6702 u52 52) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z484 78),Z4329,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1427,(R Z5319 u90 90),Z1427,Z1427⟩,⟨Z2216,Z5651,Z2216,Z2216⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7225 u52 52) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4484,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1706,(R Z5390 u90 90),Z1706,Z1706⟩,⟨(R u126 Z2382 126),Z5806,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,Z7631,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R (R Z5114 u84 84) u93 93),Z941,Z941⟩,⟨Z1893,Z5502,Z1893,Z1893⟩,⟨Z2613,(R Z6310 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),(R Z4255 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1201,(R Z5233 u93 93),Z1201,Z1201⟩,⟨(R u104 Z2081 104),(R Z5580 u93 93),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2947 57),(R (R Z6816 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z535,(R Z4371 u93 93),Z535,Z535⟩,⟨Z1554,(R (R Z5337 u90 90) u93 93),Z1554,Z1554⟩,⟨Z2243,Z5680,Z2243,Z2243⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7355 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4602,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R Z5410 u90 90),Z1743,Z1743⟩,⟨Z2413,Z5846,Z2413,Z2413⟩,⟨Z3524,(R Z7737 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5151 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5524 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z2663 u116 116),Z6418,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4274 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5263,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5601,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R (R Z6879 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z587 76),(R Z4390 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1600 u93 93),(R Z5354 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2274,Z5723,Z2274,Z2274⟩,⟨Z3352,(R (R Z7510 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z788 78),Z4700,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1762,(R Z5430 u93 93),Z1762,Z1762⟩,⟨Z2444,Z5998,Z2444,Z2444⟩,⟨Z3610,Z7779,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z5076 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5457,Z1797,Z1797⟩,⟨(R Z2503 u128 128),Z6122,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3911 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5195 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5546 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u117 Z2853 117),Z6586,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z440,(R Z4306 u90 90),Z440,Z440⟩,⟨Z1373,Z5297,Z1373,Z1373⟩,⟨Z2191,Z5626,Z2191,Z2191⟩,⟨(R u121 Z3060 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4422,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1666 1),(R Z5376 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2323,Z5782,Z2323,Z2323⟩,⟨Z3424,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5097 u84 84),Z909,Z909⟩,⟨(R u104 Z1845 104),Z5480,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2560,Z6218,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),(R Z4182 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5219,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2069 104),(R Z5565 u93 93),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2878,Z6757,Z2878,Z2878⟩⟩,⟨⟨(R Z514 u12 12),Z4338,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 Z1450 30),(R Z5324 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2223,Z5664,Z2223,Z2223⟩,⟨Z3231,Z7258,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z713 7),Z4510,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R Z5395 u90 90),Z1720,Z1720⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5816,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3500,(R Z7648 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z5120 u84 84),Z958,Z958⟩,⟨(R u117 Z1900 117),(R Z5511 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2635 u52 52),Z6334,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4259 u90 90) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1207,Z5241,Z1207,Z1207⟩,⟨(R u57 Z2089 57),Z5587,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),(R Z6839 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4375 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1566,(R Z5341 u90 90),Z1566,Z1566⟩,⟨Z2248,Z5688,Z2248,Z2248⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),Z4618,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R Z5417 u90 90),Z1750,Z1750⟩,⟨Z2430,Z5867,Z2430,Z2430⟩,⟨Z3550,(R Z7745 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3859,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u117 Z1053 117),(R Z5158 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R Z5529 u93 93),Z1955,Z1955⟩,⟨(R u117 Z2758 117),Z6438,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4279 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1276 121),Z5270,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z5607,Z2145,Z2145⟩,⟨(R u57 Z3022 57),(R (R Z6969 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4394 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1604,(R Z5358 u90 90),Z1604,Z1604⟩,⟨(R u76 Z2278 76),Z5744,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3359,(R Z7523 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u78 (R u76 Z796 76) 78),Z4730,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1767,Z5434,Z1767,Z1767⟩,⟨Z2450,Z6018,Z2450,Z2450⟩,⟨Z3633,(R (R Z7794 u52 52) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z5080 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z5465,Z1813,Z1813⟩,⟨(R u57 Z2516 57),Z6142,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4126 u84 84) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5199 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z5551 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z6618,Z2857,Z2857⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4310 u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1381,Z5311,Z1381,Z1381⟩,⟨Z2198,Z5631,Z2198,Z2198⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7156 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4440,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),(R Z5381 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2336,Z5791,Z2336,Z2336⟩,⟨Z3430,(R (R Z7610 u52 52) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R (R Z5104 u84 84) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1851 104),Z5485,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6242,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4191 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5224 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2073 104),(R Z5570 u93 93),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z6791 u52 52) u116 116),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4348,Z519,Z519⟩,⟨(R Z1473 u61 61),(R (R Z5328 u90 90) u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2233,Z5670,Z2233,Z2233⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7270 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4558,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1727,(R Z5400 u90 90),Z1727,Z1727⟩,⟨Z2401,Z5823,Z2401,Z2401⟩,⟨Z3506,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨(R Z967 u84 84),(R Z5128 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1911 117),(R Z5515 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2655,Z6366,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),(R Z4263 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5247,Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z5591,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),(R Z6844 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4380 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1578,(R Z5345 u90 90),Z1578,Z1578⟩,⟨Z2256,Z5700,Z2256,Z2256⟩,⟨Z3326,(R (R Z7459 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z768,Z4642,Z768,Z768⟩,⟨Z1754,(R Z5421 u93 93),Z1754,Z1754⟩,⟨Z2434,Z5962,Z2434,Z2434⟩,⟨Z3569,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3863,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1076,(R Z5165 u84 84),Z1076,Z1076⟩,⟨(R u104 Z1963 104),(R Z5533 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6478,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4284 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),Z5275,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5611,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z6993 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4399 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u30 Z1620 30),(R Z5363 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u76 Z2284 76),Z5759,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3376,(R (R Z7550 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z800 78),(R Z5060 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1773,Z5438,Z1773,Z1773⟩,⟨Z2454,Z6046,Z2454,Z2454⟩,⟨Z3647,(R (R Z7813 u52 52) u116 116),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,(R (R Z7828 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5066 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z5446,Z1789,Z1789⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6086,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1103,(R Z5176 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5539 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z6518,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),(R Z4291 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),Z5285,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2180,Z5617,Z2180,Z2180⟩,⟨(R u121 Z3047 121),(R (R Z7032 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4413 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1653 u94 94),(R Z5368 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2289,Z5768,Z2289,Z2289⟩,⟨Z3386,(R (R Z7566 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R (R Z5086 u84 84) u90 90),Z864,Z864⟩,⟨Z1818,Z5472,Z1818,Z1818⟩,⟨(R u121 Z2541 121),Z6170,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4154 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1145 7),(R Z5205 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2058 104),(R Z5557 u93 93),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2863 117),(R (R Z6646 u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z4316 u93 93),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1392,(R Z5316 u90 90),Z1392,Z1392⟩,⟨Z2210,Z5642,Z2210,Z2210⟩,⟨(R (R Z3119 u116 116) u128 128),Z7220,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4466,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5387 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2346 u125 125),Z5801,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,Z7627,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R (R Z5109 u84 84) u93 93),Z926,Z926⟩,⟨(R u104 Z1862 104),Z5498,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6294,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z4233,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1195,(R Z5229 u93 93),Z1195,Z1195⟩,⟨(R u104 Z2078 104),(R Z5576 u93 93),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2941 57),Z6811,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4364,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5333 u90 90) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2240,Z5675,Z2240,Z2240⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7330 u52 52) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4590,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,(R Z5406 u90 90),Z1739,Z1739⟩,⟨Z2408,Z5841,Z2408,Z2408⟩,⟨Z3517,(R (R Z7728 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R Z5148 u84 84),Z976,Z976⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5521 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2660 u116 116),Z6402,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4271 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),Z5256,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2123 121),Z5598,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6866,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4386 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1589,(R Z5351 u90 90),Z1589,Z1589⟩,⟨Z2270,Z5715,Z2270,Z2270⟩,⟨Z3339,Z7494,Z3339,Z3339⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),Z4670,(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨Z1759,(R Z5426 u93 93),Z1759,Z1759⟩,⟨Z2440,Z5986,Z2440,Z2440⟩,⟨Z3577,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R (R Z7851 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R (R Z5073 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1793,Z5453,Z1793,Z1793⟩,⟨(R u104 Z2491 104),Z6110,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5186 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5543 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2843,(R Z6554 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z430 65),(R Z4296 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),Z5293,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2187,Z5623,Z2187,Z2187⟩,⟨(R u121 Z3057 121),(R (R Z7093 u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4417 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5373 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5777,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,(R Z7590 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z5092 u84 84),Z882,Z882⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨(R u121 Z2548 121),(R Z6194 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4168 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1158 71),Z5209,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2064 104),(R Z5561 u93 93),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2868,(R (R Z6710 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨Z493,Z4330,Z493,Z493⟩,⟨(R u76 Z1430 76),(R Z5320 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2217,Z5652,Z2217,Z2217⟩,⟨(R u126 Z3205 126),(R Z7250 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,Z4486,Z705,Z705⟩,⟨Z1712,(R Z5391 u90 90),Z1712,Z1712⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5808,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3477,(R (R Z7632 u52 52) u116 116),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,(R Z5116 u84 84),Z942,Z942⟩,⟨(R Z1894 u53 53),Z5508,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2625,Z6314,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z328 71),(R Z4256 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5234 u93 93),Z1203,Z1203⟩,⟨(R u104 Z2082 104),(R Z5584 u93 93),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6817,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,(R Z4372 u93 93),Z545,Z545⟩,⟨Z1557,(R (R Z5338 u90 90) u93 93),Z1557,Z1557⟩,⟨Z2244,Z5682,Z2244,Z2244⟩,⟨(R Z3263 u125 125),(R Z7358 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4610,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5411 u90 90),Z1744,Z1744⟩,⟨Z2427,Z5852,Z2427,Z2427⟩,⟨Z3545,(R Z7738 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨Z1023,(R Z5152 u84 84),Z1023,Z1023⟩,⟨(R u104 Z1951 104),(R Z5525 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2664 u116 116),Z6422,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4275 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5265,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z5602,Z2131,Z2131⟩,⟨(R u57 Z3019 57),(R (R Z6881 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4391 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1601 u93 93),(R Z5355 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u76 Z2275 76),Z5732,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3353,Z7514,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z790 76),Z4702,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1763,Z5431,Z1763,Z1763⟩,⟨Z2446,Z6002,Z2446,Z2446⟩,⟨Z3611,(R (R Z7780 u52 52) u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z5077 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨Z2507,(R Z6130 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3939,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5196 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5548 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u117 Z2854 117),(R (R Z6594 u52 52) u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z450,(R Z4307 u90 90),Z450,Z450⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨Z2193,Z5627,Z2193,Z2193⟩,⟨Z3069,(R (R Z7143 u52 52) u116 116),Z3069,Z3069⟩⟩,⟨⟨(R u78 Z682 78),Z4432,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u1 Z1672 1),(R Z5377 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2326,Z5788,Z2326,Z2326⟩,⟨Z3425,Z7602,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5101 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1846,Z5481,Z1846,Z1846⟩,⟨Z2570,Z6222,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z306 7),(R Z4184 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5221,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2070 104),(R Z5566 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6761,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4340,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 Z1453 30),(R Z5325 u90 90),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2224,Z5665,Z2224,Z2224⟩,⟨(R (R Z3232 u61 61) u64 64),Z7261,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4546,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R Z5396 u90 90),Z1723,Z1723⟩,⟨(R u126 Z2391 126),Z5817,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R Z5121 u84 84),Z961,Z961⟩,⟨(R u117 Z1903 117),(R Z5512 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2637 u52 52),Z6338,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4260 u90 90) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z5242,Z1210,Z1210⟩,⟨(R u57 Z2091 57),Z5588,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4376 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1569,(R Z5342 u90 90),Z1569,Z1569⟩,⟨Z2250,Z5691,Z2250,Z2250⟩,⟨Z3321,Z7420,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z751 71),Z4620,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R Z5418 u93 93),Z1751,Z1751⟩,⟨Z2431,Z5872,Z2431,Z2431⟩,⟨Z3563,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3860,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u117 Z1056 117),(R Z5159 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z5530 u93 93),Z1957,Z1957⟩,⟨(R u117 Z2761 117),(R (R Z6442 u52 52) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4281 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1277 121),Z5271,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z5608,Z2151,Z2151⟩,⟨(R u57 Z3029 57),(R (R Z6980 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4395 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1605 u93 93),(R Z5360 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u76 Z2281 76),Z5753,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R (R Z5057 u84 84) u90 90),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1768,Z5435,Z1768,Z1768⟩,⟨Z2451,(R (R Z6022 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3642,(R (R Z7796 u52 52) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z5081 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5466,Z1814,Z1814⟩,⟨(R u57 Z2521 57),Z6154,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z270,(R (R Z4128 u84 84) u90 90),Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z5200 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z5552 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2858,(R (R Z6622 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R Z464 u12 12),(R Z4311 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1384,Z5312,Z1384,Z1384⟩,⟨Z2200,Z5632,Z2200,Z2200⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7167,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4442,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1694 65),(R Z5382 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2339,Z5793,Z2339,Z2339⟩,⟨Z3441,Z7614,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5105 u84 84) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1853,Z5486,Z1853,Z1853⟩,⟨(R (R Z2585 u54 54) u58 58),Z6258,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4192 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5225 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2074 104),(R Z5571 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2914 104),Z6793,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z520 76),Z4350,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5329 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2236,Z5671,Z2236,Z2236⟩,⟨Z3254,(R (R Z7276 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z722 7),Z4562,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5401 u90 90),Z1729,Z1729⟩,⟨Z2402,Z5827,Z2402,Z2402⟩,⟨Z3509,(R (R Z7703 u52 52) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z5132 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5516 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2656,Z6370,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),(R Z4264 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5248,Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z5592,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6845 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4382 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1584,(R Z5346 u90 90),Z1584,Z1584⟩,⟨Z2259,Z5701,Z2259,Z2259⟩,⟨Z3328,(R (R Z7466 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z778,Z4646,Z778,Z778⟩,⟨Z1755,(R Z5422 u93 93),Z1755,Z1755⟩,⟨Z2435,Z5970,Z2435,Z2435⟩,⟨Z3570,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3864,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1077,(R Z5166 u84 84),Z1077,Z1077⟩,⟨(R u104 Z1965 104),(R Z5534 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6486 u52 52) u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4286 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5276,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5612,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4402 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1637,(R Z5364 u90 90),Z1637,Z1637⟩,⟨Z2285,Z5760,Z2285,Z2285⟩,⟨Z3378,(R (R Z7555 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z801 76),(R Z5062 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1779,Z5440,Z1779,Z1779⟩,⟨Z2461,Z6050,Z2461,Z2461⟩,⟨Z3649,(R (R Z7815 u52 52) u116 116),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R (R Z7830 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5067 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,Z5447,Z1790,Z1790⟩,⟨(R u104 Z2482 104),(R (R Z6094 u52 52) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5178 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5540 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,(R (R Z6526 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z424 65),(R Z4292 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5289,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2183,Z5618,Z2183,Z2183⟩,⟨(R u121 Z3048 121),(R (R Z7034 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4414 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5370 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2295,Z5769,Z2295,Z2295⟩,⟨Z3388,(R (R Z7576 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z875,(R (R Z5087 u84 84) u90 90),Z875,Z875⟩,⟨Z1820,Z5473,Z1820,Z1820⟩,⟨(R u121 Z2542 121),Z6174,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4158 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1146 7),(R Z5206 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2059 104),(R Z5558 u93 93),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2864 117),(R (R Z6666 u52 52) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4318,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1393,(R Z5317 u90 90),Z1393,Z1393⟩,⟨Z2212,Z5644,Z2212,Z2212⟩,⟨(R Z3120 u128 128),Z7223,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4474,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5388 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2377 126),Z5804,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,(R (R Z7628 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R (R Z5112 u84 84) u93 93),Z938,Z938⟩,⟨(R Z1868 u116 116),Z5500,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2611 u118 118),Z6298,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z4249,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R Z5230 u93 93),Z1197,Z1197⟩,⟨(R u104 Z2079 104),(R Z5578 u93 93),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2945 57),Z6814,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4366,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2241,Z5678,Z2241,Z2241⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7353 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4594,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R Z5407 u90 90),Z1740,Z1740⟩,⟨Z2409,Z5842,Z2409,Z2409⟩,⟨Z3519,(R Z7733 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R Z5149 u84 84),Z982,Z982⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5522 u93 93),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R Z2661 u116 116),(R Z6410 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4272 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),Z5257,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2125 121),Z5599,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6867 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4387 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1597,(R Z5352 u90 90),Z1597,Z1597⟩,⟨(R u76 Z2272 76),Z5718,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3341,Z7497,Z3341,Z3341⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z4676,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1760,(R Z5428 u93 93),Z1760,Z1760⟩,⟨Z2441,(R Z5990 u28 28),Z2441,Z2441⟩,⟨Z3579,(R (R Z7774 u52 52) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z833,(R (R (R Z5074 u84 84) u90 90) u93 93),Z833,Z833⟩,⟨Z1794,Z5454,Z1794,Z1794⟩,⟨(R u104 Z2495 104),Z6114,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5193 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5544 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2848 u53 53),(R Z6558 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4304 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5295,Z1369,Z1369⟩,⟨Z2188,Z5624,Z2188,Z2188⟩,⟨(R u121 Z3058 121),Z7100,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z638,(R Z4418 u93 93),Z638,Z638⟩,⟨Z1659,(R Z5374 u90 90),Z1659,Z1659⟩,⟨(R (R Z2319 u46 46) u61 61),Z5778,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,(R Z7593 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R Z5093 u84 84),Z885,Z885⟩,⟨(R (R Z1839 u40 40) u52 52),Z5478,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6202,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z296,(R Z4170 u84 84),Z296,Z296⟩,⟨(R u71 Z1161 71),Z5215,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2067 104),(R Z5563 u93 93),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2869,(R (R Z6729 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z509,Z4332,Z509,Z509⟩,⟨(R u76 Z1439 76),(R Z5321 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2220,Z5655,Z2220,Z2220⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z7254 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4494,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1714,(R Z5392 u90 90),Z1714,Z1714⟩,⟨(R u126 Z2386 126),Z5809,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,(R (R Z7641 u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z5117 u84 84),Z943,Z943⟩,⟨(R Z1897 u53 53),(R Z5509 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2629,Z6318,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4257 u90 90) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1205,Z5237,Z1205,Z1205⟩,⟨Z2083,(R Z5585 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6835,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4373 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1558,(R (R Z5339 u90 90) u93 93),Z1558,Z1558⟩,⟨Z2245,Z5685,Z2245,Z2245⟩,⟨Z3317,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z746 71),Z4612,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5415 u90 90),Z1746,Z1746⟩,⟨Z2428,Z5854,Z2428,Z2428⟩,⟨Z3546,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z157,Z3854,Z157,Z157⟩,⟨Z1044,(R Z5155 u84 84),Z1044,Z1044⟩,⟨(R u104 Z1952 104),(R Z5526 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2665,Z6426,Z2665,Z2665⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4276 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1248 57),Z5267,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨(R u57 Z3020 57),(R (R Z6883 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4392 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1602 u93 93),(R Z5356 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2276,Z5736,Z2276,Z2276⟩,⟨Z3355,Z7518,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z791 76),Z4704,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1764,Z5432,Z1764,Z1764⟩,⟨Z2448,Z6006,Z2448,Z2448⟩,⟨Z3613,Z7791,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5078 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5462,Z1805,Z1805⟩,⟨(R u57 Z2509 57),Z6134,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z3967,Z247,Z247⟩,⟨Z1129,(R Z5197 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5549 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2855 117),Z6602,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z460,(R Z4308 u90 90),Z460,Z460⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨Z2194,Z5629,Z2194,Z2194⟩,⟨Z3071,(R (R Z7150 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z683 78),Z4434,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1675 1),(R Z5379 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2332,Z5789,Z2332,Z2332⟩,⟨Z3427,(R (R Z7603 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5102 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,Z5482,Z1848,Z1848⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6226 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4186 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5222 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2071 104),(R Z5567 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6762 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4342,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u30 Z1455 30),(R Z5326 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2226,Z5666,Z2226,Z2226⟩,⟨(R (R Z3233 u61 61) u64 64),Z7262,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4554,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z5397 u90 90),Z1724,Z1724⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5818,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3503,(R (R Z7683 u52 52) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z5126 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1905 117),(R Z5513 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2638 u52 52),(R (R Z6342 u52 52) u116 116),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4261 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,Z5245,Z1212,Z1212⟩,⟨(R u57 Z2093 57),Z5589,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),(R Z6841 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4377 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1572,(R Z5343 u90 90),Z1572,Z1572⟩,⟨Z2253,Z5692,Z2253,Z2253⟩,⟨Z3323,(R (R Z7421 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z754,Z4624,Z754,Z754⟩,⟨Z1752,(R Z5419 u93 93),Z1752,Z1752⟩,⟨Z2432,Z5954,Z2432,Z2432⟩,⟨Z3564,(R Z7748 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨(R u117 Z1062 117),(R Z5160 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,(R Z5531 u93 93),Z1959,Z1959⟩,⟨(R u117 Z2764 117),(R Z6454 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z387,(R Z4282 u90 90),Z387,Z387⟩,⟨(R (R Z1282 u90 90) u93 93),Z5272,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5609,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6984,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4396 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1606,(R Z5361 u90 90),Z1606,Z1606⟩,⟨Z2282,Z5754,Z2282,Z2282⟩,⟨Z3373,(R (R Z7537 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z798 78),(R Z5058 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1770,Z5436,Z1770,Z1770⟩,⟨Z2452,Z6026,Z2452,Z2452⟩,⟨Z3644,Z7799,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z5082 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5467,Z1815,Z1815⟩,⟨(R u57 Z2522 57),Z6158,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4134 u84 84) u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5201 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z5553 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2859,Z6626,Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4312 u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1388,(R (R Z5313 u90 90) u93 93),Z1388,Z1388⟩,⟨Z2204,Z5633,Z2204,Z2204⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7200 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4444,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1695 65),(R Z5383 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2342 u125 125),Z5794,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3443,Z7615,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5106 u84 84) u93 93),Z917,Z917⟩,⟨(R u104 Z1855 104),Z5488,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6262,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4199 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5226 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2075 104),(R Z5572 u93 93),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6802,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4352,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5330 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2237,Z5672,Z2237,Z2237⟩,⟨Z3255,Z7287,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z723 7),Z4570,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,(R Z5402 u90 90),Z1732,Z1732⟩,⟨Z2404,Z5829,Z2404,Z2404⟩,⟨Z3510,Z7706,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z5133 u84 84),Z969,Z969⟩,⟨Z1919,(R Z5518 u93 93),Z1919,Z1919⟩,⟨Z2657,Z6374,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),(R Z4266 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z5250,Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z5593,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4383 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1585,(R Z5347 u90 90),Z1585,Z1585⟩,⟨(R Z2264 u12 12),Z5707,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3333,(R (R Z7472 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4654,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1756,(R Z5423 u93 93),Z1756,Z1756⟩,⟨Z2437,Z5974,Z2437,Z2437⟩,⟨Z3572,(R Z7763 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3866,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1079,(R Z5170 u84 84),Z1079,Z1079⟩,⟨(R Z1975 u118 118),(R Z5535 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6498,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5278,Z1341,Z1341⟩,⟨Z2164,Z5614,Z2164,Z2164⟩,⟨(R u57 Z3034 57),(R (R Z7014 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4403 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1638,(R Z5365 u90 90),Z1638,Z1638⟩,⟨(R u76 Z2286 76),Z5762,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3382,Z7561,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z803 76),(R Z5063 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1782,Z5441,Z1782,Z1782⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6058,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3651,(R (R Z7817 u52 52) u116 116),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R (R Z7838 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5071 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5449,Z1791,Z1791⟩,⟨(R u104 Z2485 104),Z6102,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5181 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z5541 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2833,(R Z6534 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z427 65),(R Z4294 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z5290,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2185,Z5619,Z2185,Z2185⟩,⟨(R u121 Z3055 121),(R (R Z7036 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4415 u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5371 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3390,Z7584,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R (R Z5088 u84 84) u93 93),Z877,Z877⟩,⟨Z1822,Z5474,Z1822,Z1822⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6178,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4162 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1148 7),(R Z5207 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2061 104),(R Z5559 u93 93),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2865 117),(R (R Z6694 u52 52) u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z481 76),Z4322,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5318 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2213,Z5646,Z2213,Z2213⟩,⟨(R Z3121 u116 116),Z7224,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4478,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5389 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2380 126),Z5805,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R (R Z7630 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R (R Z5113 u84 84) u93 93),Z940,Z940⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨(R (R Z2612 u116 116) u118 118),Z6302,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4254 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1200,(R Z5232 u93 93),Z1200,Z1200⟩,⟨(R u104 Z2080 104),(R Z5579 u93 93),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2946 57),Z6815,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z531,(R Z4370 u93 93),Z531,Z531⟩,⟨Z1553,(R (R Z5335 u90 90) u93 93),Z1553,Z1553⟩,⟨Z2242,Z5679,Z2242,Z2242⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7354 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4598,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R Z5409 u90 90),Z1741,Z1741⟩,⟨Z2411,Z5844,Z2411,Z2411⟩,⟨Z3521,(R Z7734 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5150 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5523 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2662 u116 116),Z6414,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4273 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1235,Z5258,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5600,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6878,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4389 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1598,(R Z5353 u90 90),Z1598,Z1598⟩,⟨Z2273,Z5719,Z2273,Z2273⟩,⟨Z3351,(R (R Z7499 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z787 78),Z4686,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1761,(R Z5429 u93 93),Z1761,Z1761⟩,⟨Z2443,Z5994,Z2443,Z2443⟩,⟨Z3591,Z7778,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5075 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z5456,Z1796,Z1796⟩,⟨(R u104 Z2498 104),Z6118,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5194 u90 90) u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5545 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u117 Z2852 117),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z436,(R Z4305 u90 90),Z436,Z436⟩,⟨Z1372,Z5296,Z1372,Z1372⟩,⟨Z2189,Z5625,Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R (R Z7105 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4419 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5375 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5780,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨Z897,(R Z5096 u84 84),Z897,Z897⟩,⟨(R (R Z1843 u40 40) u52 52),Z5479,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6206,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4180 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5216,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2068 104),(R Z5564 u93 93),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2876,(R (R Z6746 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5322 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2222,Z5663,Z2222,Z2222⟩,⟨Z3211,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z710 7),Z4506,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,(R Z5394 u90 90),Z1717,Z1717⟩,⟨(R u126 Z2388 126),Z5810,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z7643 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,(R Z5119 u84 84),Z954,Z954⟩,⟨Z1899,(R Z5510 u93 93),Z1899,Z1899⟩,⟨Z2632,Z6322,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4258 u90 90) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1206,Z5240,Z1206,Z1206⟩,⟨(R u57 Z2086 57),(R Z5586 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),(R (R Z6837 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4374 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1560,(R Z5340 u90 90),Z1560,Z1560⟩,⟨Z2247,Z5687,Z2247,Z2247⟩,⟨Z3318,(R (R Z7409 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z748 71),Z4614,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,(R Z5416 u90 90),Z1749,Z1749⟩,⟨Z2429,Z5861,Z2429,Z2429⟩,⟨Z3547,(R Z7742 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z160,Z160⟩,⟨(R Z1046 u53 53),(R Z5157 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 Z1954 104),(R Z5527 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2757 117),Z6434,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4278 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),Z5268,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,Z5606,Z2140,Z2140⟩,⟨(R u57 Z3021 57),(R (R Z6957 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4393 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1603 u93 93),(R Z5357 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u76 Z2277 76),Z5741,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3357,(R (R Z7520 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z4706,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨Z2449,Z6014,Z2449,Z2449⟩,⟨Z3620,(R (R Z7792 u52 52) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z5079 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z5463,Z1808,Z1808⟩,⟨(R u57 Z2515 57),Z6138,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4124 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1132 7),(R Z5198 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z5550 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2856,Z6614,Z2856,Z2856⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4309 u90 90),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1378,Z5304,Z1378,Z1378⟩,⟨Z2196,Z5630,Z2196,Z2196⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7155,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4438,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),(R Z5380 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2334,Z5790,Z2334,Z2334⟩,⟨Z3428,Z7609,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5103 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1849 104),Z5483,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6234,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4190 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5223 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2072 104),(R Z5569 u93 93),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6769 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4344,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,(R (R Z5327 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2230,Z5667,Z2230,Z2230⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7263 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4555,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z5398 u90 90),Z1726,Z1726⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5820,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3505,(R Z7693 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z5127 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1909 117),(R Z5514 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2652,(R Z6362 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),(R Z4262 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z5246,Z1217,Z1217⟩,⟨(R u57 Z2095 57),Z5590,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z6842 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4379 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1577,(R Z5344 u90 90),Z1577,Z1577⟩,⟨Z2254,Z5696,Z2254,Z2254⟩,⟨Z3324,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z758,Z4630,Z758,Z758⟩,⟨Z1753,(R Z5420 u93 93),Z1753,Z1753⟩,⟨Z2433,Z5958,Z2433,Z2433⟩,⟨Z3568,(R Z7751 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3862,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1070 u93 93),(R Z5163 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1961 104),(R Z5532 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6462,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4283 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1294 30),Z5274,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5610,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R (R Z6990 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4397 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1614,(R Z5362 u90 90),Z1614,Z1614⟩,⟨(R u76 Z2283 76),Z5755,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3375,(R (R Z7544 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5059 u84 84) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1771,Z5437,Z1771,Z1771⟩,⟨Z2453,Z6030,Z2453,Z2453⟩,⟨Z3645,(R (R Z7801 u52 52) u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R Z5083 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z5468,Z1816,Z1816⟩,⟨(R u121 Z2535 121),(R (R Z6162 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4142 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1141 7),(R Z5202 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z5554 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2860,Z6638,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z470 76),(R Z4314 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1390,(R Z5314 u90 90),Z1390,Z1390⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨Z3107,(R (R Z7213 u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u78 Z696 78),Z4450,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1698 65),(R Z5384 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2344 u125 125),Z5796,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,(R (R Z7616 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z919,(R (R Z5107 u84 84) u93 93),Z919,Z919⟩,⟨(R u104 Z1857 104),Z5492,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2596,Z6278,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),(R Z4200 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5227 u93 93),Z1182,Z1182⟩,⟨(R u104 Z2076 104),(R Z5574 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2939 57),(R (R Z6804 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4360,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5331 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2238,Z5673,Z2238,Z2238⟩,⟨Z3256,(R (R Z7288 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z725 7),Z4582,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R Z5403 u90 90),Z1734,Z1734⟩,⟨Z2406,Z5837,Z2406,Z2406⟩,⟨Z3512,(R (R Z7716 u52 52) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5138 u84 84),Z971,Z971⟩,⟨Z1924,(R Z5519 u93 93),Z1924,Z1924⟩,⟨Z2658,Z6386,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),(R Z4267 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,Z5251,Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z5596,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4384 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1586,(R Z5349 u90 90),Z1586,Z1586⟩,⟨(R Z2266 u12 12),Z5708,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3335,Z7483,Z3335,Z3335⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4666,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1757,(R Z5424 u93 93),Z1757,Z1757⟩,⟨Z2438,Z5978,Z2438,Z2438⟩,⟨Z3574,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3868,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1082,(R Z5172 u84 84),Z1082,Z1082⟩,⟨Z1977,(R Z5536 u93 93),Z1977,Z1977⟩,⟨(R (R u117 Z2771 117) u125 125),Z6502,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4289 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,Z5279,Z1353,Z1353⟩,⟨Z2173,Z5615,Z2173,Z2173⟩,⟨(R u121 Z3045 121),(R (R Z7020 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4404 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1640,(R Z5366 u90 90),Z1640,Z1640⟩,⟨(R u76 Z2287 76),Z5763,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3384,(R (R Z7562 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z804,(R Z5064 u84 84),Z804,Z804⟩,⟨Z1787,Z5444,Z1787,Z1787⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6062 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3653,(R (R Z7821 u52 52) u116 116),Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32548 ok32548)
