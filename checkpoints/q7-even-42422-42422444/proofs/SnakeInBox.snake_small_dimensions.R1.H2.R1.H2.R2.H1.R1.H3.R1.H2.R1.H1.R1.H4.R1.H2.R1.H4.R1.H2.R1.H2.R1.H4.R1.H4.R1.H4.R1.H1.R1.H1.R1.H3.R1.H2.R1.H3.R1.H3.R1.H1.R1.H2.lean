import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s27805 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 126452897759334) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118384) (lf 1026926275271098432) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025113761) (lf 6272613645666841002010) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 221195) (lf 810742494416699403) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 7822257251347178405932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7896134315035445444742) (lf 9150612001129799385178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181459499) (lf 891817192172601406) (lf 7181459499) (lf 7181459499))) (node (node (lf 12013723795) (lf 918834384642424843) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 7822284277342989189172) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 134704134553680) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 1269787) (lf 1117002668079775816) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8486466144289054965814) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248672326) (lf 6494019602851450667020) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293467))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 7084369463003828371480) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 8412724213885960978504) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 891813892027105312) (lf 15369789635) (lf 15369789635))) (node (node (lf 13758472325) (lf 981879286095626284) (lf 13758472325) (lf 13758472325)) (node (lf 3288703013) (lf 7896107278036934131756) (lf 3288703013) (lf 3288703013)) (node (lf 12101532530700077023300) (lf 1103490769484300296) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911055) (lf 107764890763326) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295441557) (lf 900822184887795723) (lf 14295441557) (lf 14295441557)) (node (lf 12282388643) (lf 8265060178308352278580) (lf 12282388643) (lf 12282388643)) (node (lf 12396576851988690042896) (lf 16443375696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16040845503)) (node (node (lf 14832328845) (lf 1117004865827602443) (lf 14832328845) (lf 14832328845)) (node (lf 105015911211163) (lf 7822320309438543102010) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 7305793435686459179020) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 954846691000483864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1008918473831350348) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 891813892429758502) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 837768495797583924) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 8486457131592242069548) (lf 4228259887) (lf 4228259887)) (node (lf 120410416455883) (lf 1103472078591655956) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 14899019870) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546408279848181766) (lf 102263910383674) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 1026919678201331764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 720650714149552136) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 4228128799) (lf 1008923973335646294) (lf 4228128799) (lf 4228128799)) (node (lf 1548461) (lf 8486511182484352008250) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 9932963860) (lf 1843421) (lf 1843421)) (lf 3522875))) (node (node (node (lf 1368199) (lf 864774700399067160) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 8412526040109193527340) (lf 11879637129) (lf 11879637129)) (node (lf 56629748359235) (lf 9150611997831264501844) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 909828291207708714) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879587985) (lf 1026919680415924276) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 1035922479409578028) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301381) (lf 1103490771363348516) (lf 121510062301381) (lf 121510062301381)) (lf 8121147495)) (node (node (lf 1261025489527685128) (lf 1035933476472012864) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 100617327796375) (lf 8412616117599299239990) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 114358336749576) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 12953329817) (lf 1026943869671735392) (lf 12953329817) (lf 12953329817)) (node (lf 12819292335) (lf 8412634137495366893632) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1071957876451164182) (lf 15101321431) (lf 15101321431)) (lf 3457353)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1117019160754192486) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 8043699260418551283784) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 828755800259641370) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1269899) (lf 837764098019508268) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8486340038001930223660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489704943750) (lf 9150612004428334268512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355938164155175485482) (lf 1071961177267748926) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 46732801122323) (lf 963870384875814966) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 8412580087702768582708) (lf 1466419) (lf 1466419)) (node (lf 14966989007) (lf 1103490773108179006) (lf 14966989007) (lf 14966989007)) (lf 25233924200)) (node (node (lf 10404368998033136959498) (lf 981896874993221643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622809) (lf 9150566945342316298294) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 7453250294686092181516) (lf 122609976631495) (lf 122609976631495)) (lf 3178789))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 7379562404179991855128) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021443) (lf 1117002666804592712) (lf 55531042021443) (lf 55531042021443)) (node (lf 1035953273856082082) (lf 107762877497376) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1187979) (lf 1026915282100977708) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 9150485875051465343020) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 134699302060040) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040730801) (lf 114362363281476) (lf 16040730801) (lf 16040730801))) (node (node (lf 12147925125) (lf 954865381221548043) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 8412670159695316156468) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101206735) (lf 134706147213416) (lf 15101206735) (lf 15101206735)) (lf 15973728446)) (node (node (lf 12684894349) (lf 981901276059746388) (lf 12684894349) (lf 12684894349)) (node (lf 855787295844155546) (lf 8265060181606887161914) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 111060070252556) (lf 122610245001371) (lf 122610245001371)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 83571943604235) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 8486529178191163850776) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 9150611993433217990732) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788124324) (lf 104464745218086) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 3288473609) (lf 864790088797028363) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 963864885371519020) (lf 7449468967) (lf 7449468967)) (node (lf 981897982156300426) (lf 16442884116) (lf 981897982156300426) (lf 981897982156300426)) (lf 2023651)) (node (node (lf 118209782161559) (lf 900825487650652224) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 7527109351664846848054) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586579) (lf 6494019600652427411464) (lf 6107586579) (lf 6107586579)) (lf 3260681)) (node (node (lf 4228112407) (lf 117657073172566) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211759) (lf 1026922976736215098) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 87970996813846) (lf 1826911) (lf 1826911)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 954846689523597323) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 6863008545114027376684) (lf 12416491657) (lf 12416491657)) (node (lf 56630687883331) (lf 981902373625217110) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 107763548586026) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1543675923) (lf 98963160465419) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430800) (lf 7527091336166825705524) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 936861435992506508) (lf 1103490771497566246) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986798647)) (node (node (lf 101715094462613) (lf 1116998270033264704) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 7896125297933001785398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186922681532436) (lf 8781650052977196253192) (lf 186922681532436) (lf 186922681532436)) (lf 3162391)) (node (node (lf 15101075617) (lf 1117015861950873696) (lf 15101075617) (lf 15101075617)) (node (lf 175926223028272) (lf 8265096213702441074752) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 7305793441184017317910) (lf 14967070927) (lf 14967070927)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 7379472332187444281368) (lf 29140078338083) (lf 29140078338083)) (node (lf 6644359235) (lf 8412670170690432434248) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 8781415875692177211418) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887652990688889487364) (lf 918828887084204039) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837765199679471754) (lf 7822284272944942678060) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 40136939708425) (lf 1117018059967381604) (lf 40136939708425) (lf 40136939708425)) (node (lf 827469) (lf 108864000032838) (lf 827469) (lf 827469))) (node (node (lf 10182981044251920580612) (lf 1035927978913873974) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959873587) (lf 7527172400960118521908) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 1103496271069052996) (lf 16040714443) (lf 16040714443)) (lf 136905708437688)) (node (node (lf 120409073868947) (lf 1026932874287022156) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 8486529194683838267446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999917328870719638) (lf 7010555458514021908492) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 864774698452910104) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 9150539935839179931724) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264549) (lf 93469494558756) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433739) (lf 1035922481624170540) (lf 1433739) (lf 1433739)) (node (lf 846773498580123812) (lf 8265060173910305767468) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 936859236700815496) (lf 1103475376589717516) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973613744) (lf 111063962566726) (lf 15973613744) (lf 15973613744))) (node (node (lf 1237015) (lf 981886982408585274) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 8412679166894570913844) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085556881) (lf 81372987424776) (lf 123709085556881) (lf 123709085556881)) (lf 3195139)) (node (node (lf 846764701211852940) (lf 1035944471588290644) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685107381) (lf 954865382698156090) (lf 12685107381) (lf 12685107381)) (node (lf 990912328639266970) (lf 82473304375316) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 1116976278525526040) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182341) (lf 963886875604074580) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 11140923430) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436219409) (lf 918833285130780683) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 9150566939844758159404) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 16442900502) (lf 44535388921925) (lf 44535388921925)) (lf 1859763)) (node (node (lf 963870386017198214) (lf 954868679756480523) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11437512780695877238806) (lf 837769593363054646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916739) (lf 909828288926007304) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 35736342749209) (lf 1026940568519524363) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691405495) (lf 7822320312737077985344) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690001999) (lf 747680008495218710) (lf 53332690001999) (lf 53332690001999)) (lf 3506497))) (node (node (node (lf 9740205143287027277830) (lf 1008889888475185176) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 7896026213243641315372) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821735768159698950) (lf 9150593984532266614870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 11409358890) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3422740499) (lf 1116991672963498036) (lf 3422740499) (lf 3422740499)) (node (lf 1450159) (lf 9150404814656219037748) (lf 1450159) (lf 1450159)) (node (lf 1695823) (lf 134701315325990) (lf 1695823) (lf 1695823)) (lf 16712130775)) (node (node (lf 101715631349909) (lf 981894678989979720) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 8486421108292781178934) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 82472767504396) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293463)) (node (node (lf 2617548835) (lf 1035953267949748324) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421881) (lf 8412679173491640680512) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 8191246163922941165590) (lf 53332689952801) (lf 53332689952801)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 774702705905336344) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 963880278534307912) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 108861986488346) (lf 6913024035) (lf 6913024035))) (node (node (lf 11611021453) (lf 954857688062918700) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 8486367059599694495788) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 1103473177297993736) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076833839) (lf 14899675230) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12147925139) (lf 1116992772475125814) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 9150485879449511854132) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 16443293766) (lf 1712209) (lf 1712209)) (lf 16376365244)) (node (node (lf 12684894363) (lf 112157300195335) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559979) (lf 1116992771199942710) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798001593970114710) (lf 909828289194442764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 8412634115505134338072) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571876035) (lf 8412697194487219961932) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047258149) (lf 108862657576996) (lf 7047258149) (lf 7047258149))) (node (node (lf 1695919) (lf 1116987273641295883) (lf 1695919) (lf 1695919)) (node (lf 846773498580074636) (lf 9150503889449974857772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1663051) (lf 1103496267310956556) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 130855172161606) (lf 974899) (lf 974899))) (node (node (lf 47832446984211) (lf 1026922976333217803) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973625493) (lf 981883681927544884) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206673) (lf 84671522357256) (lf 15101206673) (lf 15101206673)) (lf 3318163)) (node (node (lf 990895282450497676) (lf 1117009264881107028) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953559213) (lf 8265123232001670463546) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 12349243412) (lf 14832853197) (lf 14832853197)) (lf 3359035))) (node (node (node (lf 319495) (lf 810731504870522904) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 7527082324569524437036) (lf 11879637157) (lf 11879637157)) (node (lf 8412670170696942895236) (lf 8412724220483030745172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 56631493189671) (lf 96768432144426) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14026940557) (lf 981883683873701940) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 9150593961442522431532) (lf 12819226791) (lf 12819226791)) (node (lf 5436448837) (lf 16442982432) (lf 5436448837) (lf 5436448837)) (lf 2007269)) (node (node (lf 13745439023113) (lf 1008911878707740736) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 107761266884616) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 10625612834976808763408) (lf 1117012563415990362) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953575599) (lf 7822338327135587500096) (lf 12953575599) (lf 12953575599)) (node (lf 12913148743045081579550) (lf 855785094336987158) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211591))) (node (node (node (lf 13490135177) (lf 1035911486239457304) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 819749697295401004) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 1117010363385987158) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 7305766433879904206896) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 864791193073483830) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 8264979113515059462196) (lf 1450157) (lf 1450157)) (node (lf 5302214727) (lf 134701583761450) (lf 5302214727) (lf 5302214727)) (lf 2023607)) (node (node (lf 720660063086346376) (lf 1035937874518523976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288719513) (lf 8412670160794827784246) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (lf 3162395)) (node (node (lf 3422871587) (lf 125353654567012) (lf 3422871587) (lf 3422871587)) (node (lf 106115691323553) (lf 8412724209487914467392) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 122055857782806) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 126450951569419) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118368) (lf 9150611986836148224064) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709890896033) (lf 6272631660065350516762) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 352267) (lf 810742500255236140) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 8043618180232095678508) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 1117012562409242714) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 909831590682116158) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161240211) (lf 918834388870463542) (lf 14161240211) (lf 14161240211)) (node (lf 1581233) (lf 7896071253637961613364) (lf 1581233) (lf 1581233)) (node (lf 7449862223) (lf 2007224) (lf 7449862223) (lf 7449862223)) (lf 206716307161192)) (node (node (lf 50031738740763) (lf 954875280248963148) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 963870382929657910) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856248672278) (lf 828755799320117260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 8264979098121896673304) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 1008916274808094792) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 12349341728) (lf 15369789603) (lf 15369789603))) (node (node (lf 13758734477) (lf 1008900883591462956) (lf 13758734477) (lf 13758734477)) (node (lf 3288702989) (lf 8043681230626878980140) (lf 3288702989) (lf 3288702989)) (node (lf 12101532530700077023240) (lf 1103492968507588616) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911023) (lf 108864402407486) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 918836583665713163) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 8412634130898297126964) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 134704133898320) (lf 123709085573325) (lf 123709085573325)) (lf 16510730462)) (node (node (lf 10805747853) (lf 1117004867103031372) (lf 10805747853) (lf 10805747853)) (node (lf 102816351084699) (lf 8265042167208377647162) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558295504352788506) (lf 7453376395475658784780) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 8412679151501408124952) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9150593979034708475980) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788370116) (lf 12349390886) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 3288473613) (lf 837768490630152203) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 954857686116761644) (lf 3154468903) (lf 3154468903)) (node (lf 120410282221763) (lf 1103478675661520916) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 15972810856) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279781031942) (lf 1116994971229945914) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 9150611980239078457396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107619411) (lf 90169080578056) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 6375612447) (lf 1026938371845161046) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 1008908578226700346) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 6272586621870053474326) (lf 14832804045) (lf 14832804045)) (lf 3244351))) (node (node (node (lf 1630343) (lf 900803497418096664) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 8486313016404165951532) (lf 12416508041) (lf 12416508041)) (node (lf 47834058006599) (lf 1035944469642133588) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 12349423658) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14027071633) (lf 1035926879402246196) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381430828) (lf 9150620983040286703660) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724033677) (lf 16443015204) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479)) (node (node (lf 1261025489527668744) (lf 105560230330379) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7010591510958326464662) (lf 900819988146356278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681647172) (lf 122054918258696) (lf 186922681647172) (lf 186922681647172)) (lf 3178773)) (node (node (lf 15100813465) (lf 1035951068658057312) (lf 15100813465) (lf 15100813465)) (node (lf 864796144299327662) (lf 8486421113790339317824) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321423) (lf 7305766419586253045782) (lf 15101321423) (lf 15101321423)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 136348502524010) (lf 15235113123) (lf 15235113123)) (node (lf 6644342851) (lf 8412634141893413404744) (lf 6644342851) (lf 6644342851)) (node (lf 123709957996704) (lf 7010528444612839030810) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1400971) (lf 864785695515344940) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 837764095804915756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646665) (lf 1117015860944126048) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 13154844740) (lf 876645) (lf 876645))) (node (node (lf 46732801155093) (lf 981884783385329718) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 8486367063997741006900) (lf 3691421747) (lf 3691421747)) (node (lf 16040730831) (lf 16443228222) (lf 16040730831) (lf 16040730831)) (lf 16712122612)) (node (node (lf 12550627475) (lf 981896878281670732) (lf 12550627475) (lf 12550627475)) (node (lf 9150449853405433594008) (lf 8412724203990356328502) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122609976631447) (lf 93467883945996) (lf 122609976631447) (lf 122609976631447)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 7822284261949826400280) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 108862389141536) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 1026915282369413164) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 7822338316140471222316) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455598217) (lf 1103512759717183496) (lf 114912455598217) (lf 114912455598217)) (node (lf 1949904) (lf 122058944790596) (lf 1949904) (lf 1949904))) (node (node (lf 14295408773) (lf 954865384912748602) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 954862084163272756) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 6272523563778688778248) (lf 123709085556937) (lf 123709085556937)) (lf 135255903944894)) (node (node (lf 14832377997) (lf 1008922873824018516) (lf 14832377997) (lf 14832377997)) (node (lf 846779546229620890) (lf 8412634134196832010298) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 909804097522712588) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 102263641554955) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 1026904285038542872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 1035940071595622476) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 107763280150566) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 864790093830291508) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 9150548925446248644652) (lf 11879702699) (lf 11879702699)) (node (lf 981896882577490058) (lf 134700107366420) (lf 981896882577490058) (lf 981896882577490058)) (lf 2023635)) (node (node (lf 118209782145171) (lf 918839886160166976) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 8043618185729653817398) (lf 34638307581975) (lf 34638307581975)) (node (lf 102157552558725185994768402) (lf 93467615510536) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3293449)) (node (node (lf 6375596055) (lf 1117010364392734806) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 1035930175990972474) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 90170020102166) (lf 53332690034775) (lf 53332690034775)) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 954846693215076376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589961) (lf 7379517379178834346028) (lf 12416589961) (lf 12416589961)) (node (lf 56630687948871) (lf 9150566962934502342742) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 891806191687614506) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1812111379) (lf 98965375500340) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 7896026217641687826484) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280989769868) (lf 1103492970520854566) (lf 990906280989769868) (lf 990906280989769868)) (lf 7986667575)) (node (node (lf 101715631349911) (lf 918844284206678088) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 8043699250522946633782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 81373255860236) (lf 117112149942421) (lf 117112149942421)) (lf 3211543)) (node (node (lf 123705863905425) (lf 1117015862219309152) (lf 123705863905425) (lf 123705863905425)) (node (lf 175926223028256) (lf 8412670166292385923136) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967038159) (lf 107762206408726) (lf 14967038159) (lf 14967038159)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 7527046284777389129752) (lf 55528894275619) (lf 55528894275619)) (node (lf 6644392003) (lf 954873079279550536) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 12349292570) (lf 7181475939) (lf 7181475939))) (node (node (lf 9887797105876965343236) (lf 918828891043889196) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 1117019159479009382) (lf 57729796874311) (lf 57729796874311)) (node (lf 827437) (lf 1071965575314260038) (lf 827437) (lf 827437))) (node (node (lf 10268876947) (lf 100064618692662) (lf 10268876947) (lf 10268876947)) (node (lf 3691405347) (lf 8043681235024925491252) (lf 3691405347) (lf 3691405347)) (node (lf 14966972615) (lf 16443277380) (lf 14966972615) (lf 14966972615)) (lf 2007261)) (node (node (lf 981886983751221386) (lf 1026932871938015243) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414164371814629402) (lf 1026920777712959542) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108007568553951382) (lf 96766418878476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 7527172385566955733016) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128261) (lf 8412679180088710447180) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778806341) (lf 765702103586127908) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695883) (lf 94565113888775) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 8412634126500250615852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 110514207752328) (lf 1103478675124649996) (lf 110514207752328) (lf 110514207752328)) (node (lf 1704112) (lf 114362497499206) (lf 1704112) (lf 1704112))) (node (node (lf 30238247673875) (lf 981886982677020730) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347742228) (lf 963869283418030132) (lf 169328347742228) (lf 169328347742228)) (node (lf 14027432081) (lf 828744803935240200) (lf 14027432081) (lf 14027432081)) (lf 3227907)) (node (node (lf 990879889287708812) (lf 116557293109332) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685107373) (lf 8265105217603160948794) (lf 12685107373) (lf 12685107373)) (node (lf 999919527894007962) (lf 828750302298767380) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408183))) (node (node (node (lf 1105927) (lf 136348502523915) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 6715425585324827770924) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172896167502018) (lf 9150548947436481200212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 7010555475006696325162) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9731940489) (lf 918833289358835764) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8412724198492798189612) (lf 11745452199) (lf 11745452199)) (node (lf 5436448843) (lf 1103475377529241626) (lf 5436448843) (lf 5436448843)) (lf 1728691)) (node (node (lf 963870385950048390) (lf 963875882433953856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091763) (lf 7379562420672666271798) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916691) (lf 12349145096) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 53330676293663) (lf 1035947770123173978) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691405487) (lf 8265042170506912530496) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690001951) (lf 6494019608349008805910) (lf 53332690001951) (lf 53332690001951)) (lf 3522881))) (node (node (node (lf 10268844169) (lf 1026904286984699928) (lf 10268844169) (lf 10268844169)) (node (lf 101166211170440) (lf 8043600165833586163756) (lf 101166211170440) (lf 101166211170440)) (node (lf 118210990497987) (lf 8486529212276024311894) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 12349472816) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570224147) (lf 837769595309211702) (lf 5570224147) (lf 5570224147)) (node (lf 12953460911) (lf 7084387492795500675124) (lf 12953460911) (lf 12953460911)) (node (lf 5436465227) (lf 1103512761730449446) (lf 5436465227) (lf 5436465227)) (lf 16712130743)) (node (node (lf 101715094446217) (lf 1008916276754251848) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 918834386655871030) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 6272586616372495335436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326231)) (node (node (lf 2885984291) (lf 125351439925255) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 963875880487796800) (lf 106115691421857) (lf 106115691421857)) (node (lf 193520556818512) (lf 891795196571336726) (lf 193520556818512) (lf 193520556818512)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 9150359763266782461976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 8412697192288196706376) (lf 15235326147) (lf 15235326147)) (node (lf 7181459523) (lf 10335617050) (lf 7181459523) (lf 7181459523))) (node (node (lf 13758505101) (lf 954857688331354156) (lf 13758505101) (lf 13758505101)) (node (lf 3020251173) (lf 864785693569187884) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 1103475376321282056) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 1507432) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408787) (lf 864793392096739386) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 7822338320538517733428) (lf 12148170915) (lf 12148170915)) (node (lf 53331750412361) (lf 1103503967784779846) (lf 53331750412361) (lf 53331750412361)) (lf 16577847519)) (node (node (lf 12684845205) (lf 112157300195339) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559963) (lf 7822284280641524072506) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 12349177868) (lf 1794139) (lf 1794139)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 918817893981454360) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 981896876067078220) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 11006705700) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 927837190414745734) (lf 1116987274916986924) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1433647) (lf 7896161321232462676012) (lf 1433647) (lf 1433647)) (node (lf 58829979623499) (lf 16442818572) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 936859780147445834) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 1026922978950807610) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 8412724202890844700724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8265082710607389065360) (lf 6125039683181291503624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3449251)) (node (node (lf 990895282853150860) (lf 1117009263874179083) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1581245) (lf 8412697184591615311930) (lf 1581245) (lf 1581245)) (node (lf 1810651) (lf 108861583835156) (lf 1810651) (lf 1810651)) (lf 3391803))) (node (node (node (lf 581639) (lf 819738704125280280) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 7822230229749414133804) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172895966150788) (lf 1008922871877861460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 792726999885283370) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715081) (lf 1008905281637974068) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 8486529189186280128556) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 1103473179177041956) (lf 44535388872717) (lf 44535388872717)) (lf 2007253)) (node (node (lf 18143619768329) (lf 1026926277217255488) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 8486367065097252634678) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 108860778528776) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 10625756950164884619280) (lf 1117012562409111563) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911309487) (lf 7896125303430559924288) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 891813891356016662) (lf 123710025195727) (lf 123710025195727)) (lf 3227975))) (node (node (node (lf 7379382255801213173892) (lf 1116976279532273688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 9150404810258172526636) (lf 58827831877675) (lf 58827831877675)) (node (lf 127008023060679) (lf 8412724223781565628506) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 107763951239216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013707411) (lf 864791193341919286) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 837768493851426868) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 16443113520) (lf 6375989323) (lf 6375989323)) (lf 16577781975)) (node (node (lf 828746454143238280) (lf 109960223342664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 8486457137089800208438) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470535) (lf 738667311682322444) (lf 52232641470535) (lf 52232641470535)) (lf 3195163)) (node (node (lf 6644097059) (lf 1117018060974129252) (lf 6644097059) (lf 6644097059)) (node (lf 106115557171361) (lf 8486511185782886891584) (lf 106115557171361) (lf 106115557171361)) (node (lf 193520556703776) (lf 10067181590) (lf 193520556703776) (lf 193520556703776)) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 126453166194790) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305052832) (lf 1035933474525855808) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709958095056) (lf 6272640667264605274138) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 614411) (lf 819749699509993516) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 8264979109117012951084) (lf 102815948431523) (lf 102815948431523)) (node (lf 8486466154191170060422) (lf 8486529217773582450784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076604459) (lf 12752191550) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 8043645206227906461748) (lf 1450129) (lf 1450129)) (node (lf 14027448523) (lf 16443179112) (lf 14027448523) (lf 14027448523)) (lf 206716307161192)) (node (node (lf 50031738707987) (lf 954875276826345483) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 9150548930943806783542) (lf 12953526425) (lf 12953526425)) (node (lf 12618104419007622332438) (lf 7010528436916257636364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244321))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 8412553050711841521688) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1026930673317609544) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 999900283084193824) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 1008900883859898412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020201997) (lf 8412616112101741101100) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614661) (lf 1103496267042521096) (lf 114912455614661) (lf 114912455614661)) (node (lf 1958095) (lf 12751536190) (lf 1958095) (lf 1958095))) (node (node (lf 117108257235077) (lf 918836587893719098) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 8486421107193269551156) (lf 12550824099) (lf 12550824099)) (node (lf 14027448525) (lf 2007144) (lf 14027448525) (lf 14027448525)) (lf 16510730430)) (node (node (lf 12684894357) (lf 963886877550231636) (lf 12684894357) (lf 12684894357)) (node (lf 855787295844221098) (lf 900822187169611834) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066955) (lf 108861046964236) (lf 122610245066955) (lf 122610245066955)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199971) (lf 963853890255241240) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377215173) (lf 8486529206778466173004) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370084) (lf 999900283486847014) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5435957261) (lf 837768496066019380) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 8043708269824413548682) (lf 134702523645972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007251)) (node (node (lf 100615582834835) (lf 1116994970222805003) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 1035926877456089140) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 91268592222216) (lf 5839151171) (lf 5839151171)) (lf 3211529)) (node (node (lf 2080595991) (lf 1026938372113596502) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 9150593969139103825978) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 7305604289999667413014) (lf 1810645) (lf 1810645)) (lf 3277119))) (node (node (node (lf 1122313) (lf 918817895927611416) (lf 1122313) (lf 1122313)) (node (lf 12416589989) (lf 810742498040643628) (lf 12416589989) (lf 12416589989)) (node (lf 56630151028807) (lf 1117009263874359380) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 101166479114282) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 98963160465415) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227842879504) (lf 1116987273641803820) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510062301325) (lf 134701181108260) (lf 121510062301325) (lf 121510062301325)) (lf 8121147447)) (node (node (lf 88520954929301) (lf 105562445267008) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 9150485880549023481910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681647124) (lf 9127657480) (lf 186922681647124) (lf 186922681647124)) (lf 3227925)) (node (node (lf 12953329809) (lf 123154362876000) (lf 12953329809) (lf 12953329809)) (node (lf 1581121) (lf 918839884214009920) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 104463671476246) (lf 122610245099727) (lf 122610245099727)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 136347495776267) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 918844282260521032) (lf 5033746499) (lf 5033746499)) (node (lf 123709823778976) (lf 7305676349792728727578) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 1663115) (lf 900814492534374444) (lf 1663115) (lf 1663115)) (node (lf 837765199746654346) (lf 7379562415175108132908) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535120453701) (lf 1035953265735155812) (lf 44535120453701) (lf 44535120453701)) (node (lf 876621) (lf 13289062470) (lf 876621) (lf 876621))) (node (node (lf 46732801122309) (lf 1008906381149601846) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 864790091615698996) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 134702925938750) (lf 13893198023) (lf 13893198023)) (lf 136905708437688)) (node (node (lf 14698111123) (lf 1008918475777507404) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 1008906379203444790) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 765688909446594572) (lf 122609976533143) (lf 122609976533143)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 7896071238244798824472) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 8412670172889455689804) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258211) (lf 122056528871456) (lf 7047258211) (lf 7047258211))) (node (node (lf 1433745) (lf 1035922481355735084) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 7896125292435443646508) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362699792580) (lf 1103466580496564236) (lf 114362699792580) (lf 114362699792580)) (node (lf 1949872) (lf 13154189380) (lf 1949872) (lf 1949872))) (node (node (lf 14295670933) (lf 963872583899070522) (lf 14295670933) (lf 14295670933)) (node (lf 169328347856932) (lf 9150539922645040398388) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027432137) (lf 76974940848136) (lf 14027432137) (lf 14027432137)) (lf 3162371)) (node (node (lf 12684796045) (lf 1026937272333533268) (lf 12684796045) (lf 12684796045)) (node (lf 855786745484361882) (lf 8486421110491804434490) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 9396092940) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 109960223064075) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 9150611964845915668504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 9150621000632472748108) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273482311) (lf 108862791794726) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 3288604689) (lf 900818890580885556) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 8412697176895033917484) (lf 11879702695) (lf 11879702695)) (node (lf 981897982089117834) (lf 134702523662358) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023603)) (node (node (lf 819738705199775878) (lf 918839886428602432) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578662) (lf 8264979114614571089974) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430150867) (lf 96766150443016) (lf 14430150867) (lf 14430150867)) (lf 3326217)) (node (node (lf 6375858207) (lf 1117010364661170262) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893935505438) (lf 1116994970223198266) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034767) (lf 7305658333195195957270) (lf 53332690034767) (lf 53332690034767)) (lf 3408193))) (node (node (node (lf 9740205138888510980100) (lf 963853892201398296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 7527091331768779194412) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98530627489893313900199942) (lf 8412724221582542372950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 111062083518506) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5570207763) (lf 1116991672695062580) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 8412535051706494795828) (lf 11879702701) (lf 11879702701)) (node (lf 990904631520952460) (lf 1103496269055787046) (lf 990904631520952460) (lf 990904631520952460)) (lf 2040055)) (node (node (lf 101715094462601) (lf 954873081225707592) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 6272568601973985820684) (lf 121510330671253) (lf 121510330671253)) (lf 3227927)) (node (node (lf 1008911880453030032) (lf 1035953267681312868) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1441187619047604256) (lf 954868681233039424) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708973774) (lf 7453376400973216923670) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 8412490000317058220056) (lf 29140078338053) (lf 29140078338053)) (node (lf 13356277955) (lf 9150539933640156676168) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 101165405372442) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017446539126980612) (lf 918828887084204043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 8043645201829859950636) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 1103458883646619656) (lf 44535120453641) (lf 44535120453641)) (node (lf 630829) (lf 13557497930) (lf 630829) (lf 630829))) (node (node (lf 99516071190675) (lf 100064887128118) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405331) (lf 8412616116499787612212) (lf 3691405331) (lf 3691405331)) (node (lf 16040714439) (lf 134703328591940) (lf 16040714439) (lf 16040714439)) (lf 2007229)) (node (node (lf 10805797013) (lf 1026932874555457612) (lf 10805797013) (lf 10805797013)) (node (lf 1414164371814563866) (lf 9150611981338590085174) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108003719927611542) (lf 792710507210866700) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 8412616101106624823320) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021381) (lf 963882477557563468) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806309) (lf 96768029491236) (lf 6778806309) (lf 6778806309))) (node (node (lf 1433735) (lf 94565113888779) (lf 1433735) (lf 1433735)) (node (lf 846773498580123788) (lf 8486421102795223040044) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114362699792520) (lf 1103489670241091596) (lf 114362699792520) (lf 114362699792520)) (node (lf 974947) (lf 122059079008326) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 1008908580172857402) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447589) (lf 9150548929844295155764) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 82472499068936) (lf 15101206729) (lf 15101206729)) (lf 3252619)) (node (node (lf 990895282853200020) (lf 116555346771979) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1548475) (lf 8412679170193105797178) (lf 1548475) (lf 1548475)) (node (lf 15101305051) (lf 87970862596116) (lf 15101305051) (lf 15101305051)) (lf 3424567))) (node (node (node (lf 73735) (lf 774702701744422923) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 6862999537914772619308) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 981901274113589332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 7305703380186586021930) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 954862086109429812) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 8486511174787770613804) (lf 12819226795) (lf 12819226795)) (node (lf 5167996997) (lf 1103492969715548186) (lf 5167996997) (lf 5167996997)) (lf 1108019663920054450)) (node (node (lf 1253401) (lf 981890280943468608) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698602707) (lf 999900281473581064) (lf 14698602707) (lf 14698602707)) (lf 3260685)) (node (node (lf 53330676293657) (lf 119853881704459) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 8412616123096857378880) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393756454942) (lf 7305676347593705472022) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 1026904284635267083) (lf 110511187435657) (lf 110511187435657)) (node (lf 101166882275464) (lf 8412535047308448284716) (lf 101166882275464) (lf 101166882275464)) (node (lf 127007083520195) (lf 1026938369899003990) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 101166881767472) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570256915) (lf 837769590141796363) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 7527109350565335220276) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 1103478677137915946) (lf 5436465223) (lf 5436465223)) (lf 2023655)) (node (node (lf 101715631349897) (lf 1026930675263766600) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297269) (lf 9150503894947532996662) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002017000365523092) (lf 6493947545257412608012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408153)) (node (node (lf 6644080675) (lf 125353386131556) (lf 6644080675) (lf 6644080675)) (node (lf 106115691389105) (lf 8412697187890150195264) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818464) (lf 8781541974282720559126) (lf 193520556818464) (lf 193520556818464)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 10773348927599370608674) (lf 7527082313574408159256) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13624729795) (lf 981894677043822664) (lf 13624729795) (lf 13624729795)) (node (lf 7181459491) (lf 828753601639006240) (lf 7181459491) (lf 7181459491))) (node (node (lf 112711552868493) (lf 963864887317676076) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020251149) (lf 7527172396562072010796) (lf 3020251149) (lf 3020251149)) (node (lf 57729259970569) (lf 134702523547656) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493358686254) (lf 1071978769453793374) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 117110136283283) (lf 864793387331960843) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 7896125296833490157620) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 134703462809670) (lf 53331750395977) (lf 53331750395977)) (lf 16577847487)) (node (node (lf 14832328853) (lf 112159515033676) (lf 14832328853) (lf 14832328853)) (node (lf 103916399583387) (lf 8265006138411358617658) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 101164465848332) (lf 52232909840411) (lf 52232909840411)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 9150503878454858579992) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 9150566957436944203852) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778560549) (lf 6494019617145101828134) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187857) (lf 819754097288069172) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 58829979607107) (lf 134699570495500) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 13556842570) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 1035930177937129530) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 1008905279691817012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 828750301493461000) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 2214846491) (lf 1117009265149542484) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 981886980462428218) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 111060607123476) (lf 15101305045) (lf 15101305045)) (lf 3440955))) (node (node (node (lf 1122439) (lf 837753102634795032) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 7896017206044386557996) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167501956) (lf 8486529211176512684116) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65427854647335) (lf 8781442906086034505770) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11879456905) (lf 1026919680147488820) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1026915280154820652) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 1103475378200330276) (lf 114912724082885) (lf 114912724082885)) (lf 2007221)) (node (node (lf 18143619751945) (lf 1026926274868150283) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 864791191127326774) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 8191246156226359771144) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 10625756967207516225552) (lf 1117012563684425818) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12819325111) (lf 8043699256020504772672) (lf 12819325111) (lf 12819325111)) (node (lf 15101321435) (lf 12349259798) (lf 15101321435) (lf 15101321435)) (lf 3260743))) (node (node (node (lf 1138699) (lf 1116976278524854283) (lf 1138699) (lf 1138699)) (node (lf 58827831894059) (lf 7084387488397454164012) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023044291) (lf 9150593986731289870426) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960491) (lf 108863462883376) (lf 7449960491) (lf 7449960491))) (node (node (lf 14161191059) (lf 900819990092513334) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 9150422829054728552500) (lf 12953460909) (lf 12953460909)) (node (lf 7449731147) (lf 134703329247300) (lf 7449731147) (lf 7449731147)) (lf 16577781943)) (node (node (lf 828750302635278472) (lf 109960491778120) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622839) (lf 954863183674900534) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 6272640659568023879692) (lf 47834326425623) (lf 47834326425623)) (lf 3244315)) (node (node (lf 11208532131) (lf 1117018059967332363) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 1008911876761583680) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212113) (lf 999881587628425238) (lf 123710025212113) (lf 123710025212113)) (lf 3391835))))) (node (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 1117019160485757030) (lf 12013854883) (lf 12013854883)) (node (lf 869298094524989600) (lf 1116998268758081600) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709958095008) (lf 6494019610548032061466) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1155211) (lf 837764092583575563) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 8412553061706957799468) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486466157489772093574) (lf 1026943867457142880) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 58830516477995) (lf 104465953521726) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1220629) (lf 954863182198259723) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 8265006135112823734324) (lf 12953460881) (lf 12953460881)) (node (lf 14027448519) (lf 134706147819630) (lf 14027448519) (lf 14027448519)) (lf 25233924214)) (node (node (lf 10404224882845061103626) (lf 963882479503720524) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711688377) (lf 981884781439172662) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248573974) (lf 7305676342096147333132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 837753100688637976) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 9150611991234194735176) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 101165808025632) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708679) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 900814490588217388) (lf 103915728511147) (lf 103915728511147)) (node (lf 110514274869385) (lf 16442785800) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958063) (lf 108864805060676) (lf 1958063) (lf 1958063))) (node (node (lf 117110136316053) (lf 954865384644313146) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 918833287144243252) (lf 12550824083) (lf 12550824083)) (node (lf 14027448521) (lf 134705073422430) (lf 14027448521) (lf 14027448521)) (lf 16510599358)) (node (node (lf 14832378005) (lf 963886874261880843) (lf 14832378005) (lf 14832378005)) (node (lf 855787295844221082) (lf 8043699252721969889338) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 891789699013197836) (lf 122610245066907) (lf 122610245066907)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137507) (lf 8412724187497681911832) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111478853765) (lf 1026932872340865100) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099004218327990436) (lf 101166210678822) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731785) (lf 864790093561856052) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 8412679162496524402732) (lf 4228243495) (lf 4228243495)) (node (lf 927853687049044106) (lf 1103489670777962516) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007219)) (node (node (lf 118207768879251) (lf 1116994971498381370) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307680295) (lf 1116991671688314932) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839151123) (lf 8191102041038283653128) (lf 5839151123) (lf 5839151123)) (lf 3227913)) (node (node (lf 4228112411) (lf 1035945571099918422) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 8486529196882861523002) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810637) (lf 828750302432985110) (lf 1810637) (lf 1810637)) (lf 3309887))) (node (node (node (lf 40133852209157) (lf 954846692946640920) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879620745) (lf 9150395803058917769260) (lf 11879620745) (lf 11879620745)) (node (lf 56630687899719) (lf 8412697199984778100822) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1071957877793341482) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7674638256168252833928) (lf 98965107064884) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 7084369478396991160372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989769924) (lf 1103512761596231716) (lf 990906280989769924) (lf 990906280989769924)) (lf 7986798679)) (node (node (lf 84122774184073) (lf 1116998269764829248) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 7822338321638029361206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531270608053633044) (lf 130851011411976) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277077)) (node (node (lf 15100813457) (lf 123154631311456) (lf 15100813457) (lf 15100813457)) (node (lf 35738356162593) (lf 7896161332227578953792) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070935) (lf 855766399552307222) (lf 14967070935) (lf 14967070935)) (lf 3277139)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 136348770959466) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 9150503904843137646664) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 7453250302382673575962) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 900814492802809900) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 7527136367765052981292) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259987013) (lf 9150621013826612281444) (lf 57729259987013) (lf 57729259987013)) (node (lf 876589) (lf 999907981276201030) (lf 876589) (lf 876589))) (node (node (lf 10182836929063844724740) (lf 1026920777309929483) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 9150449850652492824628) (lf 3557187619) (lf 3557187619)) (node (lf 14966972619) (lf 1103490773510832196) (lf 14966972619) (lf 14966972619)) (lf 136905708437688)) (node (node (lf 14698373275) (lf 1026932871938015239) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 9150593966940080570422) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553951430) (lf 8781415867995595816972) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260709))) (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 8486367048604578218008) (lf 11611185285) (lf 11611185285)) (node (lf 55531042054213) (lf 954875278302806092) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 10738270240) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695889) (lf 1035922479140667403) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 8043699245025388494892) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 1103472078054785036) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973613744) (lf 130855037943876) (lf 15973613744) (lf 15973613744))) (node (node (lf 7822230218758660702340) (lf 963872580610506763) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347856916) (lf 8043744285419708792884) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101206733) (lf 828743704423596040) (lf 15101206733) (lf 15101206733)) (lf 3187075)) (node (node (lf 14832279693) (lf 1026937269984591883) (lf 14832279693) (lf 14832279693)) (node (lf 12953559227) (lf 918836585679126586) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253801626) (lf 828744804740546580) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 117656804573195) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1035911484293300248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 1117004865827848268) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273482279) (lf 122056931524646) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 5436088337) (lf 918833289090400308) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 981879283881033772) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 1103490770423824406) (lf 1679437) (lf 1679437)) (lf 1859795)) (node (node (lf 963853893275631750) (lf 954868683179196480) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11437512784544503578646) (lf 8412553067204515938358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698586323) (lf 891813890416492552) (lf 14698586323) (lf 14698586323)) (lf 3178765)) (node (node (lf 1318945) (lf 1008926172358901850) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 7527172407557188288576) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034719) (lf 91269531746326) (lf 53332690034719) (lf 53332690034719)) (lf 3440961))) (node (node (node (lf 9740205143286557491204) (lf 981868290710913048) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166882275492) (lf 7822239236948668891180) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217785703672605851654) (lf 1008923971389489238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 909820590197129258) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812127763) (lf 1116991671687872523) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 819754095341912116) (lf 12953460911) (lf 12953460911)) (node (lf 990906280989720716) (lf 16443031590) (lf 990906280989720716) (lf 990906280989720716)) (lf 16712130791)) (node (node (lf 88520954912905) (lf 963880280480464968) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 8412634131997808754742) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364932) (lf 7305586270103599759372) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277079)) (node (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 175926222913568) (lf 8265105220901695832128) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 108861718052886) (lf 1843297) (lf 1843297)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 8486276976612030644248) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 8412679177889687191624) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 107762474844186) (lf 6913024067) (lf 6913024067))) (node (node (lf 9731940485) (lf 918828891312324652) (lf 9731940485) (lf 9731940485)) (node (lf 26941055131661) (lf 8412580083304722071596) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 1103472077786349576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 111063023288394) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 1116992772206690358) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 900818888634728500) (lf 12282405043) (lf 12282405043)) (node (lf 16040845519) (lf 1103496271203270726) (lf 16040845519) (lf 16040845519)) (lf 1810621)) (node (node (lf 10805797005) (lf 1035940071326973963) (lf 10805797005) (lf 10805797005)) (node (lf 1414162721943142426) (lf 1035927976967716918) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553853078) (lf 855785093665898508) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 900803495471939608) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853827) (lf 9150548943038434689100) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047258181) (lf 792723701350400036) (lf 7047258181) (lf 7047258181))) (node (node (lf 1695879) (lf 94567328989228) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 918828889097732140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114362699776136) (lf 1103490769752735756) (lf 114362699776136) (lf 114362699776136)) (node (lf 974931) (lf 13288407110) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 1008908580441292858) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 8412697181293080428596) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027399313) (lf 6272586614173472079880) (lf 14027399313) (lf 14027399313)) (lf 3260675)) (node (node (lf 990895282853200012) (lf 116557561544788) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12953559221) (lf 963872581952913466) (lf 12953559221) (lf 12953559221)) (node (lf 14832853205) (lf 90169885884436) (lf 14832853205) (lf 14832853205)) (lf 3522871))) (node (node (node (lf 188423) (lf 774702708119928856) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 7379508371979579588652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 9150566961834990714964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365607) (lf 7453277332776530870314) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1008900881645305900) (lf 16040452267) (lf 16040452267)) (node (lf 5167996941) (lf 134702523744288) (lf 5167996941) (lf 5167996941)) (lf 2040053)) (node (node (lf 18143619768341) (lf 981890277923356683) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957911) (lf 7896071254737473241142) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 104462731952136) (lf 14430134467) (lf 14430134467)) (lf 3293453)) (node (node (lf 53330676293649) (lf 119856096428122) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575607) (lf 900825485704495168) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393488019486) (lf 96767089967126) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162439))) (node (node (node (lf 13490069641) (lf 1026904287253135384) (lf 13490069641) (lf 13490069641)) (node (lf 101166882259080) (lf 8486322023603420708908) (lf 101166882259080) (lf 101166882259080)) (node (lf 118211393167559) (lf 9150611998930776129622) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498697) (lf 1071957878195994672) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 837769595577647158) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 7896044232040197341236) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 16443064362) (lf 6376005711) (lf 6376005711)) (lf 2023639)) (node (node (lf 6789122479188201341064) (lf 1026930675532202056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526455) (lf 7896161326730020814902) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653250196) (lf 7305604284502109274124) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490073)) (node (node (lf 2886000675) (lf 125351439925259) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389089) (lf 981890278997311552) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 114359276273686) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 810731502924365848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 9150566955237920948296) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 91270202834976) (lf 15504023779) (lf 15504023779))) (node (node (lf 11610988677) (lf 963864887586111532) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 7822320301741961707564) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 1103489669972656136) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 130854232637544) (lf 1958119) (lf 1958119))) (node (node (lf 12147957909) (lf 900822189115768890) (lf 12147957909) (lf 12147957909)) (node (lf 12550856883) (lf 8043699249423435006004) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 1103512763877933126) (lf 53331750363153) (lf 53331750363153)) (lf 16577716415)) (node (node (lf 12684845197) (lf 1117004866834595916) (lf 12684845197) (lf 12684845197)) (node (lf 105015911276715) (lf 864793390150582330) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275530) (lf 1071957875780075532) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 8412670144302153367576) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 8412724216084984234060) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 93469628776486) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1140957193) (lf 819754091852234763) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 113813212455107) (lf 1103464382010146836) (lf 113813212455107) (lf 113813212455107)) (node (lf 1666396739890462770) (lf 13959495760) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517438318590189256710) (lf 102261695397899) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 8486529193584326639668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 87970057289736) (lf 5839167571) (lf 5839167571)) (lf 3547567)) (node (node (lf 2214846487) (lf 981902375571374166) (lf 2214846487) (lf 2214846487)) (node (lf 1548469) (lf 8412724206189379584058) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 114359142055956) (lf 15101305037) (lf 15101305037)) (lf 3506491))) (node (node (node (lf 1237127) (lf 837753102903230488) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 8264952087519248678956) (lf 12416589991) (lf 12416589991)) (node (lf 47833655337027) (lf 1026937270387376212) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 855785095679164458) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14026940553) (lf 1026919677798285323) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 1103478676735262756) (lf 114912724082829) (lf 114912724082829)) (lf 2023543)) (node (node (lf 1261025489527685140) (lf 1026926277485690944) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015642841239) (lf 7527172402059630149686) (lf 105015642841239) (lf 105015642841239)) (node (lf 8043744303020015894674) (lf 111059801817096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260687)) (node (node (lf 10805780625) (lf 1026943869403299936) (lf 10805780625) (lf 10805780625)) (node (lf 12819325103) (lf 8265060184905422045248) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162959) (lf 999900282413105174) (lf 123710025162959) (lf 123710025162959)) (lf 3293511))) (node (node (node (lf 106507) (lf 1116976279800709144) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 7527109346167288709164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023109831) (lf 1026940568922259546) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181459531) (lf 11812012080) (lf 7181459531) (lf 7181459531))) (node (node (lf 10403111059) (lf 918834384642424839) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 7527136372163099492404) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 134703463465030) (lf 6375989319) (lf 6375989319)) (lf 16577650871)) (node (node (lf 828750302635262088) (lf 1117002667811340360) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526453) (lf 8412679167994082541622) (lf 12953526453) (lf 12953526453)) (node (lf 52232641372183) (lf 7305658327697637818380) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 11476967587) (lf 1117018061242564708) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 8486529200181396406336) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 1071939182069088278) (lf 123710025212065) (lf 123710025212065)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p27805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf21a1c6dd06850cee36e833a890b018c242448780c6121a240c06309013fc63778f2c9e031b747804efd883a3bf2764c0611d91053602f816b02993e0e7e3806882cb017c0b28f829eeb02047f84f5f81ee3bc602f814c836703247af41b183661c5c0d8470b8de21c2a173c2c1019a0b9a3e1c6011de10b9e1f382e68913018c2444795858e071c1c78f75079e1e5441887c28f2f07243cb4ffb8a5a139a7fcc74f0ef321043bc4ff780fe030c14f803701213fd6074815702793b5e0458ed69dcb0114772424d80b209327f9c5090d613fc607581869fdf039428380ba9fdb03947f5c50901751d9e41087668fc714d435947598fae1d0a053c0a70fc61d627f4c2f101753f9e1618f749fcb022c16580ba899302342644fe381c202ea7f0c2ff01753f7e05d8087036d1e9605387a5027d133604684cc9fbb018416680ba9fb714643594fd78a5e1aca411c34b0f2d20267eb84cc8ec300b404a469d814e1d8440488230d39001606484f900093f6606484ff0caa00127ebc01d01753f56053875910821d0c0364fd380aa056c09f4005892e01540024f798eb2029a422cf79049920a642288290d7d3f463c281d89f9f01547e7407180aa01c27e7c03100d13e360ad80c7057e1e5a7c0c3e705d11e5e02a8f8d10121e5c125800900063e027c6c0550e961dc47c647c590421f127e6c76d0ef93e1600580a71f0a1cc23cec8090f393e260458f888f8f1f1c40487808eb71d6c0534f87871e029c7c381869f970b443554fc99f7a0fba7e3cf9b03b13f1602a80bf012201ac7e1c7470ea509fe1c7827e9f83150c2e585a09f7f020c13f47bb908a1eea3abc79d10121d5a7dec8370f9d3eee2a08f6a8e7b1cf43f84fb99e2a17d23fec8450ff93ede3b6879a906f20e441b4fb58ec2029a3f5c8450fd53ece186832e8f730b5c356474187d21d043dc4fb19eba0cb27d7c30d06593eb618184049f571ebc3ea883f1da13ea618184009f4f0cb47d2c7af0faa20fc3834fa38a1602ea7d0c2df04e93e7e02f835b02993e7641887949f371e143a3c8310e8d3d7e02c8f5e903f015c05387a502851cd642387b88d371e5439a881f0d353e661968f919eba1c120b7c04102dd3d7e01780688fb73d7c382475190861d423ccc08300b207dc7c882810f26210c3cc475d80b23e42172c0c3053e0b92397c75d014d001605387590eba1cbc39a87430fb600140364f9790621f6a7cac79710121f7a7c9c73905c93e460fb824c9f1f10342bf84708f3f029c3ac872f0f3e0b927c6c069000204f2170c09105c21e863a888430f413dfe3d280a68ebf1d7c053476d90621db23d2c76d10621d723afc75f0ede04f239cc7390f490016002846e8ed321043b44f7380ae00c4063815b00d2029c7b987428eff20843bf47919efe1e427c5c8410f211dee421877a9f1307fc14847d790821f5a7c3c77b1f0b210c3ad4f8381ee05327c0c13d00d21da47bfc8410e853df618184069eef022c7bb4efb811a3bea7bdc7390f2d2076422881c9ef31e5c05387390ec13dde16a828c832702240c94f7583ee092a0c9c0ff03253dce42087589ee302240c94f6f8a2618127b6c69f0e491ede36d84410b8615ba39fc73f0f6d3c861dd85c71e411c3e376870e9ed715947b4c7f10e0e1cf639e883c9ecf0c0c3594f6582920da27b1c09b09dd3d8637086790e053cbe79787b89ebf0cbc7aec8350f5321143d44f5b906a1c1a7a9c6dd1ea53d6629b80ba8e7720dc39d87cf07d11f8e39787e30a413d5e1df87189eab1b9c23385809ea70c5c19e4f518de63cb27a7c107065d3d3639e88110be91c3636b870c9e971af419747cb840600aa3a0c7410f953d263f685649e8f15042d04f4583aa0faa7a1c3eb069e1f2c3d8c8470f613d0636d854d0b8a04842b847ab8f560fac39d87ce9e7f171438c4f3d86160cba79dc07909693ce636d8319024e0cf279bc5b90e313cd609b834e8e1f1b5c1c3870e905720ac35f4f338a661ac23f6c8390fd93cc637687248eef1cf43bb4f2f908e20ca796c6d70e153cae3f487f5908e1fd2794c3a707520c941454f2790721eaa179c30705e602ea792c5c70136079c0db4f2384160b5c1454f2183ca026c0db4f1f8dd604dc2c14edb8d863b6a78ec3bb0e313c6e169828a9e331c0c78bc5f31e2b20dc41c880e8c871b643214f138a7e158a788c011004e1152100c20103fe0eaa787c3a70756022c0ff82d505150aae0ff82ab05113c361ea83a69e170ee41d78a7e9e130234286841d09993c1e6b084931ab53c16172879110821e7a781c3b90e3105be02e80db02de01ea3b7c8210edd3c061d8831906753bfe05980b70055080e10082030da93bf6031850d09013bee28784cc9df31aac35982d11def145c05d4ef58b7e13aa779c6c90d9e164a778c5090bd91c463778710900b21044024eef8b7e13ba2cbc6d70dda1c3a2c8c5970d961642776c6030e313bae2fe87189dd31b7411a8648898b023420b84c49dcf141c03184a5082a120a772c05d01be12ac03d44c589ba14142624ee38d8a3b862e38edf87821c6276ec6c51db70eec76cc5c70e313b5e16b828c902f211440b4ed58b7e1c62769c6e30e0d3b4637287069d9f15442a9802a9d9b1c1c35c832c9d970c441e283909d93081416982569d8f172c2a1859e9d8b1474250c4670941) (ReplayFast.packedGroup 6 0x40c4034502d817e00b4300902d0a75444604582d5017541460d59050a21f1cc43a2484580d221143a247a580ae1e92886c0510055442e0f982991f7d442607f8152a1c3144c2434f7f8a1a43820a0c1bf1efe0502883c317077e0cf2882c3a105aa0f8a881c5f3101a203c3f588370ad2159424786b70e05440606b80a4a1ff3c9c3e750fd87a20c7c1d250fb8b8e028c0dd50f98a7e159287bc5c10c0d43d617a8406a1e708b419d50f18b7a1c62877c5bd0add43b62aa85aca1d7110c32150e98c86109c2b150e78ade1b3c32150e58a9e1eda871c6d70e31438620e848288bb028c15c445388a6005422e50df81b2029286ecf2d0d92191286dc30b21b31ebc19650d78da2191a3f6c5410ffe1fb42b150d58b6e153c2b850d383c642da868c3190755433e29f90cd8fd6158a865c54f0ae9432611d8340a18f16e405190c5831e06e2861c44b0ae9430637f8598a17f1bfc1b350bd86061ab285dc4450aed42e603c817ea16f14d430644198d9e191432180510832115285ac5bd216715342b850b1876e1c62857c44b0c8d42b63de8f271f6542ae36d8718a1531bfc0a48366a14f0ed438c50a583d2100a851c5bb2139428640685f2a13f1bfc0a48592a13b063c2d6509b888a190a84cc6230055425e2e2856ea12b01e425b5093810202143ef85411e933d243ff5091901a203c3f588370aca1adc383508ba1160cba847c12b0ae9423631186210055422e35c8706a11315942b18107084e06ec2779087839e14642fd50858a9e16aa841c6d90e313f861768fe0a1030ecc38c507f8d4e1a9405d90790a72182283ec6a7017541ee37187071f7b3ef41f5507983ce02ea501c52f0c0927be0968340932f04842b848af915e171c4cb868d140522be45789ef0d16280a457c6d90e320f04457868f140541de17e86b0a0eb0c341cb507385ae41c60ff828aa0df0bd4200506d8e3e0e9a835c3b520d316ec38c50679f821ffc41b8706a0cb142429c80baa0c704b42b847df8a82168a003c0590fbe3e5c7bd872f000e0932830c08701aa02ea7efc5c71e420eec7ef43cf871e0f3a777c4c9099a105c777446f881a125c23787598eb201b27f5c0e31fd5417e01980c9093a01b282ec5c1037539ee2488e7a8bcb179482dc5550b553e0e1f381c11f0541660a7905786f6054a82ac1c9069604f280dc4150b1a406a829c74300d941460d48718a09f18a436a504d8dba1c62210c6f90e45107e210841f0da93e1e04182c51f0d1e461df833a80df125c32a806f0f220932825c843049941267c78454a08f141c2415045825e17140db50438a9a15ba820c8130ffe167a81fc5e3207b1a943914fcf83e23f3c3c8824aa0771b243865039862e0cea81bc513091140d630081eca0671bdc2f08726a0633f0c049469b8d361d72817c05f017540b62678092a05702fc0168068a0530384776853aa04f170c38c5025871e071c0c3502387820ada7f6c2cf1fd93de60f982811ef2087a810c54d0f6d407e0288454a03b00b47c14ef785ba3bda80dc513090140661868390a02f0d141f150158a0e1202809c5070a751e1e20a84548e931d243c381daa0230464111802a9f9b04fc7e68188a007400c1f1500f8ece002a806c4150911402e1018240a0131e447f350078dba1b5c1c550058e6e1e9a801c2dd0e454006204846e9fff1bdc3914ff58a5a1aca7f7c2dd01751fee3fd87e69fb31d1c0344fd3837a00bc7c14fc581b2138c0524f95882a11627c9cf930e953e3e20d84190da93e3637b85e10e453e063d887a69ef31e343cd42e1818600dc14f82e09ee7038c29d48478a8210ac2b148458ea202421b5c79b1f3a3f9a1b1c3630d9a0daa421cf9508dd0b8603f82e0908301644224005810a001241cc2bf1fb120c60df8f728f2b01643ca427f810609fa417c2c11f0120b627d8f8e905701fc7e24827837e3fd2412c0631fdd20860df8fd2903706fc7c6476180fe1d823ccc2c30f3101b602a806c80d30154034406f80aa01ba035c05500d5061e040818684970164125409580fe0252140c08305010626040818888df016c237409180fe0242236c05b08d911c602d8470849f0164127414380ae050a09fc057027d050602b8140827b015c09e409380fe024a385c6d70e15204e41c882a8ff320e43fc47b590721ed2399c8310e651e36418878c8ecb20c43b247d590823de2396c8410e591f4e3ea87d28f831f543e047af8faa1eba408c8131021200640988008ff7204c3fd47f190261fc240cc82510351f8641287e09017209440c4737908e1cda3e4c7c910151f963e487e48a9720842a548079042201a3c3c8210f0d1cc642187308f17210c3c546bf905e1afa3f3c82d0d7d1cde41386be8a971f9c2a5400b8e6e002a399c73300151cc6398800a8e5b1cb40054f83818e01547c14ffd87aa0a427f3c0591fcd3dd60de8f749e730ec479c4f2381163c8a78dc08b1e351c4636b87108557022c15540a5810e0292322c6d90c890cfe36e833e86831b741a044c7811a131a265c08d0995095e03082568523022c148428981160a22145c08b05150a36045828c851f022c14745718db615c2241c0630905054602f815082a7017c0a9407b80ba01ea0a7c05f029d192636c86488c8f1b6432345778db615da2b9c6db0ae515be36d856e8aeb1b6c2ba433d8dba)) (q (ReplayFast.packedGroup 6 0x44ee1da8ed88eaf0af43ab4143838a03bc0a151398aae44d621286d4859b0b341548205051517962dc84c10bc944be0e280ef02ae3f3234dc65b0d0a1a6a87ec1d51f7a1c2280ec3c1036e417447bc0f91ee119962888425098d05962f08f8d206642d414e88f70c0a05941af854d0db6163c2b78ee70cca1b527efc18107253eae1d790fc8c5f1e9c3d78737107e18bc3814f8180be053c00f80ba9edb0ebc38c4e758d3e397637a87229caf1b843814e558a9a1bfc36a46b98aa2115a35bc6b70d7244d2729c5c10c110dce1b991069c7b1be41eb87269c1715542d58f7f0b31380e0ca90d49ba7187c321411d863a04741a04d9d80563b3c08d85709b330f0405182b49b2310e4224802a9b1f1ea41984d819b0205a26c2c087011608ec15b4d81810e022c17a822d056535f622284b2879739946ce82971ce905a60b483cb111124ae3fa858282d305a44958d6d9ada22ea6bac6f51ed935b63478a0e9a930edc19d489f913e3b6427e49e7811a02242dd85ae925700142cb4885837a4072268c5bf227905a600284d102d2221247bc54d0bc21bdc2c9452b8a561832450c7e70fe2158a442c46f1109226e34989e0910b022c4f3827b1cc505a60b484d090ff1714495416990fe073c046808702d220442fd85190d2a3e04441c5c709d521fe05980b1002e02247ef84fd8d2a3e020b4c83d1da205a2268c005110a13f4268469d846a1912268c4d11135136e2da913a89a31b941dd846f114a13442a088f70b762282268c08d010e02243838835107a1fac408869d0aca158c0e781070bf606e42e3889709b613446cc44fd910a13f40438089077606e4083812d1da2220c42bc8350f523eca27ec5c3222900161c3887f000a13f472f8885070a0dfc6a485c51106215c188889b021644ba6a4c37f11060e1442b83110dca24ac44d8d2b82162312495c6db1e3923de04680890a7a15042d888a0918b3e94197485fa12217d234ec087011206dc0d885bb020e3cd445046678d1a22da27ec0051cbe22220a6c231056500161c3887f000a053447b446f8776021c044913887971a3c4a0414d870a0dfc462830b10be021c04483bb1da220d43d4832f020e042c0dc85c5125500161c3887f029a021c0458089070a0dfc1dd904507fe0fdc6ba81691c060e141bf83bb208a0ffc1fb8d7501620234043807d011600846c883cb000a11bc14f8d6d069635f2237cdd3069638f2002c25704c600121e5c0870116394c14f8d84800b192c0e383cb08de36246b68d811b1a34ac02b80050192361c33384fd1b1d11be325829f006e374c6a48e5b1cae015c05f846f1caa199c72e84fd89fa1a726c8c37f0d1e382a6bac08704f635d41c78d911f5535d613d8d751f572454705c8eb1f563eba701cd731b86381c705834b053e381412d8e029b230a6414a8d90a27f20d43d48fae9aeb021c0448299052a35d289ec08d010e14bc275513b811a02242ee85aea27317040f481b69f031a3c4ce4f358a8215924dec08d011216dc7c049198dd63cd243fc94712320c441dd8087003e003c044838506fe21fc47889bd037242ac09749bd8b8a16ec4de89dd226f150408591358aca44ce19791318f5e1fca822c087003e003c0449045036142c6043808b05693e062a785b09d07021c04582b692d30ef44b44e5f8772397a237c4f908dd398638b8e5f810e022c6a84d9782d222122d9c08d011215542f385b2940b220c34788ea9163281434788b09aa30bd415a4969845a0ada39fc6e5069e1c1c39f883e89af1b7485844338fe220f4768429d8bc2181a0b4c68f1229059e04680890aaa16c20a6c29d003e3bc40b48167029a007c778829d026202cc0588017010e02241e183e303c23f7c0d88107023e10cc481868d122910ce21988d30d1a23aa219c6e506220cbc7c0834e82d7021c04485c103c606da0b3c08b0112384c731838f1d09053600f8ef102d20a740a980b1029a0f041dd83e302cd05a6043808902d605a40d84167811644c448c896911760f1472f827b141d053600f8ef102a60a74058808d010e02240b381e102ca05341f181b90b8e44c44d1891912d20f146cb84d71d05059e00f8ef102a63d040aa8087011206c40db8107023e05a40b385c70b7644c44d189dd137a23c42a0808d010e022c7d987ad0fe2159c2158433141e12ec6cc8d511cc209ec415429d803e3bc40a9829d02d244cc8988946a267007c778829d023e231447b830b020e44be7d5832e853b007c043808b011206c40a6912f078222246cd829d1cc544be04380890372171c8978924a2631bc4386512f811a021c6cd84d71d2943d61dc90f4a25b012c05242a58f520a9419942098412082c36a512b8782437a894c05903e21cb227dc08509f61f52893c2c7039a1cba88bc515090d39e67158ea31cfa39e488b43f9859e0fe41f14e7987fe0fdc73c424f81de071402b875b0e5e207c3988f9d08d2093a766c3eb0f9a1f3c3d488371d994496021807aa24719e47618e510cb63ada88ec05f223942762aa909ca0c717042a69062a243444405d808907552646890896b085e2642890c431085625d288fcfbd1da144760318590a23714543914dcd9be637d43298dcc8eaf0a5c3ab4fbf809a04ba3abc0910eae3efa88cc1c501de061a88bc2cf07c5445645b868d112d444e7ec8752a063) (ReplayFast.packedGroup 6 0x210638c8831834a181a281c05d0a0634c4281919c8d37018c0fd91851b75140e0a0869b0ce2018c42091930b92447424580b70156018c030805f04ca0694303853b0d5219b428184971ca237ec761857f0cb6271a281c06300c2017c8d384dd1c7238ac6f78e4d1d723ac428182c910612106031805d0d52356c03080630cda172488e805f00ba34d46a291790afe271a411c33707311a6e24580630e3246948db91a91a3119c61cc833723650e66031805d1e0e359219bc495092e3afa0a0c48b0ce2050419b918b092a124424b869b07323afc245849509221a6c8da849700c61c640d2919300c2017c1328e3b1c5e39446fd8031018e056c03487431f161aa4761865b22851a6e4568eab0bfa3aa21ccc337231619c40a091bd0732069430643998ce2050419b918b237a124405a806100be0694303869b1c523a2c6f58e4b1cf6031c0ad81bf10360afc41183451d420fc41f1872107360e647578e171cd2140432d808103ee210234dc67102820cdc8c591bd034a181c24b80b500c6018402f91931c5e39446fd8e7f018e056c0df881b057e208c1a28ea507e20f8c2ee8721073213147618e711d7a140434d51bd8916124438c91b5a34a344a8c5c67102820cdc8da806309163acc68c849b23163a9a8dac141066e46d4031806100be18047468def1c9a38ac063815b037e3adc8de8e7d057e208c75191bf8e421ab28dec06304ca38e4018806300c2393403487431f161aa475c8653228546e6161875ca36b018c75a51b380c6468219bc1410ce2018c02e83371ab601742458ca71ac212346ac918b915a465430648ad803a00342b6889d8b7e115219bc05d1aa605043388daf2366018c02e8d5b235601742fe848b194e46e4696801d001a115c6b285fd23760cdc1e0806100ba35140318d5b0caa17f48dd86011a7e030403f805f1a6a06fc44e91b50d5219b46b38265115a238c16485011a860844420489d80c201746a280631ab61954060807f00be34d40df80b500360afc44e82971a960ed4144489d80a622b43cf918b113946ee02e8ca70e3146e6006912b0e3146de02e8ca6a36b01746a651b38a5e05028d8c6e5235f3e4479e51a5803a003436d86d908b1466e00c800d0dba1b6c097489d88c622724c8c991130610b44d64ddb8df2376a7d2cfa51f6505068d28141233646b48b489e2a35b119c8c089c0a35735642478d64a33705048cd91a500c201746a28d6522d219544f1519b828234cc4f491a50922125c4d5919b0e1146a624b84911d59469e753849d1d6d46960a08d3313d2018c75b91690cf2278a8d1c8350f523cf28d0ceb3093e3ada8cdc8350fd615a2338c671233607ea8c2c4951b7d07ee02e8d3083f307ec0fc8736a3071cdc419514b80ba017c881c1cf02f127b64ef868b13c905062f7814100c601746ad8141230a122c69980b70156018402e8d611a8a452c29d848f0caa35648b48a07220627b422589b0a29705048c14fb58c3e19124f6c6790cf627b23adc6cf0d92165232ec05d04e104ce36e916281e30afc029875b1f6a452c3988f7b0cba196407880f304961cdc09988330e0621ea418c085106146361638822828345a40a050318df636ca0a0d19d232e461424580b70156018c0a0918d093a40c468c8ea71d6638ac29d8171233f45cc2708718a063031c24e848b016e02ac031805f1bde3a9c759815b0a76133c2718da5005a40c20a0c491092e3ab424b919d232e461424580b701563afc692853b09c20504717817122e61c620a0cd330916125c05b80ab230a3afc29d84e31b5a02fc26e8ebd09f202140308e511d82017c6fd805302b6467c233865b02823b0c3908ea4a33f4644503519d8ce2466e24b8dc0a3331ea4199467180c636ea336c6710d9219b28cbc063232546560d28718a3273a3424b8e9aa3233c5c384518f82b636c2861c54d0b86430a8c5c6fb22a546168c5849f230a46320a0c34b058e05028c6c0631d6d462e8c2918980ba018c6ad5187814613ba8c2c4950926460e02e8d64a2d31bd48b44391878e0e428c0c6f71b65215e42b8708a2ff02ac0aa81ed1a5d45be1da916e9a5f017c02e8d2e826b0eec79f4133826a04cc7c2517d821615a28bdc06300ba12d28bcc06300ba359c32d8d5aa2ef018402f805d1a8a373c0ad8e1e9b67018c02f854d0b2936be02e8d629a671bb47964d2f9b5e36cc697805f00ba055c6994db380be36bc02e8d3c9b5f36cc0ad815d1b5d36ce6d981591b8d45d605b80ab1e6e14ea8b9c0ab077607b28b8c0631d1d43ee1e090faa2df16ec0c781b4a2db0b7c138516b92e6218c0ea89489e4f3c9c407516980c6018434f8670a2cf1c642e291658b8e11528b1c3bf1db145861ea915f875e10128aec8591f5e21728adc8110bf1376e030805f07ba0c7c1b64d4f80c6017c02e8ddb1a9e056c710515980c2017c18b8368a2af0e242cb515587920d328a9c06300c2454630f866e8ff71b9c3fd8f54a29f018402f83d706c53cae29f914d1e563c7a8a6c10b21f1001e15f8006a2970afc4204f43838a071c7a151498d9e1b4c106514787660e9a8a2c5bb0375450e0f891418592093289ed097025d1e7601f80d300f51e0628a8482831303ac0c447578df21c923aac5a71ee109fe1c7829704fe061c00080090ead09fe3c0877f0f3a1d5413f80030121))) (q (q (ReplayFast.packedGroup 6 0x46a472884c508e23af46d684f9081a09142fd40c58712272a049c00701d206cc083848b00be017406280931a7e05e40df818909ea119423184f91ac221e4436813f1abe40c43b584c510ce1d446ac842b0076219444e84df1a590626062805d000e041c02f809302f234fc65380611a8a13ec0d9848b016e02ac0298189068a0d2c6ab83991aca123c6ac84c508e2357c696840d048a133c29d905d03620fc41cd4189909206fc02e8ca701d2122c02981890ebe033c0608d61049e34b20c4c06100ba351415f82c91a9a359c3548670812706cc41180c500ba329c27d81b3091606a404983fb0281024e24580b70156001c0d980c5035214ec267806100ba351407484fb0b8e1d3c6968035031215e4144876b0ee21d447bd8093018635343548d6722f209948a18d4285130174653813f038a34e40cc8718831301740d980ab000e03140d4848b016e14ec2e3874f1a5a01fc01a84cf0a32073c65380611a8a03a405a805300361f446b187c30b361c640cc83c1076a34e414481c50312352c3be877f03ee1db4005845f027d1f46003803501d206cc2bf82a71382254c3b587510126030c3bcc3ef0bf620443e8474f80ba329c245824f88e246aa0d4c05d0c0244746b1857f03c621b2062c05d194e13ec0d98007020e122c055815502ae34fc0628d59091a35840d481ed0c0618042bb911d1ac615fc4d2842b0216261c8b188d683530fec0f48141816e02ac76c853a818b017400381571a7e0554653848b003a0034062917322cd0316245800709f601740ab8d3f194e20b406283fb0e310316245882d03660174003810702aa055c69f81411ac246ec27a806100ba351407480b500a6006c0d4819907820ed46968d39051201fc01a80c5038a352c16181f71f0e093c80b8d568283017465384c51abe1d3c41686011dda44746b1857f0332050469c474f816e02ac3a7475380be37723a7d19f0a75091601a807f01d206fc44e80c10ea61d3c3b687330faa091409e44fb80ba465c6a94471816e02ac00684e30a7644ac4168718854f072c2bf813e836746240319193054e4624003806308e239f42458779234a0a9c00391890366018c24580b70156003441091a10a7644ac77641b3915a041c2458063234236942628159019202dc055806300c2014c7268eb1057e06cc3a187450ea240b427d8eb4898b007400684dd098a435422a44fb839613ea456c06300be37ba3bcd18900c6469a238c77900c6041c24580b70156007400684712342469c29d845508ae180c2b886cf04ca1912238c0632342171c23882df039e1c642979173076a05541bd806300c2017c6f78da51cf2393405f850288e3018c23888219b7646823bcc0631a311d7624e8d0e88e3122c0558063001a02941e0875d0db61b648d284711a1d1d76031848b016e40a48d042a7854e018c715450383924632153c2a70ce10e762dc84ea873702d41cd83e281e306fc06380f0854f02d4031806100be006c15381bf037a07040e18dc51bc637c41ce8503073616a46f68721078237d41448dd50d0a45a46e68a00873b0a9c0df805f00c6070c6f88ccf2312001c775805f00c60574063802f091602dc055853b099e37cc24e8de900d2138c3a28d6f0ea22272153c007091602dc05589910a760a9c1ce8ed9020e1c4c0dd439d816e02ac245853b00c6139468c87188557018c0308e4c854f37ac24580b70156264429d84cf2312001c0ae80c7005e018c153849d0556369a153cdeb091602dc05589910a76133c8c4800702ba031c017806300c20a9c6bf82aba2262272153cdeb091602dc05589910a76133c8c4800702ba031c017806300d21d0c3a287790ea222741538da109ba1d72153c063054e0e341ce8f751aed0a9e05a806100ba006c14482ab054e09c23aec15d018e00bc031805f00a601a43a187450ed23e2c3a8889d1ade368c6c380e91042209c16188ad0eba0d2427d854508261fea6f5c0b70156122c4c8853b2312018c6ddc4e3234d1976030865c93234624003815d018e00bc4c88fd90f0926462f79189000e057406381da915b020c0fb8730913b03040494841a23a272a418c5c5216520b600e800d0b7a227240fc6cf0ae91d2603180610df619ba238c48b132103c60ad874900d1025614f809480cf0afc064849700a60004397815500ce3e5c07884710012091c40f469b83e2092a2cec27b1d9515b6031805f0d9e1b242cc450380320ed47b841fb8fe61ebc19941418b5e16744df4007800e17040a08007091602dc05585c70a750506003848b00c60074006869b10464624759849b1d4e15b48b240078ce2017c0038841092e37ec24581410a06001c0fd88410922125c45691b50b9244746e08e7f106220b4776815b1c5d22b60308e509083001c0a0850303f617240318dbb1a322102416c4ff00a6072c2bf884f0003032415f87d50f4a1d0c000806883f7122c05b80ab0a76133c030805f00a620b424b91a91cfe39446fd84dd09c6032415f81cb1d7a07ec6d6482d891602dc055853b099e018c030805f00a639f46f78e4d234e03240e582bf09ba138c7588da503f713ec016874f0125001e281814103f6122c05b80ab0a76018c030805f00ba014c6a68d5b1a6a351427f81cb1aca123c32a8d5909ba138c6af8d2d105a030c00341fb8282017465385c903f6) (ReplayFast.packedGroup 6 0x1a3c53051ef8dda1c8a8f6ca5b0d1e2caa8f5c5190d2e1aaa69ccd391a5947a610b91e786160cb2696c5bb076a34b289ac42322694796346868f1571478e1078fb4a3c31a3c3468a588f1b14d4355421b8f1a086a8efc5ad0d8a1c627edc68b0d1e2afa6a1c2df1fb534e68d18d391a8647768e98ab7a3ba1a4c3488ab6a3bb2b7434a8c46a3b7041c35b51d98d9616b28ebcae50d2a313a8eac5050a221aaa8e9c68d0d161a3c5594d39804a009c69c4d439a8640442638fd91dfd47465328695164d471e18591c6a39f1a345ec4c2d8d1a1a2c6164e5785be0ac26d3c6751cad1ade35b8da6a3430be48d051cd8d1a1a2c61f51ada35a32428e5c68d0d1631228e4c68d0d162f828e3c20f0659471675384c6a38740442634ea78a0a3a9a0c8c55d032216b28e0c6cd1a9946f628284c6a3770f748dbc6f90e4d3d2e591868d1681159e7a58566a36b1a4461751b385f21aca8d6c691189d46ae2188f12a3531bec33451a78d222c9a8d2c41d0a1a131a8d1c5bb031e16b43629080a34308c41584845908a1c9a8cfc541049d467600389729f630c2c7d851978dee1b528c9cfb3065e0c2c5a746738df619ca73dc3b91cf546367718706a3170234767856f0ae2105c08d802aa3133d7438451678b86459a8c3c11700554616266852509dd3c562fa8f150e0545e601384cca11f170c226908ea2e70f1488f5167889615ba8b2c00712fd2526003894892f7001c4bd50a18ffa42828b1c18120e9450e2a08fd381460f046ead0310e110e866ea83a11fa545067b881b8a2730c2c19851278886357a84ec01d21390e866ea80a30782171c1d04fc99f921c1a889c10b1f7543b63458c809e9b3d343d64eeb85f20ae2758c6e50e090e867588ed90742133477581b9036e009c00a90cd83be04ba35ac6b50e05431e2e390b38782420a84ec0b70999422621284cca063171c41a883d0fd62044844502d81c606da814c52f0d5540767f086b0a02f1504186824f8c2a1b841274a038b7e280a7e9cfd30e520b541488029099a149483b83f09fa7144416b8fd2a023109420b86429fb3082c0ff86449fa70a4401484cc9f2f110c6e94f87884e190a7c1c20f0c8d369e38388350f521fac6d34f6b841e109c3234f1b9f621c22786c7ab1e793c1e89c84cc9dd7133400e91109dc7466441a45d78ab21b5219bc3370bad3b7e3f987d307d13b66757903c9d8715640a590c09d833cf475cd0ff07dd3ad63458bea9d671a2c5fc4eb18e4e3abe36087189d4f14443584e698a7e39a273cc2fb057137566ea85b91d4d375604684c309823aac05183c1031a3abc1488e7905963752757c01b03fe3f8415c4eab8b72063c753cee30b593a8618686150e6d39f62178f129cf70bd415c4e79852202d40154e698dc63daa72ad1a31da1394e227823d0c8d392e2968443096138e600388cc9c5308c43244e17846219126fac231057137ce003896c9bd71a2c60c4de98d5219aa169c07902f1081610282d30521378e37687269bab08bc15c42f785ee0ae26e2cc590d16316a6ddca4f08ce29126d3cf4b0ac9368e003897b0d1625d26d0c5c1203909fe160827e9b0f08cc8084d858aaa427a313c059224d0f3e16283ce812b1b8c3134037806e02526bfd1a9234d35de36d8e549adf0b3c7f14d67876a431a6b1c15d1fa520be066882e905700b441548238b6e208a44ec0351139357e2e3918682cb1bdc0b24d578b764272413c057104d1d8605f87609a9b0ebc78647c986321f226a5c3bd1b09199e34a866686e7047c1b94a019402350c0524d45999e24e26a1c013002a34e614580b9098d34b60c785ad0da60eaa667c081010641d2500c0ad015e0a2c01484c69323145c16b80ba908b1b341d2482d83d2394a411c18f0989208618f83648fa30f5c3ab47c987620e923e1c6f70e491e9619686bd0ac51dce36983688eab05740178f828e9f1bdc2aa85e70b1d19c62f390ec8c4f14fc2c2460b8b7a15c22efc0e501c2182a19bc3371e0d175e6b28337866e468227dc6ff0b1a0da2210c02d0841040e0818754898b153c2d644718c4e00aa232c4152029118e0f190790bbe053a22fc2051e35108605f884487e310841f1439b81fe3e7a1ccc5c11dbd0b260fe8256854f07841dd84028513020407781c51f09093e8c187048367196c8a0400780be06cc003824f092e37ea127c05f00ba34d2122c5c7037506a636286c10b3106262a085628283150486640f18e761c22062c1bf019a1e92049d1a508e1019e46b846711c5001e0d988230366019c0038093018a125c71785ef005e03c2062c00700ce18042f781b30126056407480c5039613fc2bf82a70ee61f242eb40c58366125c7604067800e024c0ac81b309f6019c0a085c90afe4474062886c828306cc03381890126001c0ac849509f6041c02f805d1a6621ec0bc81cf0bf220543e981a91046122c24891b5028106a60e783fb12ce0fac1da8943078a0dec48b41899a6627a2033c1b303120174003810700be024c0ac887102f2073c24580b7015619c429d91a909c213144288701092e13ec0318061003a00347288ebd09f210348b489e308ce46b489186e108b21aa438190831cfe20fc1fd80670fa625640e483ea8313122c05b80ab0ce214ec26781b3012612448da800702b2125c24a810700c2014c384883d1022)) (q (ReplayFast.packedGroup 6 0x63c906420da19a4bd4972819d23ba1a4c345820d14ca2b94564920d0dc614fc53c8707061620d43d488290c6a479a97cd1e915954bde10691dca5c30c1429b86aea41b0f7437c91bb0e4a1a942f6420da2761b1c10650cd8d264832106c18f0b764b841da929925023c3c1d5923d08be004c10590cd04194bd636e819d25e744ec8ee52f183aa34fc0ac8dc8a5df1bac18587e6a5db1a9c17992eba4d202ea8fdd1fb190d490e18f924310414a061da802525014016375900523cd20260468808a5d30c2c085832e956f44ec55b481386161bac40952e7830206d2972c19d257f4afc8ee50ff9e8a43fc19752e38882493a970c5e9098216ba2afc0290abd1fb63f68f46a5bf075450a40d5831e035296ec1070ad14b6e1c18596a5b3172c2fa52918d66099c258528d836a06dc023812e833b0ed4953819c8b171b8c833419d833a162c8e8419d876a420c18c9291033a4a3296ac3d50f924b5414552d788ce3ada96ac0b905ae4b4a2c4c5890cdd4b4e3e185ed0e514b462ab9196a59f155c36a52cd94ae1a3c58b52cb83aa17d2964c129047e0d022c5c32b0b154b1e02581b8a58b150c2e58f1e8b1734cc2c552c38b76438a960cd910c8544ce0859132a57f0ed495ec5c721c53ca61ea8f288b17162c2dd83b521054aee28784c6a3eb1c1c462883f020e1f4c8fa81b4a57310ac789458ba4c2162c8e852b78a3217242f952958d4a149c355458ba4c2162c8eb5265829249ba7b2c37b1ec9162e930858b24c93dae12e84b28b17498494a8f6b076a1b642c551a988f646a295ac1d507dd4ace37b926a854f0e141534f6ba55e1b947b54f698dca3da2958c5c91ce94a5694a91e0a55f4abc34a868d14f13dae2a0830b0e0e20d43d487eb10520cb40c4860f1ed54abe5b992ad8d1e29b27b4cf6903111dfe3bf800a9e2f3c5c38351e1a3c21a543468ac2a3c330bc3478aaaa3a347848e852ab802600a422a458ba4de497437c83dd063e46ec3ab86a51e4617b42c586d4a4cf0114138414182824996933868d0d1e2aba924d26524914aa611b86489aaf179c6ab52a78b8e420a952c43d0c8d488e9118c82a5470c2c372834c9db33b6463252a192f6001c347888ca53f001c431529d80ba017c0be4287864a0e92106c01b041a0a1c05d529b8a6613aa94cc089004248f294bc6210c851e5e6ee8e431aa639cc6dc8e85058e0d2c0ac80c90f2d4a561da92938b8a420a948d23d1fb20eaa264c4c9251f143c28891eea51b08d41a0528b8806099420240d5876a0352944c3a70752022c19252878112022c1d45285815207b48225283876a0c940159281831648f293fc3b524be062c1da814f24dd49f605785ec864b0c94193802aa4f7022404381b8a4f31b943718b569e530ea41d3808b0d9a3ca28e0d1c124d549de1ea840281ab06d40dc80d503d949d63468b98a30b4614276527385960a2a794c3d51e520ea4938c2d70e4949be18f83dd0df2490c1b6526d874a3c8c36a526b87aa1c9a8f2c417098d42862e590a11d8d475e8f291d6a49f1714927526983ca1012933cacf0d2a30ea7a7c53d0d7a3d3a932c68f0d1a2ac2931c66f0cd6145424052618db244ea8fec4451ba53d3e7a785748b4706042d14fab87a23eac37f91fca4bf0c7c1ee83a6a4bb0c7c1ee83a4a4b71f341f752598f520a848f35257884a190a92ad18906653bc67788598a4a72e4c3488b72a4a331d43498ac8a49f04842bb524d8d22321a925cbe50d2a2a6a924cc410d2a2b5a923c44b0c8549163498a9aa487117c1d240a18b86028422684eea47b0eac1d382d50515427618588c4832348f4921909d0321462e28e85f2a13b132c2e28029213a00548c5524383221b6c89d50e78b86112c87352419f721c1a91fc1071e7948f64118190a477188c1128644a473153c2db856e9dc71c1c1078ee2a46b1a345b752278d1a30ca808c54315751cee39d87049db31a3c5624845863e0eb21d0c2df23e906460c89011244e171c0c892270742427442283b51db1489e91a8191244e2ada91bc53f18d548d691a8191202148d60c89235074248e484e8845899a00a420b92370d4e0a2c1da913b108a1b1c89085331ec548de91b8722a47340f491bc6c122753d8e2e38f628743064484e808d0766171c1d08ed91fc148d60c884c91d4e0be48e95233886210bc606522da45a31fa918c10b0ac948be2e08604a45b1a4461d522b85f21f8a914c05108b1489e26482f91d4d3b360e78ecca44b0c2c4148f5aa4471a3c56843a187423662910c52d1abd475608586b6a02340448ea84cca43f1b043618668a437119c33c921aa43b1a3c537521b8e0e20ec40c865e9a731a2c69c52198c2a485e18586e90e6d48563498a64a4270c1435952119ade1ac2907c68f152142663248645089e42627edd20f1fb61a4c62f520f957e48363458ac29f973f2c359520b80364442904cb470d1e299a903c60f041e1912902c2171f633ec47684fa786163e9a8d1c305017534e63478a96832334e48d184c10b7206440c78d2d0b5a1b4c1da83a705aa0a2c009801b219a44428efc3b5031e477a866c09b036e43340dc51fd88be47f2899d1332299480e18186b0a40314bc30451ff8d1e2b7a8fec377104147ee3478ad2a3f347c48fbca650d262d028fac1cf07dd3fa61828fe8a3e714b435551f18d16) (ReplayFast.packedGroup 6 0x4aa29a5c3250056044c0c58559264d4d2637e825524c54d1e06980a4a68b188421f864284ff030c13f53438c9219143108454a6831144954533f84be0db299ec6d10d920d9a4cbc5c5132d39668c78e5882cf16ec0b3505d877607a482e533b801a007422a4141906a05048f053398dfe05242ca47879f6a187c12a9337046e1e1a99bc6fd0cdd4cd636c9333a14e0672998c07304e94bde22892f6a65f171493d812125094cb631182290c893f667ec8290a657013c097416782ce3bfc01553298c461912944c02b03164a22993c14702094b3e37f92cea64b0adc15c82ed05214c8e09081e30c0e06c408185709c630efc0dd81b7023238c2990c68d151d4c7e09090d4a63b0a541f4518f8d2a1a3c5d74e5995161a3453f4e358d2a1a3c5f24e31811200aa6c9c08901160eaa6c5c08d231d35e66bc8e591b260a6471a4d799af20a5414f8d8a9af335e414b8e30a4170634905531b86320cf28c7c4170055132e2658621082e191a6dacd3f1b6a463c698531981d204fa69fcd3f1a6a05746e44d3f82ae056469f5317829e0da23d5c7ab06591f1e2a088a0879f047c0bd40eb81d640943e383cea62b144c24150479c5e359473f8dfb103639426adc48f1ab51e0682387810d5d3bfe2dd8efea627051c0bc4eff8aba063477f9237a57616c277fc5bb24e216b4263818d1dfd3fee7fd923718ad4c2635993090d59175e37f85d6a623191436886210c460d0408c802aa61f0c6c18e802aa5ef0efc21f92f6a60f0c849834fc580963f12986c30d11414c2e2aa9270a613142c29d5307864600aa982c5090a754bfe7388ea5071e386a000c05900014bde096811d823a0d0418d802aa5cb1bfc2ac83230da936762e28d9ca5ab170438c48838146220a95fc11f06854ac60278455025e0c5c7c752998b82438a07ec0fb01fa1b52940c1df017549fe2e384eca4e316ec2d5526f861a0c2c5a64da1a0f202ec04c8da0a41715742d64ef58cb21cda404c09905690f4e1e980ba8bb70f0404c82fb056912fe25f8ef483cf06742e0852f0c1a079c30244bf9dde12fc77d41e7833a44ec36385db03ce1b0429783b523f6178c404920b032e3bd291ec01f1e49482e1d3923d24160eaa932cb5d146204dc5f9525f800e2232921c18f0b61118e23186db25e54816107826ca14f170485350058c0a18342f190789f5b10542424fab8a6a12d255bc37f1ef9118e34584630d8e2ada31ac1371bb9118e8028fad24be118c902868b1f561504349863514c93eae7d58b38a40b118c802925f0d162cac561920516f9118e0ce9281076a4a642e0926f0df2376c8dd91fb08c6490a92fc19d076a49662e0904ca41b08cc19d50d9a1b21fca88cc43124193fe67fc91189e4b003c097927a8bb706741da818f0bb6006c91e45db8b820ed40c791df074e0eac79285db2221490e832860ca41b10bc60751fb87be1a9c39251f58b92465e2e0907f0e4540462a09010a0cf1a4c5335005a57e4bf27fdc5410a86314a298c3df24e20e92291c5310a4602ea7d6c19d0b8217748ef4f658b8a15c20cec19d1eca067410586db2276474a7d5cb87240a2b3a238c62508e13e7e2208ffa8c5f1b943174f6584161b6c55b4c678dc6319c6a64f0f839e3eb2633c18120cd2afe1bb8fa893eb14b47b3492b925620ca395c217061640122c4c1d5026e371a119c223046600aa2abc6fd04aa189423a866e881711e43374379870a3df2106c6ff1ec9082e0ce820d23f64b94106819d076a102c79483d5031e155c10583790b1235d456e8acd14ea298456d85410c2a48921bcc40b1f560de22c4c3b51e5202241ea91dd0d1e44ec4fa86c10e4a1a94976420b87aa1b7418c87c925aa117c0ff820b1e020d041b781070e561fc441e87070dbe1b8c37086e524d61c949368b910b122dfa395c56521f214f42a0919718cd155e0ce820d157d102e972820d033a0ed455f840b15ba155c53086b70216285497b8acd0a821cac53a926524191cae7689225106a185433f87fd15b64ac42cf4557833a0ed49218319076a29d476888350fd61ff47cf8acd0a824bfc2b28ac7020e1bdc19e83411e1e06047a385c90e56172445485569f3f0c641da818f1aae3c3c93f8ac688174b940ce820d157e0ed47cf928324b21a3c5a089f313ee31fc35b810b1496102c5c9926525e9102e2a086b7021204343728ed10616489441a883f23ba1ea43f587fd0fa6171c8f381890542084420583ef07d247d439981d703a60f240c0872f0b9a3d1a92cc3b5031e16ec6ab925f0d1e2d0463a8b930dc63b44185883524b247d2941c68f18013e7e0ce86dd0d1e2ada395c7c920e61caa2abc38106324a041da92990dba3e7c11182332506155c20f8598957f2afc3478c5ea4870f7437c9242a5cb0834972819d26032b7c3478c90a5ff0c6487c8fc1020e06047878340a4ff0d04866c10721f108361068d57076a433498092ff0d264c1c98286b7021649fc2a0868b1aea286457092650c22489453c530787ba4c1493f85410d1618d653c830b244a18d43168f1aa60b1a2c53253038d3e39d43568fed0d554c0636e819d0d162ada97ec69325f94bfe34992e525fb1a2c572524386e2490a317c30b0e6e22843178833065a18ec38152258dca489297dc69324ff1a2c567437987aa0ed437c927f06f2490a97ac3b524be)))) (q (q (q (ReplayFast.packedGroup 6 0x196c32c865500dd175636f86f511c61be445e870710661724031857f026e21642ea8349070a256438e87370cae3a4a2eac13710b20e142ea40678e8e1bdc031806111b6393437b874711b61be445e88d70dbe1c1c41987b100ce1af42be835080cf1b7c3a380030dee235c37a86f9117a019c4668707107a204441987f5106a1fac02f805d1e3e21643c188d521f217d408381cf12191e0e37b874711b61b2c05b80611c9e1edc2f688cf247211143c148db8df222f437a88e311ae1b7c02f88db0cb6196432a8703106a20cc037857d06921cda46dc6f9117a1bd4471806300c2017c46d871b0e3e37344acc063026e0d2c42c83851d01236e031805f1be245c409b838510b11d1e3a38d3311d91d1e3a386f711b61c3c37c891712e6272c4dc86df00c601844ac8e4c92e7272c4dc805f0032003443d812f026e042c6d849598a7e018c1c2895921f21fa43f987f50f5e16141a58e811f660f544a1495980be017408381e102ed076606381d900d73e6c03547478e1e1bdc4e587470dea24d62bf893485c30e141704935940e018402f8dcf0caa37ea3a3c6f711b61c3c4e580030df2245c4dc8747101a3cac18585f512b21fcc3d7832f039e21ec02f805d126925660e78f2b10f6017c02e90f9126b041c48647479e5621ec02f805d0fd643e40838746921b0e140bb48dd884e12be28c84ae91b71b0409a48a38b6e3c72438c69113f5214617e86b2900b111446787838d2223723bac1cf24811d1e0f081788c4f1bdc031805f0aaa1d1a001c06300c201740038973096a12cc313852d04e2263400189c1003a00348c0845b04621a5445147478bce1662313c2f91146001c4b9806300ba12d429686951319000e4f6800313c61bd48a945d580c60184720857f1c89000e69989e90baa24343a3800311b60c2c00389730eea277c313824f13c91dd669989e90dc61d1c2ea890d0006236c185806100ba3e64107821704e20be4451400380061754486813710e2018402e838104e608d411689df0d26228a3a3c0030baa243409b88711a6627a4030805d0cea277c3a388db046a0e0413947478baa243469989e90cf225cc33a89df0c4e15e4371830b0e0e20d441987eb2592183c39b46278a7e150c4d592af139d17560018d3313d21b8c2bc806100be01742ea837b06ee0dc4003887112b2236c4b98ed3106a20fc3f587d30c4e19d44ef92c90da21b241b683c307d20fac16f81571dc609c2313c5d51a6627a41bd88711da620fc3e988350fd61ea41bb895906e2236c0038973015607b400186e30af2018402f805d0c4e1d1c1e19255065e083c184827106da0be436488a32592085c4ef474782b2055c6a0462780c2017439d83eb05be055c138820f24a917561a382e100c2017c1b183c300ba09d416f857905f2228c2ea869313bd17564ac919d1dbe4b221a3c06100be1b44364836885c3018402e830304e90776186873683a300c4894905282c3032c067816080df37fc38e871b1bce37f41a3857b1051000e031805f1bde1d4c001838111b60dec486830b070a2564699815526e627a4371805f00ba34d47d3873f03e200c41e4806f1bf5000e3a9800726e634cc4f486e30af2017c02e88711a6a0b8469f8dc91b6a031c001837f067225646e58ed303a200c4419806d0fea04b43a189ab100a14fc7dd858309fe1752001c05f00ba34cc4f488710af24dcc3a982e11a7e1b8c46d8003071623141868ddb1269000e02e805f0af24dcc3a982e111b634d46e480c7000e214402983e506ee243431381c1058e07743c287830e8e3e743ea806d08d6000a313c30b1a661cfc4f442e180be017469a8871000e214405b80ab03da0fdc1f2837f06ee0ffc6f288db121a375c1a382c701920b846d8810b005e26ac03690d50e8e17b46fc84ff0c4d0b860e781070346057c6b8877505c2363a9bac05f00ba04840bd537380be01846e753718b6e1c62887d10f00d94dbe18883c506994d7613c82b0a6370bf435652c99382190c21384451e2626aa867d0cf10694afe031806100be1bf499b86d106d94abe22292389d73055c75c527f814649fa92dc3bf257d2ade1db8ab6a48716ec9214f9f8b863e7a061c3bf259100de0618036a41716ec9054f4387624c6a0b2c5bd02c91d7e02b875e908706f47a141b38cb6210c0d94eb9837e4c62019c49b006601aa001c00304990a9675c8fb285470a8c152925a85d70bec17580ba96bb4abc5ae935ca6db189424053638dda1c8c16e8de2a55f4d8c2678691255e2e4c9b5c6d907314da6020807aa1e70ef48795367a60635d29b2c643247636429b1c52f16e54d861de8718a6bb1704306521181c63e8a5aecb5d0b82245448992110e461c9c81e82dd0176038c30252118c02178c5ae891512264d749088724a6bb178c48a891326c12d769ae86ed173207a45ae86df039e3f2416f93630e5218043585363922a244c35293618d4e41e29aec6ed173207a45ae86f5172e073c1e1871d26b94d7e7de8704a6bb3ef47b0878d16c541f6352907ca6b713042d54fe385a23f8a9acc3d9017549de1d792768d3b187c34e53579b72354c0ac8ddc9cf3026473c53558096013c0d85353810e02342764d7f811202342d84d5b9afe35646ad8d64a6a3052c2ca93150b254d3e1b3825b06d9175e98385d6a69b05141b4444f889e) (ReplayFast.packedGroup 6 0xf8a053c06300be3a342bf8ddc80e334cc4b3406f80ce01c4463806f0b921b7c36480a7223a254c37c88f91f62083c38388350fd60c2c7d888c5020e034486a894e81a33c4c213863d0c8e256a053c5c90006018c02f89550b9616444a9407180de172400186df0d921b2c32b8707106a1ea43f586f901aa01c42e5871b23ce152410789a50312109c31e8647138501c6038806f0006195c00380a701a2035437c86df0e0e20fc3e9883d102220d43fe87eb0d9a1b2c02f805d137e242c4b8830b118a041c0bc800300c601740e783eb132e17642becf1311ba17ea06ac5c92239034643785cb01a9029e37c86df0006195c383883f0fa61c04033806100ba05540ea83ef05be0e2c8bf8107240a4632038c5bb0dbe000c32b8707106a1eec03785c90d96018c02f85ad0302029c0e181d503ae0344038857d0b221a1a2bec3c50ba901c6033806f0cae1b2c2e485ad0302029c0e1800303aa075c06883450e0202d42be838b21460f8c42e83c500e115f6001806f0cae1b7c36585c90b5a060405381c303aa075c068830b118a041c8a540d180061b2c2e486df0e0e20d43dd87d90f52014c38e85d10df2216c06890a3132e23cc482857d061a17547d783c720ea14fc084810d0e5e07cc41486170e651c7637c871b80c6017c2c88908814f01bc05386568d0f428c4964661841e09c2068c6f51221029e36f80030e0e20fc3e983ef107a20442fd80d100a60fac16081cd09ee1b2c2e488350f761f642d58007016e007405384cf098d195e03785c900061b2c37c88bd1da220d43dd86f711ae172c46c8657078a428c4604657a14616ec46085ad06223f7a038c06300be37642bf8e8080df1be400186df0e0e20f4408800700de017c02e80711c7223f418588c5020e440c2fa4411907e1f4c41e881103ae17e406883ee836703a42a3858280e3000c36f8707107a204403888350fd601bc36581b30822265c46a4501849219820d9c0030dbe01c4365806f0e0e20f44088997106a1fac031805d03660a2448241b380061b7c0388707107a204441a87eb00c6017414480030dbe01c428086cb00de1c1c4cb88350f52479c107883f0fa61ff4366806100ba06cc2ecc3c3078a249c1da83a70302063c7e089a88afb1c1c41a87eb21f2231418589048a0301c4037800300ce1b7c3658501132e253a280c9490e0e20f440888350fd61046031805d05133c4c46e85f280e3019c37c86f70dbe1c1c41f87d3106a1ff43d486cd0d96018402e88d712a624248f3820f0a92269403881b3a2da0fa2038c3c3078a24b41da83a70302063c7a389be80df1c04033806f0df20e2c038917f01ab1bdc436407180de1be436f81070dee235c84e890880df1be403886df00061c04033870710661ec41c580ab03da018c37a81b310b2218443c885b00de0c2c38d871f118a041c06a885d078a4dbc744865b1d0103562dd80d483671bd436f87010e0e20cc3fa87b1106a1ea4003838b0d9a017c6a78d2f020e0a240378fb30e361c7c0d988f305c3063c1da83a683670c2c09b8f1f066237841a885450a0207c40d9428980be231c2c488bc80e315e403380ab03da1c0405b805f0bda1bd437c838b00de22f46ef813710b101be031806100be01746ef8e8f1c8a3554712857d02b621e432b885a80cf01bc3a3800300ce1c6c36f8707107a20442f985192405019e3a3800300ce1bdc03786c1082201c40fcc5bb1e3901c61dd86df0dea1be4383883d102220cc3d888350f761ea41f285d907861c742f985f5019e0b8403887fd0f761b7c48488f30a863b1c186901910521a1c4894071800e1fd43d887fd0f761ea4029830b069a0d3c03889c7127a150c7638fc11f663ebc80c858103f2103427c803905860a22038c80702b606fc7e38070900f018c02e8d5d0cb635a2170c3e500ba26fc485893106163ecc2ea834f1ac604dc1708d548bb31b7c383883d10223c3c2fa441180de019c3a386f70dbe1b0436680032382060420885d91eda17144d48c6713491f76840819c8bb31c1c41a883d0fd61ff44088f470bea26fc0e7914d24ee0b861c2886e80df019c00187470dee01bc17085d88fb3333c851884a8a93001c4b787b7130e152491f85728a93001c4b784450a911f1643284450d2221ca2ecc6f9077617643e289090b96242a3e2c6df07761764360878310da26fc889813513491e0e2e5813710dd176636090688bab0c341c9457b8aea110422289870a931a444e144118d96428a1e6c10b21aa2692037c0670e8e1bdc03786f912120c2c37a89c707ca1b7c383873f106a20cc3d487b106a2092412383cd0cae22b21e6c1cd000e213c02988ad09fe103c23687d90fba1f1440383cd0bb23ecc7d7854900721cc2037c6f90dea019c00187470dbe172c2e8857b1222274c1858ed30e7e20cc3d88351082214fc03789b088230b1c3fa80070b0a07e439b8411209515ee00185cb0e8e172403386df0af61c1c41987b10fea16142ea830b06a2195e32c92248bab1b7c37c870710661fd42c2890b0baa195c36f8ef48caf018402f87370c9a37422eac6f90d960c3485188f28af7018c02f857b1bdd01be36088a280cf000c37b86c111ae019c2e588d900de14fc45188d480df1bdc46b80670e8e1b7c030805f0e0e20d441985d51b9e1fd436f85850df222f437a88e300be)) (q (ReplayFast.packedGroup 6 0x1adc55c443988f610e48ee446980a2090221ccd3315720cec52c861f1f6a19bc107842584aa3ec4536433b86764b6c55c441b870608d481d864487eb1b44322433b867629b41fa8ab50cea19e45598a9d1dd248ec213844908721114555841b084a2ab21e6c381079910964498ed1106a1fac0c48167155d106e8678ed088271f4c1f6440d87620d021bac1470b290cee19d8ab90de60dd219dc31706e20fd419d8ab487eb1a748ee437586ea1c321f9c62508fa19ba19dc893112e1b8433a867915662a7411a833b067e1914324923b0e2e041c6c8844501f22aac1d38fbb155d0f3611a923b1dd2191419f841b009e045401543a78d9e16b42d8842525750e1e6a185fa869b0edc1a64215842a3eba1b7c36f1ea50d361b7903885570ee417e84048513179c98541f58cb6194c74841d9a39646b20e8cfeb0a0e163a0e0c2830339015602a8fd482c313e4206846c8277129480d413587e61c62053c5b7098901be16f920480a7014c436800301560184053813512a607b40ea8d4f1c4e01bc70e4135814e014c436805f00ba04d49ab41398db63cfa053c05310da34cc4e588d7006602dc030805f014e04d409d87270bda05841b692bf0612271c37088c5021626942dd813882c302dc053803300a634cc4e5813b0e4e17b409a88d712121b941dd85bb02c224b40c783a70d8e3db20b0c86d079a3e9209dc9cb11ae018402e83f507ae242437286611f4d04d600c800d025e466c09a40a78006014c4368d331396235c4a9838b1bb624b4186813b020e3e9487f86e1014d04ee43680ab03da017c02e8db48273001c4b7806100be0db4369857a814f0f0c95f89c680df19548b489c680a734cc037813906161bac1a28007006602dc030805f00ba014c8b2884d10c63b4c09b8835106620f46688d351b9e377439f87a90fd61fd43bb838b078645341dd872712da17242f690d50b0645d408385470a8a37dc198816103a1014e001806f0066018c02e813b026e21ec769883d1022029c0298289096a4adc93540a780de04dc43d813906161bac1a280b7015607b41c580a71d3217b44628289020e45ba09dc06f068a017c6ee838b00c2373c02e8d3500c637bc09c830b0066000c6fd813b0e4e37e41e183f50ba6375c39f8853107104ee031805d096a1464037834500be37741c583e51a6a334409c830b0dd6001c00180b7003200342e485ed114604bc4b98db10e7e04ec4339241021a07040ec413b9b6a3b4c0e7915b107904e603786eb068a00cc05b805f1c72216409b8ddd1a6623b41c58ed310661ec43fa82ab0b9217b478f853d0a7e2354234923880a701bc09c813b00063b4c41e881110661fd43d888350ffa1eec3d48859061621243758033016e014c2f6878310de1c9c93585431d8e0f0c42e915d0be617d4414858109f2104c9519019079207d406782c300723e12155c72724d60f0c4608311069d01be00180b7015601bc2e485ed1a660aac0f6834d10b6376c144434d80be017400c800d1a7e36d409792390a9e0d346ed83871c7211a63db8804870f0e1c4b3894303aa3d347d943879da60f2441e88112596246a1a6c38b11f2075471142ab80de34cc05b85ed055622f442d89171da620d43f5914d120a1b6c451428990b221ec144885c85570ddc8a7406f80de0aac00180ab08d20d3445e8e3d118e07b40ea838688d300cc234926b1c7a23ca234c0030b9602ac02f805d003200340f68db5025e0e1c0ea891b104625521c3c06300be11a21a6c003014e00cc055806300be01741a6838703da34fc1e4896703aa11a66e4857f1c550f263718fa4870f017c02e8e3d0e4e245c1fb86e31a7e3e921a6cde307860d341c3837d11f10d3618680030156017c02e83e521fe07b497842ab800601bc2e5885910b621bc6ed885d051234cc43d4289861a1b8c7698fa5106a041c3d487eb21aa3ebc433820f0a7e3c4c414863d084e183c124c64710e5034622087c480df000c0558d3300de21ec42c885b1da638f46ed8835107e07b4430885d0f521f4c2088faf00c2017c6d78e4f1bf238b440d8fcf078e0fa2037c0330156017c74c8daf1bf2056c71681ed07ee1c9a033c441088a21c44cf403380ce1b24365800300de01c40688d3311da162437c8917051215244cb89b90066073c2fa85d1101900ce69986cb0dbe000c03886f5140e1be48b289170616265c4dc853f02aa11a4235848b0af2214c364806100ba014c15581d303ae17443d987f7101a17cc019858302720922019cd330df2245c42986df0d9a02dc030805d00a64dbc1a6894307860f241da85d90faa0e9c4ec85ed0e8606046a380330fd909261858249048e19647c286bf114200f486d45d98d9a1b2c0c790a3076a41b22e8c7a90fd6479c7898427041e18f432389fa855714fc18585f5101a203c40a87a90fd61fe43e991e7065e3c4c2c181b307de0fac01e834b1a7620a406482aa8a93245c00180ab00be1522144c06f1a66019c37c86cb01560a244cb887b03da0e2c6a7428980de034469991650b12000c36f806300ba26e429f85810fee1fe43f5880f051116260378d330dee272a068c06f0b92034437688408a9321ec0f6838b0b110346376806f00061be437a85cb13b2172449a80d08557186488740d180c6017c1558def00de245c1a580670d9602d40318ea32146) (ReplayFast.packedGroup 6 0x49621b7c3b707620dbc0d384d691b70be412048d9811a021c27544e9811a021c22184e882771bd430f866b0db202a46e98fb50d561ab412d84a5202604ec270826702fa46540bd48cf8166008c34f8f8d0d5614d424043b187623602466c6cd0da219a2460c8c1118f0be4462c3c1216123066998d6c915b0f04822489d913a225a451c2711f6a095a0a6c0870116053244ec3d505ea05a2058c0b102d20f8a422c08b01120f744224897810e022c438816907723542438c08b011221c244ac3b920dd2246045808906ee0014438c3af07510ec6045808907624342194c029004e0ca2431c22d24b5207e2e1844b103e42ba403c3c1100d214e1de822d0561213e2f38ffe908332a44208d228ec33f0c3b0484d811202ea425ce5f02d1210624a8d1c90733f7433548218dca3e448f34815a0ee0672403c2eb25d5201617c8ff48ff30b7490847f783d2181a3f6c4e308a51f961bd8d048fc741f47c647d98dca4d7a3e2c5eb207907463a386c10d8a074405d47318a721cc22c7c6ab1f961d1c36086c51df202ec28a858e8f6f1b6436d8f948f671a4460747878a2a1aaa3c1c5091df11dd635386ac8e9b14dc90947478d821b1402f80630b291d0e178825304e91d0631c86aa8e7b14dc35946a38d464842398c1eb0c191cbe38986c501661c766bf85ec8de70c3413d83968d7f0dfc7d44687878a3b2c1f482791cad198604c82b88b4b1b6c1e08f3e8847108c2d284cc8cb303f4015465787720f5c83745d78bae00aa31cc5171fc518c6137827100f20e2a312c54d2671030636d937081231b8c2e58f18806b00d406080910d2a22722e9c717056900fe01f93468ba3012486f45898a9a427a2bdc04f0add155e1b89038817f1c5438981b480db02fc036454985ae0a422a3c507090d148676583c50e8114369ac87268a0b170c2bb44f38d7a1612262c60501c6181a253c9ff1176085c478447d9aa6056c6ee413f81de04fa23dc3bb036d11de252846488e714148f2439386220e4a236c083010235ca212c0dd0d651076014802706523e3a07fc0ff029d0d46020812e80b3143420e848880af015c02c835086f31e74136433b8eda1ccc2a2931882cf16d42ee85ac81f705240be40439a662ae407d8aad0dc60cec52c8043153a19ec33c8ab3156a374c30f8fb5041e3e9c5369349268a1e1a021cd33157203ec5568043151e3b4c41f87d302ce2ac41bc82df07de073c2e090b686f3059c3f18ab082cf0de40b38043084a34cc55c80fb155a284c5478ed3107e1f4c41e88110eee20d43f5833b14b2122c0ea914d1e8a0fbc55582c108da4b6455785b70aea041c0b1803101923e4c036446d82ce0de421286cf0c8618e455944259a662ae407d8aad14260cec52c86e3231a041c0858aab049b17142bb4043867629646998ab906f203ec5568893112e0c0c0218ab30db2190c85e86490d661b3c36886c9041e149c29b8ed3106a1ea47d78a7f1e160f4c936404386060cec52c8d331572059c50980fb155a224c44b8675156a3b4c41a87a9049a29b41bb82550dfa155c13a826f0086083c9838faf06ca0f4453f424d9a662ae433a833b14b2109410c82130c6203ec5568137067629641858d3315721b8c44a88911da61cfc41987b106a20b1c1268793244a15142a38730884b0cec52c8d331f622ae20b3c3791a662ae419d8a591126225c03c8167151e0c0c1c2827504ee083c2368ab30cea109455a446d860601e41c2827704ea374c85e846d05b60b220b3cd3315720de419d8a5908e629b47d8820f02ce192455941679a662ae444988970cea059a239c33b14b203ec5568d3315720de403c8ed3107e1f4c41a87a90dc6224c44b837b08e62acc33a8ab50dfa09541398275041e0b7c7d783e914fe0f0c410447386f601e432192a92476192436886c90c4200ac1078145231a0d9c08383c31d9a05da236c07906f60c0c85e86b304ea0b6c2938f5886f334cc55c8379156a19d455984451556109c07d8aad08d73c4c21cc73d1da50de6449889726cd0dd60f083bb06f103ee6998ab901f61bec55a867515661b24322820f0dfe29b436f833b1f4e296207dc0fb1a662ae454e8897112619e40b3d367156903ee6998ab91126225c21c8ab50cea1b84559923b06ea11dc239816700f211ac55880fb08f636442ac846c88f701e432192a90d9e00ac236c1470b2605e42e4877481f7059c1ba84731a662ae421c8ab50cea2acc91d8893112e03ec5559341230d11ae29a87e31f96468a07dc16706ea11cc6998ab908722ad433a8ab32476224c44b80fb2552044c01540fb82ce34cc55c8439156a19d4559810706ea48ec19d8a591126225c2138d911dce15640a380fb0b2615a43f987af1e7a29b41bd86ab0e4242a20b3c37508e611dc6998ab908722ad4370867515661b6491d833b14b2224c44b8a1308d62aac085846d084e11246c8847b01fa183c0b39333155e29fc2a0930c88f7129c7738db91a6236fc23d8db704ca1aca23dc0cb091600c403691c30e9a36f43f284f30a4111b619d8a59142611ac555810b1a662ae4771864888d70cec52c8d331572153422286490ae6083c083918c86eb34cc55c8439156a19d4559923b0676224c44b8375142611ac555854d088a4d042ca857301ee44f21bac079096636442ac837488d70cec52c810b1a66))) (q (q (ReplayFast.packedGroup 6 0x209c3f588e711d623a410585c90bce17cc59c851903121acc7e5842712da12da105c6f70f8a3d04391909f0b261a9c817820b1fc21cf2474c53d0d9e43a2472c8e711d64d9a413c8e711d620d46e787dd9a662d1c37087068faf14fc81847d58b761f723e8c3c50fed1bc62e38d55013641f21cdc6f10bce19c46f1839b1c151da6225924e8b4f1b4c365926b0b4e35323b1c3771ad9057e09b815e89eb0c1c39e43f7898a2cf41dd87630b920fdc59985cb167239d471e85bb168a2bbc8418b410c221ba42dd92c30182477c5a38b2b15f614fc18891831b4d0fde1dd88e711d60fdc27a47638ec60eec27a47658d3e1f423b1c8eb11ce1d8c59983f787761bdc3e2876507ee0aac1ec93591cf2176c0ff8ffc87ef1bdc3e283bb07ee4bb43e1476585fa0eec20090f503ca4d623b1c3bb07ca131459e870f168e13d42d280cf165513d653291d10d26171c8418b40891b3ee4769440983fe15220d9c5e9207900ee5958b330a7e1b8c2628b3d11ca23a45868707248220d4419883d03aa075c0e987eb0f621fd440890f91e26160c2c081b30be600ec204810f09ea1d8c3eb87690e5a1f542468827048e0c4c8aa40cf8a7e1b8c3839241106a20cc41e87eb0fea204487c8f130b0606cc2f9803b037e055c08780cf0eca3f4203ac0750132039a6e8c8e711d619e46e7d367168937361e090e29b97110c84a492b8a3217e23fbc31112311f8e49587028b43150479a85a1020e4b9a294c5c10fed13162628d33168d13162948e75168a372c58b88e711d6373433c84c50c0a1f8c599854725ad37366e58b170a5216f42df85b516562c9c59c842b03121fc441e8f611cea2d126e5c5350a5248ba6e4c6db21e136de2df92008a5336dc475852911ce37247f0853920fa1ab26e4cdb70a5e47426dfc5a523a136de2e088e711d636da6dec44b1ba519de30886770cbd36de3a0860c9b3f399c6cf82971ced36c634592449b5f1be498b4d9585720acc1d985488e831d043594d8f85b2095a6c2c68b154d35b66b687269b030c444144d7b8bce3612105c6f7041635726b9c2f313190c86368832306424b026b8c4430c9135b620184010c721c92240c41f090135a616c83e29ac7009401492ab21321162212c42500f535768018726808f06dc02381b48eb3013402481b882c31d640b0433f870216f409385710da615442a9833e9aab190c31091849aa30ee40604d4fa11a08ec3234d47883e12126a0d0d7068130266048695154534ee1c0925a940b1a443458c3a825304a45024d35845e3baa698c129081934be178877499e74d9491d908d1b224aa2633c3bd261e0d02559c3c10369057e384815f0eee20f21c7ce871cca0e3c70a4ab1877a4322555c3bd045a155a547c4ef142713ac20b84cc940b08e4206498b931636546bd82951b1927fe1dd90a493f701fc15e82970f3d1cc681f8731017527be23e8e22909f1bdc2f38d57109e1c9c6c286a707c527b62a6916693d30ef418e8119219127962dc89e38dba4d824f0c4410a09277e364909a93af0efc4f749d38d222ea24e7c691177d27161e0818b07560ab40d849c38d162f0a4e0c02b1d9e26fe21d857293570ed409c49a984623ed24c6c3bb0809262e4c58e5b053238da4c5c29f052e38ca26fc4df21be00548de440d863210324c3c4150901123627a848d2001081e103836104ad13de07284f688bf451c22f83ac89ef0b447d1420984120a4202ac49f019613dc02a497d819601524b9c515091125b602e80dd017525a67c7910c8013002412544238a1e108a239c4dd08e5257e85685d492b30f0404c81ba92ab02ec83e8ff3207924f618286b301be09da429c2f910a524ee1648276924b1a4455c478f8b8e139a3b3c7670f1d233e46d82b68ca3194432986551a3d1946679865119d11ede02587b6918f2104249849f1941230620b845889cb03642729304916315047a4859e90ef037c9b4433f84660cfa09dc6670275005e463814d10ee005a333c61f0d3e1bd44678668802f231c0a680171182199c44784d10cf222c409dc61f0d3e39d437a813b0cd1223e447868f12f9231e4638925126524d62e090d292671a2c34988b6915b04b445649259182231c33d89250d1625f2492c8c7236614b4348868b1339231e46388ab0d1e27e2462c17f20ae05e2456c3bf0b8a49ea43bc2a50ccd0ea600780210482236c462436f8d221a344fc414d85f205320b2c08d011602241d483ad0e2e1b4c2d8401782ca0f24007836f010e008400b802302ca38c42e3866682cb0dbc0b288ad140913a67688f2f1d950f26043808b12d10a9629684e882cb24cc0b2892506560dbc456866682cb24cc195836f1182021c04481b10b8a22b4822847b020e0ed449e82df126a21dc4af893b054a0f240ea89c502ca278249ec00f00420cac1208087011624f46bc88aa927b230449ac67b0d2602344478f9f0ccd24ce195836f1263021c00f800f011204bc0d849258b86112c9a9491b93161a344eb490d888a410a478c933124a12ec4a0436f815223c40f683bb1cbe0dbc00f86670b8e42ac79248f186de1344478890d11b6199c489c0870116408a46dc00f0042236a486c8f106de003c010890d118a0902486c4d1010e022c159866691e313442e086d90e320f04333c4fd0cce010a1b7c36f0152238e0f688dd877e) (ReplayFast.packedGroup 6 0x252a0d2c0710b2e09b420981cf00be01841b183c322ca02ac4a781ed034a252e4ad8107025a252a4adc05f00c20d8c1e18007216a254e83d896e834b253c94f805f00ba4d5c1368413129e006400681a5025e08d481c494f80e2165c1368413039e017c03083630786459402e817b020e1d4c4a5caef1c71104e02f805d08251d4e37c915884db001c02f805d0ea625d4136841382fa27bc94f426d8b2e459400388fd0dca01c402f805d039e252494f9357020e09b4096909d1c7109b602f805d253e4d5c372806100320034097826d0e0e3774721883f0696104a4a4c1cf000e23f42cb916500be01740bd810711f237cc08f86b71c7109b6030805d05be08d413648f9820e01c4030805d024e38e4430cfa11d8101be3728707106a1ea4030805d06160cb40378fc88ea7001c31588611be646044b788fd00e202d402f805d11f20f0c1f18753026e4a7c79c817b02fa38e408381cf1e1923e602f8ddd11173a14030834b1c85218600e800d0ac218e622c8e8a879f017c02e83ce80e32524038896100c2018c336886111f101c64a7886100c2017413a82f900e2018c030863880e3222c4a4807100c6017433a895b1c96252a4a7c86100c2252403188f980ba23e24a5c695129523e613a86a9096921864a98dc3129202ac031805f00ba34cc1c08371162e12cc4b3886103da23e429684271a7e3b444a588350d221fac4ad8569088a253a4a9cdc3000625248b4896100c601740198f2d12ce1b8458b84b30a3214b4213894b0d22256c222894f0e0e3c5c41a85c90fd6447478989529b87370c4a44dcf8b7a42da6e1c53500ba2c5a6d9c04f258d361e37186e51211355602e805f02f52a96612868f1549353616a884e8ad72ea434a8a84838b1b6c07e856b0389351e37b856f0b29350e18687a91f5e481c4144d37804e00643fd8d870aad081610282b099e706c40ce8f70968f0f0415c43a587660e92458c4bb1161233676785748baf4b3c2eb447588ea23325a2c6d50abb15745a24ab383c617045594b458ab600aa5a0c083010a39b2173c535095907ae39386070ff21812039c07303d6039a004c34b05ce0b0400487a283ef07dc16182809323022c4c84b33a27e1c0a593c6db204d19665998ef2808301740208658951f044c0d846399d3e07d472341938e4a18e43934069832606c2017c02f018e05740344193a28a064a492cb27265a36423fdc371220d08ce36985510aa608cc4eb47a18f42312434a8ade8f431a4c4924785a5fa4c023b6d1670d9e42ba2f5c5430b961fea2c4c717151d0e4e2a683928adf1bdc20a85eb09050e4e2b7862507261622172c14906f642fa01bc0370f420b921c9c4152629055e3968789043d03363078646818b0f141888ed1223e1cfc41a883f02ae070c0748eb90f761f4c3b68ecb07260fa43c28083057a44bc06680c50b9a076a59ec08705652ce638b85071edd2c9e593864296674c543ad4b2b8d1600ea593d08d047a192258bc063096a2522586c221045e00aa57dc1f303e238fa577c3eb0f9a1f3c3d48837211529963dd8396943f0f141c9481b9c0e38047028dc3103634da49dc68b182523ae51f868b148123a67598bfc91cf109c71448e5806636ca43bc2bd1ef1199633285aa90c744c4198484f8d9a1b1c36982088bd717ac88d41018202054a092d0ed1905045e08b812500551bee1dd92688de3009437845fd877639e22f8c8ad265d118e315846284ff17c46ba41c7838e09fa1fbc6c307ed13962fe84e48caf0e04431406d86ee195a016c02d00d90fce37d83f2904f16dc84247c58dee1f12236c07f08d9202e78892b08fdf0efc98847dd8b8241fa3e5c3b525111e3e371921a8ee71bbc33546f180223bfa075c1c701d51ad62e093228be345a4981452b8b7e14aa2cfc3af1e5116162dd91de88cb3bf423284ea898b24ec13a41c5809a1f2a09fc1c5027d128e0b9887680131db47ce800920a911c6365877287ef1b243688d46870f04ac08d84708417110c273413194961a4c50c403b807634cc5a384c5167a0fdc586813116661b8c769883d10220e1c7e441319a662d1c2628b3d0076239c47581310b9217d440788370e0e1b846e74131898a2cf437b83f7161a34cc5a3803b1cea1c9c5a283c30dc21c1c41e883f10221f4c2fd8d4307d900ee0988b1700762d043488693164e2014532413182622cac01d8b411a662d1c251820b234d128e01d91f6841710bc33d81cf078243ec051810705f215a415c87ef0fe2083c405883d0d6a18fa098c03b1682169490a403b898a2cf41fb8b0d03aa287c01d8b2b0b8a048485d8b1704162ccc6998b4711ce23ac9b38b450fba20ec41987e10fea37440988573084e112c7628b268263131459e853d0a9e3d542e58b388077082c59983f7098a2cf46998b4711ce23ac2b0803b0b92172c59c920b19e6082c59988270fd6131459e8f13084e374c5a287dd10661fd441d87e107ee34cc5a38561007617c487c81070a7e1b8c58681d5143e073c58b8dd108ce1614251813100ca05e2105c8270ffa1fac1fb8b0d098a2cf40ea8a1f11ce23ac7a08b2b11ca2d143ee883d10221bdc1058b17109e2ce42a08189084e10ac59384b70b921bc439144b78be6167c28c84b90f1d082e37b87c511ca2d143ee883d1022131459e83f7161a075450f8f411656)) (q (ReplayFast.packedGroup 6 0x18c030916b03da065670f81799c56195471740b5884e001c2b08189016a01bc99d8971016f177450140b5800202ac02f805d03da34fc2b44093816a024c05b40c7878a4c7476540b7818a02da05ac6911b4e20f44088835102e184433a862b018e109c31f8693041e05e4031805d016a12d20bcc007003a003422b888d02e30be406840c7800e03144b58693111a357c00080070a3214bc001916b00a603542fc40c580c6017425940938cea18446d38835102e109c31f86910d261a2c107800700c6017404984b512f5024e05a888d01260ef477540b582e214b4449406b836a44ac0d8400180020dec03580b500ba006c6d180c504620be445140c580d64a8205bc68b12f501ae0068001070202dc00d806b018a031c1208389041e45a42d289ad137223544d886751041031e031805d0462031c44c8e4b0d2a260a063c06300ba35f205bc0b700c6017449a80c7263e3d044cb85ed0d96197425a86a90e45031e063817185f21972063c0c5126a031c0358171033a01c4493852104f626ca0b8c89902424b8c2e290bb11261a4445440d187821172063c2df0cb9031603580c50dca1c0449a80030e0e20f440880c7039e17ec28c917a818b01ac06280c700e2078c00081cf018a034416f856100d6018c030805d003a00341c088ed0c6212d4259830b041e14b422d87ab04620f140ce894281a301c4031805d01a2073c0f184b5000614643bc40d1818a01ac063c06300be01740bc84b50966041c2968427018e267c3468a0a818f10cc2b440c587120002035c06b00df018c02e8faa80d701ac02f805d02f2041c0378121120901be037800121f21fc441e8ed30712245a037c06b00be017448481791a66041c48b806f120a1adc08f88bc80df049c472406b8006018c02f81cf00d6242438d875b0b9234cc48b92410dc21d24488406b800205c40e7800300d634cc48b406b80c601747698835107a1fac40892d9121643542be8904800301bc03180c505ce0654035806f0002034443340c5832a00040358867230201ac05581ed032a0004433859710f601c443680531da60cac41a80c70f76216c2e2812d077e06d47a18181143e2172035c06b034a000c0009375018a2694769883f0fa620f44088071032a018c030805f00ba05f47468ddd1aa6390c0e7857f0bf2032c28183ea818b06949ba8003000201bc031806100be01742c8929d1aaa17240e78107023e2354019859508e2241479e87ad102224ac25a406b8002165c9ba89b88003165c000806b11da06541e7887a800301ac0ca8001018a216446e8002818b00040d28002800301ac0ca8001018a073c94e80c78ea62162062c5ef015603140f68e22818b017c030800106c60f0c035807103460dcc83d88d6800301c403580c7018a00040d188d71b0e2424383883f0fa6047c7a1892d078a0faa0d1c06300be16446aa85c9020e217a000c0c5018e17bc03881950156018c030805f00ba21240f6885b1b8e388470e8d3d0dca3b441a59241107e13fc0e587d300020fb2062c0c700e201ac0ca81cf03464a7442c885b0dca3b4441a87eb03b6041c7a1885d018a06fa0edc1951e6a189c43741a380be017443688d7023e05da063c06b032a02d402f805d1da614fc41a87eb0aca041c06381cf02ee216442d8f431bba0f8c44540c79da620d43f58f13084e20f4408806f00c6017425785fa80d70654037859700e2017c02e81a3020e01ac0bd832b0066000c031806100be21ec02980c70b9206fc37286e110b621e41b183470e4219ca0dfcf170e0e20d441e87eb0ffa2044313886f0a82062421384d9096e2192063c06300be09b42cc856d10b614f42aa86e506163ec4768886f041e20d47b48829084e18cc124406b821a041c2f7848b1aaa21ec035886d0bc24472035c05f00ba1b8c7698ddd1aa620fc3e982a3037e031c03581da8547018402f805d1f920fac16f83c30f2d068e35b81a2834b017c02e81a4834701c42cb806f032a122c02f805d10f605f40bd81cf0346354c6cd82a3105506960f1817c832b017c02e8019001a05540d281950ac20cf20cac1a502aa017c02e8019001a0cf420981a500e2017c02e89ef26ae460423e81070346065431286390c6a235a31cc07100c20174430462580be01749ab810708fa18941c68ddb117a361c6ee8d9b1c263f248c68ff91fed1896030805f0c4a22f446b83631da60f0c7de462582aa018400c86251f660cbc47983091b5d1896030805f0f5e1ea441f87cd1da60fac48483c306c5104e2cb89b90db6017c02e89ef26ae069c8ca433d825e4d5a0d2c05f00ba06944f7426d80c6018402f847121810696055815511c501be20981a5084e165c8b2800700e202ac0e7826d03da18944a588fd067a01bc71c433d825a0efc2b986d3067918960e780071be618e431288fc8c73018402f8363068e0f0c003806300c20fac3e78837266e1c1c370897884db165c8b2805f00ba09b46f9894906e638e48ed817a8c4b001c768806f223e20d471c83c3078a1fac48f90331e8643344b7426d839e001c13688fd11f23552136c1a5084e018402f8471212d0696038859722ca001c031806100be09b41b183c30826073c4a781a50c4a254a0d2c1a5003a003431c494f834a01c42cb826d0826073c8b280ab003a00340f686391297017c03083630786) (ReplayFast.packedGroup 6 0x16fa06ac0d5184d1afe1db86be827f3edc09f45bf8a5e16fc306482787121ab2119c8ad0465115e22b80a3104d21860f4898c856f171c15b445f88be0db2183c3071e65217e2d2819c816f02dc2d282a290bb0e1444a485b88fa0aca2a4c5490569209e2e290d50ae2154c8a041038206209a42cc3d7016219ca2bbc3bb0491115e2e290d50ae215dc2a985511ee2115a413c8271ee121367b8847a9093178c1ec857c8e93083c1d04129876a171405181b9031649ec094840d044e1d2241bd1e71e7a083c415c107074107ae37681eb23dd115e6d98456874343ec1d080d0837f0f040df47fb81ba01ea35ac12d0ff501ae2e286b5132e04840f1824d0c1a181c02584e3020601aa40ac5c50db63d5a221c3d510e21bec22185d9101f18e4392444387aa21c437d863925a61ca42848814887310e48a641c58b82110a05bc0b71276304205bcd33016d000600081c4901b00044664807800226423fcc00110991fbe0008b448abb00042ae41eb800207aa2ebc0010bad08ce0008232832700040c947dd80022c3208bc001022d1f3e0008924870f00041c347cb80021fe23d9c0011ad91d0600087408f5700047f4433f80020cfa190c00106411e5e0008c668f0700046a743cd80020f323bcc0011ac51d8e0008d728eb700044b444f7800213da3a9c0011fdd1d2600089c08e8f00044aa47318002201a38dc00121191b4e00087828a1b000428646a380021a8a143c001050d0bae00082ea8ce700049ac465d8002484231cc00120f918de00087ca8c6b00049a5462d80024a02313c0010fdd18960008d8a87a700041e945f7800236722f7c001232d168e00092f68a470004291411d800204722c8c001260d15f60008da08adb0004976432580020c922afc001213114860008d9089c300047f244b98002444225ac001224112ce0008d6e895f00047f0447d80024182238c00120f111a600087dc88b7000483243ed80023faa1c4c0011ded0cf60008fec85e7000417940bb800202ea015c00100550bfe0008ece816f0bfc05b80ab00021bdc8fd87c5076a44ec6ab85c70d8e364c05d85330136284c7b140b7816e0bfc055833d071237ac29f913b25ea116c58c8b6506161bac1f68d2488b70ed43458c23033a14fc22d4389826602aa19ec001015602dc17f8977184e308460b853f1da60cf41da913b2062306c360809b0b0a17a48fd80ba84db303c51991d5162102de69980b700020bfc1da816b0b82429c36091fb0e6102de17f84690b8211c41da923d04da11f423480b70f6509b61c4826d03cd0e2600085dd0bb2465a05bd1d50d222c4405b826d071111c617f847108d111f63488a3288e31b741cc846288d30004613897705fe0ed42e08471146a078c14e8c1708d22c5435b8ed3020e20d48b792d50fd61ff460d86c123ea1682234c46905fd11c623891d5162911c62e084698dba278c97941fb83f6453222ec5cb0919116e05190311da5110e000900488270eec2dd84130e3110ce00086f9232d104e00084db0bba1b048cb43ed8c5a18dc45042498df209221f5c20f1cf50f3e2a0810b10c648c21c4c69314ad0d1e3478c2885ff0bfc151433d8a823b4c2e58835107a1fac3fe88110312109c25b42ff81560b9e77086c105f203446cc81ff05ab0a442a482d50e490ade1e080a324fe06e425c85a285472a943498d8484db14bc051888305f23a9c777424980020f5c3b141bf81460ada0c1c001207e419480e40ab8156302c3458c0c81ab1a2c61440ab8d221a34612406f80021be43ab8fed0e45019e0c181851f090096012855e80c7041c2064061982a4464613405f876a431202ec0010bba136c0f580538bba1c8a019c12900190076000920c80371774303401983162a3a006c0011a5a428c142855c800f000405182b701a20bb417f85c70372213429288830a1e13040039325081a0642003c025050a3dc2001c0f7029d0006000870f00020c0c001800100c201741c282748007018402e827500020ddc001891700c6017400384b310f6003403389b8801b018c02e84b3084e0924476806104e2083c08591390f5a1fc406a4003800e0924136805d00c209c400083770a3202ac031805f003a006400684b3084e01bc001803300a6165431388e50e8e447429e812f0b92006c22d8231014a33cc0e785f7101a203c3f588371da2158c482401b8036110c27081bf08d109b68bd800684930004030805d06fe09d20dfcf030001001e0df916500c201741388001000e0ddc47e837f1c72076e1078fb0837f018402e8274834b146478b41a38a7e36020cac12d13ae1b4c2b941798a7e228206acf130312272c31389d8818b04b42b940b58b6e432a049cf2d0d96182a038c6d9214d00060498001000e01c4055806300be01748b48d3312f221e450384b500de146400181ed03aa34fc2fd880f212220dc4d88ed32302271a049cd330126001c4bf806f000202ac0f6800300e2018c030887b03aa0652049c6e11eb6024c00080070f521fac05a80c5253e25d4321864903463ba4367820f1c7243bc199810b1be502d604984270dc20004031805d016a4a7c43984b500de111428c800310ce3c4c78b80d510d902d600080710156018c05a81a500de000c0f681d502f245da0d2c00712ea37cc225896b034637241e0869524bd068e00080070156))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac3d4861f0c863ed4213820f0f49072620e845483871a3c01d414584f613a207ec10b116103ae07187f881d31b941858d2a80b71a8423f866c803b007402d8017017b4d049a2923b0bed016e02d8371003a08d418b879080b7145c02d406f8d9e1774332805280b700743268145056608dc11882070e021be436c801707c201bc83886a50b7a03a439086390f5602f439e86b3090e1f2c86f80df00b60d4c8248d5b23a247848ea826d0d2a284202dce991ce63a347318e231b3613fc0e1805b13f503a600b801d0df2051415982370c9a08c41f0907100de1a942de91c301d2096c07582650d66437c39383ed0a321724112820f040e17b40d8818d09de0c248e89249065a3c9c2f940eb8db23efc30c80fc81d31be41038b41003a01bc35283e10db20d1400b875b0642121c7318e851b723a5474682c501d613e470980ff06c6377431c825d01d2072405e93570ebd0c8600b832106ca0964405c8790d651d6e7df80fd01ee4cf2159c01700de1a9415986390f561acc06f85588567007403786a50c8a1b441f08145040e005c3ad82b310163e043d5873c90171be41b6825f0e7a18e22abc3c123410ace00e86450eb61be4368806f2476192410381450c9a1b642de934310163c44022804b029e0db4159825f1b2a155a159c01d0c8a1d6c368806f07c21be400b836d04be1acc1598d790cba36d450b867914211d6e0378017127a18e22dec06f0d4a0f8400b88d4828b051428bc6f9002e12c61f08367a07e03ee07d80ba82f7178c05d414586f600740bd8893046e08940a2436192e640dc39141458df2005c19085bd028a145c1b3825911161aca0bdc01d06f61be400b806f112608dc0bd871b028a145c99e825904ba1acc3e5817c82f7224c11b806f0d4a48ec1bd86f90db2005c321817b09620d843ad417b864605ea1b0c3610d4a005c31c87ab26610d8612c825d06c21acc7b9817c912701bc35283e106f6005c49e80ba809b012402681ba8f03187c8a8841524c501be00b86ab00de1ab233ac2230d65156613b835904e1081e103801707e71f141f083578e9a02ea103c2070a9a007433a8451002e10fc2c88d770e360fcc2bd42518ab215ea103c67507e61be400e86d9002e1f141f088dd24761eac05d8f110d66037c12887810eb6081c1ab82748f0324f41ae82708ceb00741f986f9002e1f14324864325521eac36886210e361ab43c0814b1d861c849a743e187c21a9c3ab43f3803a1b6430f92e504aa0fcc33a480d8bce416a3a1c5c11e391bfe3078f868d6b15742d54675802e3ed432cd23b046e00aa305c2ff0c1512b678484ac8c331b44364871b01ee0db2305c1170c15010e021861798961a54570445f81ee03e422f40438d1a1a3c02145bd802e148438d86428b2b1114927455f8fd615a48f0417b828a0da412e80fd02f504160c6810484a3106412885950c8610542af457b8dfe4d422bac68d0075157e321901f0c89155e14582cb015a4c22258c017096113be36c80170e361d6c32144b180561c6c21ec43d0c8510e600b8649087a157a20fd31b10a21f2c44a42518c421962111c5330a4a02ea00ec017003a1be481f889324561eac7eb91dc827b3f5c47c40fb8f561862035c5bd0db604840f1806b049a18341da90811f8a06ea050c5351e7642543c3900c80ef2ffc33c8bd4803b1934449801d0b4a217c03b91dd0b4a171400b852d23e63e7c2208b271fea028476b805909de12c40d6826704c215d48a4880c80ef169435a85c50db61be400b87c50a9a3d0482187ab0af610dc80585f704a209c430b80770c71007644983450cea1d0c37080fb25ea00744728c7518be27cc4fb8bc9007614fc7698e6908720c3409e401d8df2005c36e8371062e0dcc1df8d370aae00746d782230eb6107c7b548e58e8603ec97a867511fa239430a86e10e0e30b4346883318662eac482c53f03b923f6449801723e623b67fa86a50f5503ee33a88930f8a237407d88ed18be292c8ea803b15564772476c67511ba224c3e280fb11ca30b434691d514711d0e33a88930c9a323447c880511d903ee00b837b00f21d0c31680fa9127193405b867b0cf2323444985a511db1a3c56d48938c9a02dc33d8679191a23b447c813311260dec3478d031dc22b6a47cc68d188923ce34b875691db2374622868d1919239634691d315562c8a471c68f19192376697801711af1f1446ac7ab017614cc35946758cf602dc33a864d119a2014348868b18952336349868b15c1230628486aa917b0bfc4cb413d821a042441a883310521fd409e48a9942a1a3c5254899895e1aca1e8c3af07a22afa449cc73167e292421c8c5c814b31d45638bb50de62cc2023c047014a11ea446c3bb2289222e1f0887890f71b6c2a786d490f3149c29b80ba90e7109c78940758c5a02ec257807490e30f8405d4285850a0ac21edc3db01750cf619e86aa870f17141c3486f8cda19ac289936c897f3f5c06b84be8af715ec2b845df8bbe1862436c0170edf14bc50187318e8216fa326c01704fd186629c86b28c2f1abc77282708b03014493345079b6221b2240c50709010e1e36783870ae101762da805c8a2f0c8c9a641cb8a2e1cc209ec53f0dc2193430c8617012a160400581cb0ede04f2436d283152d219e29780d11106357c02888c090cb3cf401d486383c6) (ReplayFast.packedGroup 6 0x1aac2a3912281d31c0402180e90c9b0c5c49240e986e600f43268be701d202f4495464d86e649e40218703007a20cc3fa883b103213cc5158a2f1452140629f80958c2a093c233866306920252279c043061304dc0a88dfa85c737046b2815d1c5d00f693c80430e0620d43f58373007a2d545108b5705c60c5c8a68ae685c7010c01e8b5706e62d5429f8b5b049e0c2447d83c90d1619345ac42478186189a01ec4f3007903a651680e9160500f693c80430e0620d43f583730e023a6c1c5803d1dd2109c10d81511bf624ac09b8f131455086e6a589e90f9d00f6021837324f21c0c41a87eb11f200f4213868b17e23c4c5f5403d8e02010c7568e9b071649e4381883b10321404283832b052608b417c88531c7639fc764803d05c639443d18247043524b623384a123d6197a40acac70b3a2ed234ec68b244d08ce34e8adc818b08cc0624699878a43f2280c6150d3214021b9c701102a0dca495c68f15250da611a8368924f292463987d1178d0de615882b91d920de2492c38b1d35247e41a87a910663d3c90b49198d1a4ab248bc69514f124463468bce9217119c73549098e36191247ed18f151523e63458bfe850f007c1434129825a04a242cc3d510b100ce4f38032800f0f04003456f8ade3eb23bcc0210ef10da61b48195915a065209dc13b04fd199e333827e8d4302bc35046f181c640d221ec0270de10e7e310843c86bf0e7c6a6410186be040219dc551137d03ce079833a8adb0eec2b64783864e27123bcc0130ef1074607181d08da7352c3c146a181661b4a34ec0c7179119b65c985a38d2629e2289c59d15e913ee8f18fb089e70c5c1e4c70106e70e2c0218e9a82c7041c0b1415f8086316c5be8a4103aa057a1b4c8ad0b450bde04e82f682e308b40b84317862e0f2413f43178d3a13cc1b9831706e21bf412a83690d3e39d41f0866d09f6144c43792e11f0113ce27991dd205213447eb86a10f5513ce0ce8d75016209fa25ac13709e624621efc3df09692396628813714810e060f485c120ba03e423d423f83123c4c597405f884e0ada006c5bb22de017c0e7809f0bea1724006422b870242e20cac12d032a15cc11f822a855f0abc880462f8a7e18ba471c311072d2376284850b0e4522c637186e516fd05fe0bf80f702f91f26222864883831f240e080ba912b0be44d482311c5246843188ec910a212ac1384893832e0ad2436cbbb0b962ed23e1c615034518c63188ec905611e961e0809f1a6908161028630850f0ecc0138011050e0a0c05d47918f9e0ef411d831d022a0d02091c239024610323adc03b16062bdc52e859d15d5149e29386a50d5d010e0219295002e34bc1ab45998c861b3c2cc473d8c721f0a383c5e71ab901de37080768ccb0c74326c0c3046a189a18ec6d106360c74290864284eb0c0c13b827505920b6c35646199f622c1a30bc6d91e3915562aa920b1de1157e083855e8b7b270c5df44ef827a4772256c4ad14ea1a2c53c44ad8d1e1a4c5c9447988f217b2220c8790d5d04f629684411f3e4394256404380861934277813d077e0acc23fc5c708fd04f60218017027a160611a84f98c4e191436880c2827b1934021813d09df007405ec3bd10a608b417c8ec9057209c413783810f3901de37186e51701010e02180770b8a02f41e0847e817b010c15980bd21ce01da05ec2a3008701dc32680170cf619e402180bd167d010e33c867b00ee19342e280430782420c64686790cf600742e283c121062e443728707106a1ea447c86790cf600745c882f9238e03421b2c4ef0c2e1a3455a8be3028a2eb2021c077027a193433c93412476005c17f804322ce01da09ec6790cf619341b24077827a01dc21cc4390782170423fd083016d10e61e08439016d089617e844280df16d4037413d80ee08941e085c1210619e433d864d191a0be409e422580ee19e433d864d078213e4112847f167d13e61e086790cf6317423fc2f90462034415c809f268508961e0822508731b6477082f9046219849844225878219e433d864d003a2e4464686e50e0e20d43d486b723ce1a34083820f000e311203bc22500ee06741da85c121060a8a112c6790cf601dc32682250b820ed48418364844b067403bc43900ee21b4159406f8d9201ba03bc0770cf219341b14077887211fc11280771a5e3ec410786450d9240fc07d40778cf219ec3268adb191a2f1c0a2807688ff19e4326801d09dd10e623f92cd08fe16047d8820f003a02dc32686490c8a48ec69784270c1e095c91284f908722a7c5d08c13028a2f4221cc6e50e0e20d43f58fb1041e02dc0c4853f056610e42de8aa31542179c90545bd8d1e0a6c5d284e917ad160600e851796c61a3c535447f8cf2193423f8363247600743268d2f04ae19e42778fb1041e13e43728707107e1f4c41a87bb09fe145c5708a8903ae2b5228bc68f018e2f2a27fcc050d1e2a6227cc6450c920c0c76d8581268513be5cb868f14ed11fe33c867b06cb238c56d436380761a3c531432196c61a345af422b84560bfa159c2b3153a1a3455342b38d1e1a54606426d846a34ea0ebced1107e1f4c41987b10dca0f14274917326de0fa413e91b903ae3c1212ec5c3253503ee00b80fa844b0c0c7eb86e50e0e20cc3d8886107864a8c1218fb1213a083c0838271007e4172103c707106a)) (q (ReplayFast.packedGroup 6 0x9fc5f1419580861b9438188350fd606543d491cf057e09b458042bfa3ce083c003920e819f087402186e502c61c0c41988350066033c5f48bef0a7e1a345ef8f9717f6185490b8d81160e2e7408f83090339033e10e80430dca058c381883d102220d43f58033019e3e5c0ca831d057e1a3c27f819d15261f0c53e431d9ae2083c7d8813316010afe893908721f5033e10e80430dca058c38188350fd600cc0ca91cf0d1a07c45ed894d0a7e081c184827f019d081e372830b040e0afa18bc26d00650c266a5823b13d22ac4368831b0a42191a15fc24f17c5033e29f86e50e0620f440888cb019e2c2c2e5824f160a003408e421d843a23a2125cbeb17e22f5495c8be084871a445ec421d80861b940b18703106a00cc8e4821d04860efc3458beb17e214fc69c80a31ba9090e02186e50e0620d43d4868b1612479c69c820f000d08763f58195820e047c72a8b0121f22c0a0b1c03302c60484121821d0896207c0ca820f0c31091e213892c8487010c3728703107a204441a87fd02420874225881f212e065405a820f0a7a3ec45828b030b9612da10ec0c303e1086e2a79237014d058e2d28d3882631a2c91a412d8d163cf4584411d8616058a074d1b518bd0316095811b0e35030e1e09292807b357c3128882806700cc1e48131007a08d432286d11b2e091a01ec033026212b2019c21b01d20c5c09880430dca00f43818835102e00cc1df80c5023a08d43228ee90da2109c0618341043a157a08ec13102be03a2062c0430a9a0da4831819d018a292c6438699179103160628427115a04b41b483bf23ba423c21d811d041e18fc30888cc843703a401e813112ca160428340e98262010c372803d0e0620fc3e988350f761ea4019803b06163cf41968107043620c412191e9018e03a436c9333144e4ba45d8424394324ba4561421b80763cf40838a3115364ba48f48bed1802430c71a41f18d1e4c82032d1e323cd00f6032803d1da220d43f583c9077e08d47748645084e1b4496e8340807b0194380803d079208d41b486450da2030c10e91e082e32e6c13d8a90807b08c44d482bf078200f20b1c31115e50196098806502bf04cc8ee406580861b9438188350f5204c4032868b0d1e47c49748a1482630f041e4822d05f2214c4f182b9035e34bc206884f068100f61c582f90c6200f2032c0651fb60f2411683bd00ca1b7475a8ed1107e1f4c3458a3f02624b5462c413183aa0fbc16f81f080cb0f240988ed1106a1eec2d280330086418c0ce868b00ca02f40a283c521fa2b4a098c5a50a0d04665f58a9123d22c0205ec68f150d019650a859d1449018e2898a58807b0be41bc403386e600f41e4803316fa2e0c76988350fd60efc031806516c64ae49538b7280cb08d448a824280c70f24019803d17261a445b981710b4500ce1e4803d0066018c0328ac90d2a02f461a4065879200cc11a8043062e01dc01e870310661ec41b9806508d6109c32440bd877e4a9a032c235148226dc5f687d11762103408c8d311211018e1e48033062e086c05e4033807a00cc098804306124942019c3c9045a0ef418b8077007a0dcc0218703106a20fc3dd87eb0fa600cc032815f02c6306463a842f0d0e15a40318bb682c70dcc01e83c9062e01940af804300ee1c0c41a87eb09e628dc73e8a4a82bf010c03b870310661fd43d8883b1032317c5208c511826318c47284670cee12d42c3869707861724394406586e600f41e48317045a010c03b87030066057c02180770e0620f43bb8835045a0ef417c885324563b241388e5100ca05446fd834906963a94125835f148a31bc1a081d502c5092e29f81371052293c3088a4a82bf010c03b870310661ec41168a4118a21f445d8840d020e48ac0af403390661fd441a87eb00ee2fb49328c0517e63004308853f1b02160c5cf85c9081a00cc0838f3517ed03a662f92e9149500f61b980e9007a0f2418b831d0496010c03b8703106a1fac77484271f5a3adc28b832b0d1e3c4c538432b96ee119c5bd431d80860f2418b80770e0620d401e837301d212b411687eb05f20cac18e868b16fe4ae40688b6e86571a2c5b0431d8d162de204ac53f0dca025215fcd4b09f100f61b980e9079200f411a86450da2030e1df90830186171c9a1403d84960f2418b86dd057e00f476888330fea1ec441d8819106a1eec37280e900860efc18e847f26661a2c493850110290c7612591dc857f0f2418b837301d2010c12582bf1dd23eb475b868f153e2aec2338ac0857f0dcc7ed824b87920c5c07480bc83e3034461640e980860c741e4831703e203a4256821d846a35c2074c31d01d21a345b440e980860c741e483170c2607c403b8703106a1fac07484ac83e30cac149822d05f2214c7648e3b1ca239fc0f882bf04961e4c3c5868b0439184e18e83730c26201490e46138d1a2d9a18ec3c90dba0c741df8613043608d47748449113e189a309c6dd063a00f476888350f761a2c309880526662052309c69d063b0dcc1e4831709e63b4441a87eb00860c74074853f1da220d4372864d0cca0c446c0824f0c262922332c68b1449193676888350fd61a2c87c81070d1e10341168a14863b21ac33288ea84870c7412340e990e63ba201ec0430e0200f4074864d16a62d5c93c8703107620645ad861508ce486c33186970486) (ReplayFast.packedGroup 6 0x58e0458087119e0ad208cc5c12105018e08c803300c609b48ee4063806601947a08119033a058c76888350f761ea42bc868d00c60c2c79e8ed1106a1eec34791e114fe0f1450f917300d61cfc0ebc541225d06561e186f70e4d04660198657023101d68fd887900e90466019806502323d04380822b047d061e118823f05f218c208cc03300ca3d041e081631da220fc3e988350f761ea40218c2d0d1a1a2c8e68b230616208479e820f0072041c08486870d16263c4c989951da220f440888350ffa20cc3728119001a30e42a087370c36187433f87330fbe1df4421818682c707c403283c123921b9401980431e82058c11d811f06821b443818647106a109c09487eb0d1a2f640c48bdc82c7010c01980651e824724094868d17b22bfc5ee8541040d055e1e087c50dee47ec0a9823d04521b64257862d017618d404c862125a206c41d182b482a7244c2578661017504a61e081f282331a2c08c4127847604a2035c6e5024d0196032813300d504a60ca8f1280d701ac18b8064824f13a43408d8082331a345d5410f862a0c4c80740cf877e420a037c12713c20efc094845680d74774019865700cb01ac0328863006501ae032806b00de17040eb908280df019401980cf00d61b940218705106a1ea479e810702a6010c410820f0066078c36c90a70c8a19249a1806f1e223dc49aa40958fd61b9429f90f910520c540874065819e01ac36c86e500861c1441a87bb006604642e3806502d6420c09d913b07821d6c37280430e0a20cc3fa883b10321a3c8f68a63012a295a032c11900d61b9403280430e0a20fc3e988350f52208441b820f033a35c4035804310421b9438288330f620c2c02b88350f523cf43478156822304445404157841e3ed401c862b0086191491d8d2f0c1e0fdc1478257244a3adc7388afb01da103c04181568233033c03580430066058c08c813b0d1a1b9438288330fea20ec40c8b1b163a2c4404a8b24847f08c4121411980d6058c06782470dca010c382883d102220d43f5868d23a22c8458d88d3163a2c7c87c823f0f9e046496c8107084e0c440e786490f062bd2123c1d703e716ec84141d7878247420b1c06b019e010c410820f1f6a058c38b85bb0d1e1a340f98243033a075a121c7a5268507ce10787010c8a183c9128895048d058e03580cf00862084107932903e61914307922502c61a3c3468243048f404455742438e0208ae1e0889482c710f40b141f3808620841078fb521060f041da81d78dca010c38288330fea20ec40c868f0d1a478454e8365012a2ab20b1c6450c921b3c6bf8520819f01ac87380cf1b7d051630a8543242d033e067806a822320843728705106a1ea479e8039061620cc3d887bb028a0f1450f84e9069e03bc0f9821f0ece0442067c5c50066165484183b50b4a010c410820f1f6a1b9438288350f523cf4083881f107620643f083650d1e1a341598615155a091c48f406b819e01ac37280430e0a20d43f5803302c61a2c59891f1165224d458a92b916460be443341638d1e00cc06786e500ca010c38288350f523cf408381530d1601ac41f87d310661fd441d881902c6134441b8fdb05462b1c04a827f15b5058e3468033019e1b940218705106a1ea479e810702a61a2c03588330fea20ec40c8c2d015630cc4ca809504fe3112067c68b00d6010c0678b3b16622ca429f868d23e23f4c59140cf8d1601ac372806500861c1441f87d3107a204441a87fd0f761ea4419830b1042083c34780cf1fb606745698ac70a7e2a1c12781d6819f1a3479e810706161b941e08913106e1a1c61691cd175630cc29f800d0e6e30e433f8ec6813f04840a9809e80d70194019806b00861b940b180cf0e0a20d43dd819d016e1a2c347881515a62a1c27481d70cfa1a043c740cf80d60f042f887a5078204844cb84570aa6033c17f41638066048438089e123ba265c2a9924f088e10dc03583c105f217c445e87dd02c5065687c8427020e0654323421da4764d049a2860a840b0c2c08c4123879a08d41fa41158476048c2068107022a15a421386d2832b1b4455841719a961e420b5c52d1b95058e10280cf80520be43ee83b305090196032803303c6033c2e09083078216fc0f8412d9b6e14bc39841198fd614fc78986ff1051033e0678043006601940f1811902a61b9438188350fd604b487d892b0a7e20cc3fa8db709a2172405b868b1eaa09fc5ff412d8ac21a2c1254119820e047c37280430e0a20d43d4812c819f01942e0803303c61b9402180cf02320efc0da8181032a058c0b58beb08c61c0c5cd8171106a0c44532416b877e05ac19f419583c608aa08cc0430066019437280cf02a6058c38188350f5201ac08c416383c643ec0b1809f83c617041e081bb013e43ec4cb86b90499058e1218bea82a717040f182d3221206d40d8852b0c1a44ac0088152819f1b940838121023e46bc580406582c61b9401980430e0620d43d4821d019e06545f48bef0a7e0afc0ce8b9d1b0218545fd806504da2c1a15fcbef0dca1c0c5e988330fea20ec40c809513522fea0cac0cf043a1b6402186e502c61c0c41987f51076206401981950d1e0afc2e3831d15264204173431d8b8e1a3c372870310661fd441d8819106a1fac29f8f13084e4d4c7e98a8d04fe025454c42bf8d1a24445ed894d012a))) (q (q (ReplayFast.packedGroup 6 0x3a8453b406380ae003401e80430e1220d441f87a90fa61a2c2568b5917162bb45bc8fd30d6e1af408387490659015e00690e7007a1694256400d808600cc01e805700c60034384868d123220d45b383bd04761fac0ff812916d50036346891916ce2db44818ae90d6e041c1e0800d16d2420c0ab813b0b762d245b8901716d500360868109020e1c2441e8811106a1ff43f588ff1206240441986e30a7e3c4c2138dd316e2185412781dd061e2d240068b6b08ba162c7638f75097a1dfa031c03d00ae1a3c34680c314d9015e098803d8066015c035803d00ca1344091403d8066015c035803d09fa048a01ec0570066018c01e806b116e048a035c0630076019402b862b0066010c0f1806b00ea01bc0388941025901d64b281e3025901ae031803d0076015c315804300d601bc47e805700e20192035c03d00c6492a032c065062e015a032c07500c600f401d86e500861c1441a87a923ce083c3f587bb06161f6c08380570c5600cc04a806f128223f440f8bb1089e191403580650d9e1b4438d8bbd176e051c082406f8dca1c1441a87a923ce20fc3e987bb018e01ba04ad1e7041e0c2c4b28a9b173e38d414d881f072e2fb40c0844f0c8a019438d86cf0da24c9c5f94075807a067202bc03d02be01d401e8063006600ec0aa805703ce477202bc04310421b94382883f0fa620d43dd82330dca010c38288350f7620cc3d8830b0fb6208401c80570d26084c45a8a8b078a287c765936f0e760d3c42182bd05021e643cd861101e6077203ac03d0a0d01be3728705107e1f4c41a87bb10420c2c3ed8039078a3b2c43b83e8803716d400d403d80c61b940198043078203343828835107e1ea43dd87d3021e01d42e380a3106e43ec93d81b90076073c0ef81e3030208fc0378a1f07421f6411382390786006487d81cf0b8e0f0405181b9107a204404a809f0782171c05181b924f6062c0e085250079027e5db87d7178502566288c5b25b2025203ac03300ea078c2e0829d00c602ac0198075019a1b940218705106a1ea40878ab30f76060450f8baf031e30ec3fe87eb078204642e0803303c60f0404f8c2f0b42172430340ab819a1b940218705106a1eec019807500c61ea40878ab30302287c3f583c102321a445e48dc9126a063c07480ab108e31fa04acbb1031e315203ac075006602547a0806300860f043808657007620841078fb5030d01d601980950af2018c06686e500861c1441a88330f621eec149815501ea01d40888bae80eb31047a08c2f133a311c37280430e0a20d43d4810f107a2044006922d1ed248cc37b87c500e903d6031924d006602542bc86e5019a010c38288330f6220d43dd829300c6055434880f51792044618883c5143e3b2c9b7873f027e07da07ac6e500861c1441a87a9021e3d04074836f107a2044006922d1ed210ac37b87c500ea02aa04ac09501ea1b9406680430e0a20d43f58063006604446378127040a00ea088c6e500861c1441a87a9021e20fc3e9883d10221fac3dd83c1022200ec410820f0d0e01ac0328bb718d2272400640658a7e019478941118dca010c382883f0fa620d43f587bb047604540938687176d043e083811f10c9025607a86e500861c1441a87eb00c600cc0aa81111336311c61a89990a7e3c4c21a84290c6618bc04a810f1051044637280430e0a20d43f580f500c604443488c751e2620f440883c109b202442f9922d0b9216ec2c287190d823572088cc6f2356321a07ac6e500861c1441a87fd00c603d40618c5b185e31441e08043210616ec62a8ec709a6024207ac0630b4a03a2066c063006603344b280f500322f9207ac6e500c61c040218033019a3d045f68703106a1fac1e08691180203d40b8889481eb2f5c841842b0b7606245fb40cd8782018c0198bf3019a078c08c8c010d2216fc5f240cd8782018c372803300862ff438180cd17ca028c07a87d717d903d61e092a7024201bc00381db00750336372806300861c0c41a87eb0b4a2fb43488f1311ce3002035c5411ed2019691284270199017e79a8189020e017a031c0f503e600cc03281d7023a010c2bc815504da018c103813b0dca1c1441987b1106a1a3c0358a5506160442035c7bb078a287c8b981bd00d50446544919f1505018e07a81f30066019403181d713da0474021862b02aa1a3c08891ec81eb018c86381d680d71eec3728311143e01ac1a780f50a823f320f9c06324c2075e0318133006601940318f41023a07cc12586e500861c1441987b1106a1eec3d485790d161a3c8fc8fdb150e0c2c79e83c5143e45cc03581d7069d092e431819c83e7018c08e804300ca00cc3728705107e1f4c41a87a9106e1a2c17388631e82171c1e08d57209a2ca459d9143166d04760f98317023907ce0f98506847f08ec1a0823f0da24a9211fc23b1a960d043cb86d11ca507fe79a8189020e109c6a041f38066195c08ec03300ca018c0ff89ed0db207cc999813b040e047411f42478a82350a11fd20f00861a3c27f919f1529081e37b870683ff141c0f9c06307824a9c021803300ca018c7a0886303e61a2c5fc8bf522862faa00cc0a30b8e0f0437b82e70f8a47ec17c81530c5a088c6cc804d003207fc01e41f38782058c37285e5095e03441078705106a1ea434591e71611018e0318065006607c60f185c10539) (ReplayFast.packedGroup 6 0x3b8213ed0210b860e4a13dc00f004611649a9426f81162cf2136c00d038b010402181c484af153c128c5e926b509368bc8f7083970eec1ea853124d6072c392424b85ea08120e2c1c50b8e0eec692871881ef03dc946424385ea07a4237852910c2006c8b08848840b0eec1c28204838b21fc18181c50886212c123824b0a4e214469785370ce6090a125c3750c5602dc12586e516561a2c38188350fd646d4217869122fa28ea125c62b0d16494a0e2c30310c20f640f4916108de07140c18528838b104c023c1f307b211bc02381c4848f18ac8ee4243912e21e211fc68b151508ee25c885a84730c04177889d017507ee08581fa80d716dc0354027804e094211ac9df1e59019e040806684671bac25a422d8a6612fa115c6a50ad9089e193845e843b23dc0dd404781b2437c02380111ee1086e4de923c837b4764391419985ba10120a3c32922690506044808d0b5d04b67da804a8233189435a404b825a012c08c83c107c24a540a9412d80961f2432481190df2012c22484270086191499486cf0da2050436c843d0b7635fc0de404b809616941214095a4fa201a025c04b012a191c08f80c4812b012c91d843f08a2047c2fb404b8086012c11386488097192410d821d012a1b6483485bb033a04641f0828d00864d0c322812d009638ec73883a71b5a03fc0cc82990206051a113c42702830504384421d8232010c103421b82320f842e090b30df2047c1b340f185be03c2103c37b1d3508160f08406818b1b3c062857283ff153421f857b0123114421f8090808f07a42e083bb008d07de2f38e3c83e707a42e08381109907c61eb86f90f65079e2dd861683bf179c9594119801a0464324864526520c0c69786b30c42228c02284ab08a9046600686491f6a0c0c69787c92476095c08c838504dd076e3b0902a83af0264816409f813e2b5a0e0c6e30fc506f638d87ee82af1a7c0ab418d8a161424394418b9892320425d8c9083071c7c390818282e3080c827415f8dee0a242f3815e8093012415741578dea39748d484790cd1051e6b284211b5904ce072853a8247012c992411d84461aba020c1330081046609682708083051c08e8041028e04640a3812325b6055a091c17121e5046618c90f302463c02030c11900c1061e16c873c80e71be481f87ab017614e4039415fa34a15520a3c18706720efc0af82f9028d061e1df815f045a10341a0817190a634bc427416b897637b2032c2571b1e01920afc38302af01048eb414793c606bc15c413f9dae3ddc392413b858a0b0c72440418082007409d8e9a80830104006403d8b6600f209dc04106e20032055c0ab173104c688b85470d5504b60228ee5084904a659c8486824f1a2c641411d88361c3436690f323b9046608c811d18c1048e11a87a0823f13f488a411d885610bc6244119885a10bc6184115917609ec4a34111801a1e12082c68f14a1010608289f5008208b411a91dc80830dfc08283b70dba0d341a18d4907621b34368831b0222010418186bf04de363c34f847482230dfc181827681d303d40748458821f18543e3410d804e1162084cd651bf638bc6d68e1b02b6221207ac0f50212126424d8d648213358424e8ebe820b135c2e085c7156e0c0c0f2930881e703cc87a41039c5e35940ad8dfa81eb3ab4754849f1ab1013e027845881e7397c20f40e9882a0cda067cf131485033612d9262818715fc74940ab8d162e5204fc68b15a502561448f7f0e9d017637c805c81231c6c2c88d7680eb154c081406b8a9e086c20b85b080c703440df82cb041100f6406867109860634015403384fa0e4200cc6f904aa39d434f886e801b00f40068b5d007a0034019804300c63d045be806b16e6171c00c9261019e2d4401d813b0e1201bc5cb8835170e1b841234019807a00340198915003219b2035c03d001a00cc0318f4116fa1a445c9806b16c610ac09d8b971ec220d43f58189170e01be6ab820680d700f400680330d222e4c035811f0612245a035c03d001a1a445c987010456245a031c00d007a2e0c37180430e0620d43f5883300c62d8c0358b7d1cfa14fc95c8f1317262dcc21386d9026644ec01d8b5103ba2ccc3078f8280d7003401e8b8300c62d8c5c68033024201ac5b985a514f21a4c8738b9280d71b8c0218703107a204441d87e10a3a462c04885c9170e02d473a84271d8a2e5a031c03d001a00cc0318b7d0b2a4b8c92940638dc600f400680430e0620d43f580331e26109c031852d1abe29e4349816b1725018e01e800d0dc6010c38188350fd63c4c2138b730d222e4c32186490c1e01ac031803a80d700f40068b730d222e4c11d891680c7010c5c6869117261b643718703106a1fac789853f1066077426c84d516a242843ea8b86801b00cc00681f1001a00cc037806b00c600f403a813b00ed01d60f180430e0a20cc34787f5218e29bc53889351b6e14fc28b85c902763d5453b406f80c6003401e936b123101ae019800d00c61da401e868d12060872032c2db0e49018e019803d001a218c09840579f5e2d2a006c0570266003202bc06500ae018c035803d0066010c3478a6f14a60674534830d0276081c53b919f14e501ae1e08063254e0032032c063001a010c384883510661fac863868f007a015c0318a6f14a629c429f8f130dc6109c0ce8dd314d2)) (q (ReplayFast.packedGroup 6 0xac7cb815082d704dc00e8bc10dc21c1441a87a9102e010457c8007041e0cb435d8123177e431c0a8cba90d1a2f0a003c04115f205441af802b02d614b43f587a9000e357c08384270acd05ae5d4812d139d05460208af91ea22f140a8816b177e064441a91990d262a1417c820f01a2274a0c8c9371b4e09fc5e0416b80563d445e2801d00822be48fe87c91782083c37082c282a300ac49b8151018a2efa0a8c107005627844e94123805618fc348842724422ea2015c16b00562f141af8ba303222f0433c804115f205443e28d2f0dc21c0c41a87eb024624dc78d86bd0ac6065c05d41e3890615bc94b4151978a2e8c5e0867902a216f20cbc02b06be2e8c49b842708562ea41118f62832324dc13f416b82d63fc45e0416b824600ac1af8ba30c9601047a88af9169a479c93787ad0fe2455c511859703f60f3c8be8bb3177210ac1a08ba88247083c0918137950a1a3c5e141238b7a00ac86383c1265219240919342805700ac5e285bd1746010457c8137169a1b940b38bc10cf21c0c41a87a9238e48fc1624167808213ec57c41378b7a04dc6de85bd135215aa09bc02b178a00742de8ba3178204dc0a8cbb305464b5a09bc5bd00562f141698937268a009c32c402b8b7a1c2c0158135a2ae288a066c2350e160d7c8998bb280572ecc11a8ba302aa24dc7a89345169a04dc0668bc10262119c020934124762be401581350f4e439c8e38ba91ea22f0c21e8bb9099605440b5413597662d3409b86eb0f621fd41198587078617246f140cd8e2203347da40539ea22f1200dc5dd1cea014c00d405d995234742488d1480a7017402940c39436299c0858ac480a7136c2ee85b503d6104c00685dd0b6a01041a4813504023e3402980c30d9616ac0c8805907c60b640f1838b03ea390a061c041082600342ee85b51f1a014c36586c10b56059c0c88059221244141fc81e30716065c1cc80c31b3e2b2a100c4db0bba11a209ac4db0bba1ca435286a708e1046e349868b143104062ba8a1c81f70f440e240a18c92190c310865880e30f4c1ed800c80471c9c08086d4803f007c03890f6803f007c3c6874d00e2373c02086670bc218e40508930803f17842f18d2f01f6199c699811b00e21b642e090a721661d0c306845b004604b40068e9b068a007c82c826904ca096c823411b8b7e01c608d80710c021d04359801704ca3a6a038ca03245e0ad403881350f960f0408f4135a45e180c36c82b500e204d435682cf214e0fc2038c1e304021c5c30285350bbe046c36c912500e20ff47b686ad1c7a212c351827480e3046c11880710e2e181429a85df1a66199c8db8729206600340118638840334cc08d833507f608048db838a84030fec5018d3306f600341e091d6829f1d04917411ba1ba078c10086450d92046c35486010e45046e08d820107fe0104322838b0d5648bc3a08721003e0cac819814e857b04b48eb411b8236080435486010c8a1b24391411b8d56046c15e87210c090af6100864505f23c8c36486d105a20384352819301f61fe42688e65075a04b408a420184020af432486b31dca09da15ec3fb056a046c84142b58db23bb2100c6ad040204b4006827989a20af2100c6a50d4e1b642e090a720a211c48598ed7002e262c45d411b8bfe48ba04ec11b013a063c99987150d8e0eaa0ebcd2f11a9046e08d84c10116075c3d58fd683af02740ce411d862e0a2a08dd06b0d8a490a04ec5b907663aac84189e502c60be408d82b90562027414188070239046e08d85b907661c6484189e502c63aac0eb8283055a09e20ebc2f90d8e0ecc0b182b5074a0274413411b9d56130c26085a9011a0ecc2dc8d67095e03446cc82010eb20a0c01582230236202c17b41b3831e16ec84085d90d8e0be40d9858505c20f7c39081d70d610d362e2890c86371e7418d4241a18e0d320dfc3e10239017e2a0805e8373171c1e080a3037206fa00ac029002a09021afc35f157a316c6e2868d218e30aa1b2c87911310d7e3478c5a805b402401640ad815a0b4441c435180860d2201ac7450ea200d21a7cccb0e3109e6111839c837306e413c916286970c3438488571e360d2c41f434d846204b217bd0c70782357c4418011082e13043ee81bf01a20bdc27041db81a210246cc415982b2076a172c31f05c90d2e10787d310550d26649868d0d1e1a2c6268ae3218e323a061ce9d018637821a1c50901750d062dc839a867f1d8c0f280ba86730eec953433383d24a2a066c61f0dde0332197c7a90fd60cba075c3af07aa1acc35684050b3e063435380ea865f0cbc35e923086571b24368933f26790c9e28887aa863b46f42399256863706ec0db80f906a10c6613686fd063204e431583c123b90c66136831910fe0e1c26885f1078224ca18cc2550d3e19aa18bd2730f710c5677e85471f5a139a189c0ad07c50c3e07a84811ab5043693e9304802300440864309803a3a6a180d0e1222e1c8a177ca9725be2b4a025cd7100950b4e3b6804a858b207c02542c39f220cca011c0b30046122400b808b141227344c0890b022b045450742bf8d1a322a062c445018a190a039c3e100e50af637c84b0855f1bf46e982550f0107c61dd81f085470fdc7d6864280a3190c32280510bad0a7631284ea851f0f04961428d8a7e1b9c45042859dfa119427642818d8e) (ReplayFast.packedGroup 6 0x166038868b00e21a4c45a80590b4a26d202cc05900861c2441a87fd0f76020404287df13aa027402080f280e3016403883e5001a01f40408083008204a441a883f0f7620743e9807f115e024c1e183dd01e603ec34b868d07d20e5449182df037d024e03f88af025220d440e87bb0082016403883e5001a024c07988f301f5024e0a4809281f702140418142812701fc4578129106a20743dd804100b201c41f2800d010a020c4fb814d0c2a0f74479868880ff01f413f407180b201c403f8043012603ec758890e812701640388093038a1d940a340fb80b201c400e80930eca052a03fc0590086024c7b380590482053c85e807f010603ec2e890731b1903ee04990bd1ece142c91d8059048203ec0428083073e133408e8e6e829f0164042807f008604b432484dd1f8a36aa0a5c7050dc222ba0a3cda7115d03ee049814701f505061e880ef86ee03ba07dc071012601640e281e7121e1b94021870500b101c604988350282052c02087bb00e203ec3dd814e81f703ec02c407180b201f4040808500fe020c0a6809d0b76063c7b68cad0b0a1b1c66a8cd30a1e0b845008071055a17f20a5c83500821ff43dd814b029a053e34580f2829b351446f414b80b203ec040808513a21f7c43f89ae828305040a4c05904824cd20a0c8350282051e03e85768287185434441418f761ea404080830082050466788e3117d05060208059010a020c46188f523ce083c3248f671a5e010c0968fd909ba39ba079c03b199e24fa049c093003e03cc4ae409392c61a2c4ae8129106a1eec3fe81410082024a0a0c081010a0ed40ce929312a21f7c0d9895682530164021870881e71a2c4b140d385424ad2049c8c9199e247202cc059141a016406980931171034e02c814081271a2c4fe90c70d1a268202cc0f3012604a40ce812900fa1bb40a4928f029601646f191ef26c604fc06983130ea5034e03e80bb068a0204041846d1c1211f406980d706b60d6440d40598296052409486ed0dae0204041814d00b23cc40a18041028e11b403e92bb013618e20a1c37d1c1101660a5812902920534236928f0dda010436b807d00b2179c2648f071df6026c438832880b3052c0948149029a11b426f8721251e1bb403e85ed0b7601641d3809b0285016621186d70102020c36a805906a6382202cc083010238446b48e050ee622bc02c865b1c190536376813e82971bb4094813f0292052c947814d0b5209320a6c07f0106378c9b183e306fa360a0a4c1290dda02040428083029204fc7074149825205240a5c6d7033e068438c41498dda021403f8083027e3622094c3c1257a0a3c2648129010a01fc6d4412987821b5c83481490082028c09485a5029a052c348898882970204042814b0fbd053634889848297052c34888d08297200c3e08ccf0d22248a094c1490082020404281291272274446f8ccf0f7e169440087df135d04a60a4812901464cb43768081010a020c26482d51c1d052609486ed0132028c1e0807d0102021404181b30276132470782a90e8d04a60d08dcc8127024c1e09298812703cc02080930b8201f485b8535029d024e04988810d2a234403e876e81274a648ab83b50386052c38583b5029a024c7f883b5124224bc040807f115e04a42338da5033e3862049c149020e024a0a5c10b0292221c00f814a83872154349801f10e905364a88869134e24a466787bd0f6a1f447a889068297042c3498149127105063478a0c81e71c3c0a5887d01e625141ea82a681e7021404081410e1e276c43f89bb0fbe200c3e08ccf01e5052e0a0870f13b60104477814b10fe26ea0a5c10b212505268568cce82831c3c2dd8a0d0d16185c4fe40f3808223ba077c0f306060f5c0ff81f08143070c066409184e20d5413b4051829a1be43e280ef04fe1eac0f186ad00a2190c32480a10da2052c119934e80a303bc13f814100a20534077827f040210646a340518f8a03bc3d582010d660c74144819701b2014407180410292052c048932b19e5014637c86d907822d1c84182290ba61904028831f05a908ce3908598840303bc1f088d681df005c07741ff802e021c0458089071e0f2c444414d87e60a940a6811e83f7005c046808b01120e3c4788e9683eb007438441eb998a1c620e3c3371f5a03d2002d2870009064e2598192812b1be41d983dd24ba46ec04a872483873ecc00341438c7202ec39282cf0d61033e0678a3e82770bb43ba40ef9d3615e40778dfb011639c41ae835b0276022497f8ea5010e36b470d83450286071c1328e7e8287394471d836b221503be0458e710112386c74d8345028603bc3b5877b03860d648128ea48387022470d81430ee23dec0458e711fce39420d5c0410715065e3e283e10175064651b80b70d1e1a3450890c71465012e7da804a82d716e412b41678b7209420a0c44503fd03a624580e88233050408c41538782054a01ec5b90079054630a828c826f142c17e83b905560a1c0d58548826b2ccc00341238fd61ff402f40cd819a00ec345868d1676431c59040cd8386297a029c6d91e0500ae6e08e7f1aca3a943aa8e2e800f16f4003804115f249bc0158053178a033409a40538056014c0258231026d014e00381671699001e029804115f200740a88bbf0d2606445428835102e1ea4003820f065a1aec091415182d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c54050406b8bd201041dd80e503ca19cc0e782490472179c2e4801b084e03bc06880cf1c0601aa067c5f5019e03348be835e81df16ec0778eaf0e4903be11782210aba16ec2f4880703b6479444985b081cb16ec10d40c787762634201889105e50316063818113ce0312063c0c70d8207e2063c0e5018e010c71e87270e461a944f385bb0786071406081e70ce6079404c8959020e257c5a786e506161c1441a87a907d60cc2072c0c71c7a071406081e70082238407285b91e061b1436081670e4e1c8c33982fb03b5039671e81c503ce035e0208f4a818f079c8ee8e3d008203040f38edd02ce16ec1dd8169008647e42568eaf2362143408381e5013606ea062c5bb0b5a06f42d786cb0ab6144439384c71e4219ca060c01b033a010c1ea82f522be21740b283af0492169c0ef81e7003601046a890a3038a22c438188350f52073c2e48f15019a291c1af92e9171501de03b803b06c61a3c30a8a5314aa29740d18a5a80f30e1432c807902fd02a60fb815e81231b9c482408d80a2015a03ac1490e3a008a028c3b31c2e1b4436486211b26052402880750e4e0f7c25786b301b237d203ac3b31b261b64840813b265a1c841b284af0d66139415c823d0c6d01463568725067a1c8a000c5a50001012e120800f001900f6007800d069200f453d868f173100f6007800d2476014402584270c92190c954820f0c1e01d404691e70f4e024490b854123ae00f45684091884e192410791e70f4e190c30792a900a248ec347800f001a485c34a8541189e00f4641408d8082482203ac0510096109c321860f0c92083c020800f001a4824374830b23ce1e9c03a868f242e14fc565407598f214fc39b40518002003c0068ed880971ba4007800d003e00ac1858051033a01bc3478c0718f22f3429f804b1e2501be565815115c90146015830b0dd2003c006806f00a22b940878ad080a3003c006801f0056067403786e90d1e301c5e68c830a820624025cd430fd21fcc3e687350f5e031c8f3402b8082003c00692088047052405d86390d5a0b3c392400f9ea21be499a813f003e014402582af06020f8407781490046003c04680a9002e39c475b8ebd040e3e040f6807b111e1a0c0818dba80471be40a48001003e014402583e100821b643d580bb0d5a1acc33a831d1ee6036406f841900ea1b440488323005649f4679872700463efc1a9817c80570c8c93885bb20d21c842d8819b118a03fc6da807d008600aa03ac00100960f8437c81490f5619d420c80bb0d66037c00f80510db21b5431080751e22045a03ac6590579012e060929507c21be409f804b00ea0d5a025c0431d360104077804b04ca3fd406b40c18e9a4a541f08845017501d600b81151ce1000687380750f8a470c144887f003e01d4028800d21ce1c2c3e291c30182000405480171302277450789eb134614ec25d851d1d75000600f807500a2000491d8d2f018a0c1435980df1145000643f8075028e09fc00f80511a5e4d143858659018a0c1435686b30cba037c26281ab00024c4a062c7c5017503061a68075a1ce047c062807521ce4d148e280e50b6e153c06085b10a9e16dc0cd857081cb01d435990e7003e4c2406f86ad0d4e051c086872701ca191431185591145039600f80750d66439c086930901be02a40a3934510fe1b649a0923b05fe039436a8641022f0c3c15940e58b220c946ae40d78286474203ac147003e4d140a4807523fa11143e4836125221aa407287250e460b3c1a189bd0bd900069a281170c46190c000864480eb439c00f8147029204cc355869f00ea048409587fb038e0aca03ac14b21ce035c03a81b081af012406b912d0c9101d60a390e702924d1426389ab00ea3d920a5d0e7028e052408f819282931a94460903c828f1bb443f86f9001a1b2492391d6828704b41078e59001a3ebc7ae81f4828302e41ec86a725a504de096820f008639648c48fae826b226c452412984623b62092c231158a1a54618405980b225f202ac05900a9047602c875e80170164005410580b21cb2049c0590f3d01a60f08068804b0824012829080a7014c0498d33024903ee0cb83051015024e0498d33183d024e07d8093020a1b2437690eb23ad041607d80931e5a488a07dc2a51235024e09d929506c9015e2ab8d2f1fb1014e04980fb00a6090407d8057067204b202bc041162603ec1078339266a010c07788210641014e04980fb0082010c19c812d041e014c99a80ef0e1220d43d4805723a1014e94a84f500a6397c98d8851265a19cc09b87ce81f702dc4fa8141038a041204ec3af07aa0cca049c093013a010407d8575163d03ee07d8ba70d1a2ef207dca0501f6083c096810598721a3463f40fb861a010c78d409d8126027417392fb01e72b343478c7e813b171c04e90eb0a5a082c94a9088813b0904551868f1839024e049809d016e00341ee884511da1d5a04ed2610127024c60491dd001a0f7400f8051236e4a542f64093812600341d9925d050621141ee87570d4a0d92049c0b7003e0034028809480af479c02b408582160cba01ac03505320a7c67a403599ba0a5c66f402f806a00ba041c1350199020639484f70c1101fe00f81d880fb01fc528868b0d1a01f4526407f820a286a03ed0c7147901c608381b880b301c402c807d0d22266a03ec68b00e1) (ReplayFast.packedGroup 6 0x3c8fc401f8082007c00791f91fb6475408d88a8803f010400d800507824a14149801d07c2013413f87a50612007c0cb87c501f602640a980b704d2009c0748d651b5a04bc07182e30841007e1848041003600141e0928505f20f8400e8345000e1acc69281491dc241a438c8095004a174c0d082b101b2096c29d888b003d0136002804a803f39c47528e510f2a386a00dc02b00a60f84003903f003e170400d80410782054c0b185ef08e202ec2be8183009a256404c822700e604ba029c05309a2047a029c3e1000e40fc00f85ef01764774024c01b0459001e00386c10092014c1e08ed480a71bb437c802b00a61e12024c0070df200ac0244053803e001a024c6ed00fd001e00380478df200ae002800c800f00ac00386cb0b7235fc0b381d6800f001c37686f916ea1a4402f8b94800f1bb400386c918621a4463081250c89001e023800706161b2402486430c8a109c10790d91e25011e37b86ed186e1a3463c402b800e1bb437a83490df21bdc36f86c91ff600ac0238c53170a0c2c02988a10c2a31e2029cc37084e10c43218c76808f00ac37686f9008e49d45ba40478056011c31580498dda0762023c6ed008e3204029848b0091011e0238007061600ac37686f71ff61bd41a486df0b9601ac0c58069208101ae01586ed00bf1b2470b91d6808f00ac37682bf188500ae37686f71ff6001c37a83490df21b7c023806900d6017c1af8b8f191231f4015872b15b101ae7fd8c53170a31ac63b830b242e1f9c45087a70fd220042138565020e0adc97c405f8dda1bd41a4804700d21be402f80aa80d3184430a8c9080bf001c18580470dda1bdc7fd86f506924bbc3f8805f0bd6315c73e8c8080bf011c05b86ed100a1e12023c6ed0dee3fec00386f506921be436f86c90c5643ac0248c151852011c30a830b1f0e2282024c6ed0dee3fec00386f506921be436486450c8634bc0988129084e0b242b187e90fe21fd4024805f170a486463c405f88ce3d5475b8e4d0b96193c9778b88809331c45c78c7d028a322a023cb9521d62d92015cb8f10264bbc3ff87f100bd001e3768041165a1bdc59a86f915e21bd41a486df0d92001c0238b430c8600ec213861502f200ac188830301d62bf2023c0410dda419c003c6ed00821b2470b8b2b168500160028241000a0ce4023806b07ae02c40368005025a08dc1dd8047000e078410283850092099c03b871b022601a40bb407783c208dc43f86d90082190c20e807908a901b6003806d0e46011c002812d046e01ac1eb80b110fe01dc36c80410c72190c27a81c880ef01dc003806d0e46010c002812d008e01ac1eb80b10c3e190431c8f67207a13d40f280df03c60b8c6ad819080ef001c036872300860014096804700d60f5c058887f07761b6402083e51f7e3d7c07c8719035e069c31c8f671efa13d4251810880db01ac39090bc80d7001409683bb008e001c03587252516079431c889103f5011e002812d013a0672003c005003e1b7c0218703106a001419c819d028e1be437a86f7008204dc03b4005800a47740358047000a0674003806d02d2050411186392405001e1dd81e51e42026c47b8244800b0014023806d038a01ac02080890496001c041808107b2237404281e507f219cc1d4823a810b23741ec80850176025c2fe40818086146402087270b9216948c880808107011c1124007808e089403680470496010402186df0e0620cc3fa87b1106a1bdc04480050a3207141dd806b0106083c17a826f000e0f0c0c686fb0c724b4a003c0a11716291c00387f718d902863dd8f1710da02849ae901881071c0c41987f5106a1ea40418f1710da3ebc050caed166e2cc49628100812f0f6446e8f890bb619ca044c0050a3201b40e280471dc21b042e38e5f0502072c2d280a3008601ac3848835107a204404b85fb039e022204bcc7b02460d7a040c0cd18f630fc5238c8701fa0d7a002c08100da02840f283bb05ea1004002809681430aac040c08107aa01b40f280a1109619ca050c08103ca02cc04b4081810a020405780978c7241da044c3bb043a11ea042c3bb0112021c73081b681030eec1758673080e026407382690bf9011e121806b010a02041ea8046810307a42e0846f10c2031c2f18080810b07a40358085012e1ca42f180c6812f11bc1ec83d50a4607cc416809b02f502160f483bb010a11bc291882d0bc61c8419f406d83ea20f44088e3d0b920f5c1dd806d06ee092420189ff026a073c2fa408585a20662035c3bb00820dd40728249018a17a411c806b03ca19cc0e780c1038a079c2f3804311621c0c41e8811106a1ea42dd822b0e4a1b2c3608f37010a041c8c980d6810b172400d80410d5e14642b885f9019a0d7c0428a4680d7010406083bb06ea039412481c503ce01ac06285e7008622c4381883d102220d43d485e90472172400d898d07b21c8442c8441060e02dc0508107111a025c86f86b0814302848c9918b164501ae06285e70086079c02083bb06ea039412481c511621c0c41a87a90bd208e42dd85c90182006c035898d080e19cc4ac8107014217f4458809904d20694073406b80820eec1ba80e5018a073c2f3804303ce09240e288b10e0620f440888350fd61ea42e480c1003601ac05a85f5019a0d7c050810b148d02d60e780430e0620d43d480b5020e)) (q (ReplayFast.packedGroup 6 0x406c2678cbb009e48a46688cc9003e338a014c05f001d009e68c8029001d008e6538023001e009c68c8029892e3492013c023001e329c03480270046329c00d87130db21b6c22984e3082a11dc267827b009e48a46718cbb199200dc01782bb03a23362013c00319f5009600186ac8047006c0118d2500061ab416e801710f1008e3608726803f0a7c0ac401b80061aca008c6d90dae1b740088c02802b000c01a8cb3195e0a546584011842e2c3a006c6550691000e00d8003001e0054006801f002214544c38023193e1aa402c4023802200fc1358d010006006c006801104d614544c3801f0062003a008c01f001a005400182f90d5200946508d1704ce008c0084025801a000c00f86a9002a003c24980291949007e00a802c801b0054006826104be3272006c01f0006006c098801f001a000c00786d90dae009432882f9069219ec56d4025804e009400a80431951009600f80150006006c38986d70692014c18a8024803f1b0c360866b003e487a029c01500061b6436b86db00a5007e00d8003002a1c4c36c86d70db6098412c8cab1952325c021801f050a014e2298061193d007e02180150036000c77e8ca30db21b5c3db82cd193e326c31d86851921005600a80030e26006c00f82850f6e3bf4273808f05f2016a00fc6d905f2477200acd250006003c24b8d18801b000c007801b0db21b0c36086db0dba0a4c006801504ce48a412c9263090a0172006c293001a007c0298ca700b7000c00d805b08ee003c034cd1300bf1274692405b80a6000c007805b1f8a017602e805f0eba328202fc48f092e327a02dccbd196e125c64a405384c209ac01f86c10d8619bc36b8d050d5219441a8403f84c2000c00d86c30d8237a42a3401f807e007c014c26b1a01007e01f800d003e000c0078029194a345c24b8d22807f003400f82930006003c01188c70053000c3db800301ea003a011c00300361c4c01f80231dfa1edc273402384d633fc1358003001e124c682401f8006003c00d87130db21b6c65c801f196a114c14284eb196e105c24a8459008a325200fc003001e126465e400d801a023c1498003001e006c38986d90db6007c692802300220a14229802900b2014c64f4059893a126465240298db21b6c00187130036023c149800d003e34940118011050a114c007826b19fa12646904011801e1c4c36c86db1a2e126424f8d0f00223282011cd190596000c00d901500520a2a00fc003001e008c24b8491003e3452011c023005b32a4013c26b1a09004622980110ef2011414e40238006003c2478d13003f0b2c00186db0ef20a2a006ccf70532338a001c00d0006005c682400d8006022c38a86c71b26005c043848b0db21b5c12f826b04ca33c46548cf9197a33947418115053200b4455834504d9000e001826b194e008c66c800d0046000c00f801b0e261c540ad815d004e06d407f8cbe804f00340118003003e056c00d8cd10e261c5436d86dd01fe03da00fcd250dae01f400e8303200d000e36b800d1a0a008c00d801f004e000c1308e4300b60d2402c87aa80b7010c6824027801a1b5c013401f80461b5c0068d050036007c0018027808601f200fc0270d861b04130840b12d9000e66b87130e2a327400f815d000607aa02cc6550ca633fc28a8d06804703843608022801b0c0c02c800d00861f9202cc6d70db20be43c240558086349200fc01f199900c624c8cfc80370c0c36c86d700360be408840278d861b0405c80ac8037006c38986c70e2a1b6c36e825500b6083491e87aa803f32740ad8cd680371b6c00d8007004d006e00f80dd00361b5c178826b00e6341467f8e430caa0d4200fc01b0dae007c181805f004e0d24034820f04e6401c02a8cf1195200c465482f10d8a1eac27886a11a4e01b468e90c10cb60d6c6948d0d0d520b1c0e6884100b2348a02ac01b0dae017c013834900d20bc402a8c99006201ac3d5806d904a1e1a035c57919d2194424b86a919da032c0b0832719d50156181801f00361b5c02f8027069201a41078273200e0c1417886550ca601ac1ad87ab0d4201b401880731a3e342468d86a9058e073402a8d1680e720942c7406d99421454655406b8dae017c1a486530caa006c00f8303060a009c034820f04e6401c36086c706da01ac68f8389035101ae02f802705e201ac41286aa80d7006c36386c10606007c36b805f004e0d24034820f04e6401c1b683050d8a0e242c9406980d2340c1328cdb0caa194c6708ce70a2a1eaa02fc05f008601a667282651a09017e00d801f0606083c1399007003a349200fc303003e0be436b86d90221014e24f8d10804f0be436c86d70dba005c46d84a719c9009664c8ca10cb632aa00fc01b0d8e083200dc25f1a05003e6998439016e003c01580d5068e023455440078056001c1208024800f009402083c102c60f84003801b02a602bc17c87468037009402083c102c6006c00f802707c2001c7c482f9078220243a34027878206cc1ee82e501290096002801b03ea20d40ce8025003e1fac3d48007001e47742838fdb027e009c029868b15163ebc31e846b03122b246bd8ace80a700744558a8715ba014c6ba869f078603c40df4053861a07d4419801d15b6185412780910a822b1c6bd8acc804f07d441a87a90d261a3c5e48faf05360dec73140258082) (ReplayFast.packedGroup 5 0x7d441a87a900820674022404b800a012c00385a523b9012600385a5009a13bc0034045806a3ebc8fc4043891a070420881d5023900fe0ce8a86806b02f45e4400b801600c62d28006804b170c012401b8a3e024a005c93308c61a4c11f862b04da091c0188693000e04f400783190ac201040fa883b103220cc00e80350f52027c34588cd23f222cc3708611061a3ebc7d9821904260774083853d01da0cec84785910036166c0b587ab037e1a5c3c7865f08c2002a00dc13d001e1be400085eb1592065c3e2801b006f026c12e4035906a07d41364017802e0762018c6f908660f8481f8049017500be0ec801719220b9c8ff402d8c1e21ea014d20b0231009e7d78fb3041e01c2001c00302e1009600190808047000c031402180064cca00fc003214d006e0018f06802f000c89d40158006080a009c0030da900460018718801b169442f8a868013000c77040019a6600240038001001a1694079400d8012001c2d280010d262b3c3458acc8017152c0054009801230f43468c828013049c64090c72445000e01280551a06005c00182630011000e00180170952006a004ccef1a4a1b0c36086d71a3219bc0064003802a340c00b801f00061c54008838506f6098c158829302e605b40aa801319b233ec6688cef0012342c88280be803f09a400b4011801e015400186d90dae1b6c010801115be2b142178d13003e1aca008c013002e340c00a81730e261c540da838506f601546718011000633ec0118295220a33da010c0171a0600540b980130e261c540dd40158042004e02a8d03002e000c38a86d70db61b7406d817504d205bc03d879d0026011415c80270186005416b828a804f000c38a82b90e261b6436b834f1982330c6638d6b0c760a7c56f40238006342c67d83e719b1008600b87130e2a1b6c36e831a803f1b6436d87ec802f008400f80030d6614dc01180170db21b7439e83a904e1008e00f86c10046006c29b85350e5e203c010c023000646fa00bc6db003e006c29a852d0046000c36c86c10e2a1b5c36e8017000e0084397827f00ca3b241a4801303fa0ac486f801514f62b1455c8adf14ce0c2c218806e8043005c00f801b0a6a14dc01186c30d82179c0ab80650042061c43c40178036094c00f80170e261c5436d86dd0d8a009c07d93392479009e3898023004e007a00bcca7003e00a400d84a500061ab400f85370046344c67d8cd11a4a417c06480170e960e2439c8d0b058220bc1748cd907ca0fb437882db02aa140c677402980061acc011858d003e1c4c013c6c10d8a14dc29a8074803f329c01180030db21b6c013802919f6344c22987b7082a))) (q (q (ReplayFast.packedGroup 4 0x1eec00e83450b363bec2fa85f305420a6c01b81d30a360fa483a8197078e06140338c750a8a010a001c005009a002c0258007005607d441f87d31cea000c2d2827d008a00346008c8715ba034c525400d8d1e0124026800b000e012c0158e75000609f42d2819d001a000400281f5107e1f4c41e8811106a1eec00e800f008229844538a9715a62b6c54382ef0dc20c3478a85fb07de00cc2e685cf0035000e001804d0016001c63a868f0b4a2b1a006c003008e001c025804f089a013401581f5106a1eec2e280410016153c41180a70052060400a8023014a011c00388230096153c2e2804f089a00a400a8023009a002c01a804b000e153c0158047009e113441185c50052005401180a7030201340fa88350f7601048fc81950ba9000e024802b0af20064005804d002232346428041167e1b8c003802b03ea20d43fe88330006000476385430d1e19fc0ee800c8007001c015804b009e113421d800b009a27c42c88c8d00822cfc02381f5106a1eec2a78823014e000c5e3818100461bcc56d40118092013c00780470096001c21d844d084e00ac0fa883b0fc200742e284a10a3223642c88011207a46dc39188710d2e026c3c7802d0b11013e00390970aa2153c02585c5009e46140258007035a1412027c139000d0116026800b0056) (ReplayFast.packedGroup 3 0x14020800b001a001c5848027152d001e0068049001e000c026800b008e012c003804f0876113401581f51076206441a87bb0f5200741a28041002222ac53088a70b223ebc1868857006600e413f8adb0dc21854127853d01da004c31481ef043e1e247c581050d3611843314011871a0b9c025400d809a002c018803e80070014026800b0096001c015801d0082300401d800315ba0d2c0128bc88007013400589f90006012c01583e1001a00042f488d4801b013400580051802010401d8049001e321c149819d1792001c01581f5106a1ea47d78211042a000c2e4841113f227cc025804f087620fc3e9883d1022)) (q (ReplayFast.packedGroup 2 0x283c002808d04fe00f2002c003000a00bc3498ae505ce0762000c003000e002400085a518c9002612580078006001c8eb40018006001c020803b000a2f34186807d226e44cc00080a918f1001e001833900121e12002c01f000606740288016800700ac025827900061a3c026804b005607d441a87bb0f52) (q (ReplayFast.packedGroup 1 0x2401e80048007015c001400984fe003417c8ff100021a3c004400d8d3e1ab2005c00100071a2c001802e8013000c45d400580061e12000c0030002) (ReplayFast.packedGroup 0 0x802100a234cc00540019a66000400180070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27805 : (runProg 6 (evenMask 217) (s27805,get4 s27805 0) p27805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27805 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4694 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1654 u128 128),(R Z5639 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2489,Z7295,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5225,Z1046,Z1046⟩,⟨Z1813,Z5826,Z1813,Z1813⟩,⟨(R u54 Z2726 54),(R Z7734 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u65 Z427 65),Z4327,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),Z5342,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),(R Z6550 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨Z599,Z4508,Z599,Z599⟩,⟨(R u84 Z1434 84),Z5476,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2210 u44 44),Z6971,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z4800,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),Z5687,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R Z7446 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4224,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u54 Z1089 54),Z5249,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1839 u44 44),Z6002,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2857 120),(R (R Z7772 u44 44) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u78 Z479 78),Z4375,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1276 121),Z5366,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u56 56),(R (R Z6674 u44 44) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u78 Z687 78),Z4547,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1487,Z5522,Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z7009,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z915,(R Z4864 u117 117),Z915,Z915⟩,⟨Z1749,(R Z5734 u117 117),Z1749,Z1749⟩,⟨Z2596,(R Z7590 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),Z4258,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5272,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨(R u121 Z2949 121),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z518,(R Z4408 u117 117),Z518,Z518⟩,⟨Z1339,(R Z5404 u117 117),Z1339,Z1339⟩,⟨(R u57 Z2089 57),(R Z6791 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨(R u7 Z713 7),Z4594,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5567,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z5202,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1768,Z5777,Z1768,Z1768⟩,⟨Z2635,(R Z7646 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z368 71),Z4292,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R Z5303 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1961,Z6374,Z1961,Z1961⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4450,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1381,Z5448,Z1381,Z1381⟩,⟨Z2136,(R (R Z6874 u44 44) u108 108),Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u78 Z796 78),Z4652,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u127 Z1597 127),Z5602,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2433 127),(R Z7256 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4704,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z5655,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),(R Z7333 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4200,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5230,Z1070,Z1070⟩,⟨Z1817,Z5841,Z1817,Z1817⟩,⟨(R Z2745 u61 61),(R Z7740 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z450,Z4334,Z450,Z450⟩,⟨Z1235,Z5346,Z1235,Z1235⟩,⟨(R u71 Z2012 71),Z6574,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z621 u14 14),Z4523,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1440 84),Z5486,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2226,Z6976,Z2226,Z2226⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z4826,Z897,Z897⟩,⟨Z1720,(R Z5703 u117 117),Z1720,Z1720⟩,⟨(R Z2556 u117 117),(R (R Z7464 u44 44) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4230,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨Z1851,(R Z6022 u116 116),Z1851,Z1851⟩,⟨(R u120 Z2914 120),(R (R Z7808 u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u78 Z483 78),Z4383,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1282,Z5376,Z1282,Z1282⟩,⟨(R u120 Z2064 120),(R Z6710 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z692 78),Z4558,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1497 u125 125),Z5535,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,(R (R Z7023 u44 44) u108 108),Z2336,Z2336⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z4889,Z935,Z935⟩,⟨Z1754,Z5741,Z1754,Z1754⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7601 u44 44) u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4263,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5281 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1921 u117 117),(R (R Z6154 u44 44) u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2955 121)⟩,⟨⟨Z529,Z4422,Z529,Z529⟩,⟨Z1355,Z5420,Z1355,Z1355⟩,⟨(R u57 Z2102 57),Z6818,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3355⟩,⟨⟨(R u7 Z722 7),(R Z4608 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1558,(R Z5573 u117 117),Z1558,Z1558⟩,⟨Z2401,(R (R Z7198 u44 44) u108 108),Z2401,Z2401⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4011,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),Z5208,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1779,(R Z5792 u117 117),Z1779,Z1779⟩,⟨(R Z2660 u116 116),(R (R Z7663 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4299 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5316,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z1973 u118 118),Z6422,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3033 57)⟩,⟨⟨Z575,Z4464,Z575,Z575⟩,⟨Z1391,Z5455,Z1391,Z1391⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6882,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u78 Z800 78),Z4666,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5610,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2441 127),Z7265,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z869,Z4772,Z869,Z869⟩,⟨(R u1 Z1675 1),Z5666,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z7342,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4209,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1075 u117 117),Z5237,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1822,(R Z5858 u117 117),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7752 u28 28) u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z462 u14 14),Z4350,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1248 57),Z5352,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),Z6610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z644,Z4530,Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),Z5494,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2237 u108 108),Z6983,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R Z4834 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1729,Z5715,Z1729,Z1729⟩,⟨Z2564,(R (R Z7508 u44 44) u108 108),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z325 71),Z4236,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u118 118),Z5261,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1867 u116 116),Z6054,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z7819 u44 44) u108 108),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z493,Z4390,Z493,Z493⟩,⟨(R (R Z1312 u28 28) u58 58),Z5384,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2071,(R (R Z6744 u44 44) u108 108),Z2071,Z2071⟩,Z3319⟩,⟨⟨(R u78 Z699 78),Z4570,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u126 Z1533 126),(R Z5547 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2346 u125 125),(R (R Z7049 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R Z4899 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1758,(R Z5757 u117 117),Z1758,Z1758⟩,⟨Z2619,(R (R (R Z7628 u44 44) u108 108) u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z344 7),Z4271,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5290,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1925,(R (R Z6218 u44 44) u108 108),Z1925,Z1925⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z544 u79 79),Z4431,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1365 u28 28),(R Z5427 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2117 121),(R Z6842 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨Z764,Z4627,Z764,Z764⟩,⟨Z1580,Z5588,Z1580,Z1580⟩,⟨Z2406,(R Z7225 u116 116),Z2406,Z2406⟩,Z3618⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4022,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5213,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1791,Z5800,Z1791,Z1791⟩,⟨(R Z2664 u116 116),(R (R (R Z7683 u44 44) u108 108) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4308,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5325,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1977,(R Z6442 u116 116),Z1977,Z1977⟩,(R u121 Z3047 121)⟩,⟨⟨Z584,Z4482,Z584,Z584⟩,⟨(R u84 Z1422 84),Z5459,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2185 u108 108),(R (R Z6913 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3428⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1633,Z5619,Z1633,Z1633⟩,⟨Z2463,Z7275,Z2463,Z2463⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,(R Z4780 u117 117),Z884,Z884⟩,⟨(R u65 Z1694 65),(R Z5676 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),(R (R Z7379 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u78 Z287 78),Z4214,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1082,Z5242,Z1082,Z1082⟩,⟨Z1830,Z5978,Z1830,Z1830⟩,⟨Z2838,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u78 Z472 78),Z4364,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),Z5361,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,(R (R Z6638 u44 44) u108 108),Z2030,Z2030⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u78 Z681 78),(R Z4537 u117 117),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1475,(R Z5504 u117 117),Z1475,Z1475⟩,⟨Z2241,(R Z6995 u28 28),Z2241,Z2241⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z4853,Z907,Z907⟩,⟨Z1741,Z5726,Z1741,Z1741⟩,⟨(R u54 Z2573 54),(R (R Z7548 u44 44) u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z332 71),Z4247,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u118 118),Z5266,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R (R Z7829 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z509,Z4399,Z509,Z509⟩,⟨Z1328,(R Z5393 u117 117),Z1328,Z1328⟩,⟨(R u120 Z2076 120),(R (R Z6775 u44 44) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3326⟩,⟨⟨(R u78 Z703 78),Z4582,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u126 Z1541 126),Z5559,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5197,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1762,Z5768,Z1762,Z1762⟩,⟨Z2629,(R (R Z7639 u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z364 71),Z4282,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5296,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u54 Z1936 54),(R (R Z6334 u44 44) u108 108),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z548,Z4442,Z548,Z548⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨(R u121 Z2125 121),(R (R Z6859 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨(R Z779 u14 14),Z4642,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u127 Z1588 127),Z5598,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2427 u63 63),(R Z7248 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4030,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1023,(R Z5218 u117 117),Z1023,Z1023⟩,⟨Z1797,(R Z5812 u117 117),Z1797,Z1797⟩,⟨Z2674,Z7698,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z418 65),Z4318,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5333,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1990 7),(R Z6486 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z594 u108 108),Z4494,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1426,Z5467,Z1426,Z1426⟩,⟨Z2189,(R (R Z6955 u44 44) u108 108),Z2189,Z2189⟩,Z3441⟩,⟨⟨(R u1 Z825 1),(R Z4680 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1640,Z5632,Z1640,Z1640⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7287 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4695 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1655 u128 128),Z5641,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2495,Z7308,Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4192,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5227,Z1051,Z1051⟩,⟨Z1814,(R Z5833 u117 117),Z1814,Z1814⟩,⟨(R u54 Z2729 54),(R Z7735 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u65 Z431 65),Z4328,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5343,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u7 Z1997 7),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z615,Z4514,Z615,Z615⟩,⟨(R u84 Z1435 84),(R Z5477 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2212 u44 44),(R Z6972 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z4819,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R Z5689 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4226,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u54 Z1092 54),Z5250,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1843 u44 44),Z6006,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2858 120),(R (R Z7778 u44 44) u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z480,Z4379,Z480,Z480⟩,⟨(R u121 Z1277 121),Z5367,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2058,(R Z6682 u116 116),Z2058,Z2058⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z689 78),Z4548,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1490,Z5525,Z1490,Z1490⟩,⟨(R (R Z2320 u46 46) u61 61),Z7016,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z4870,Z917,Z917⟩,⟨Z1750,Z5736,Z1750,Z1750⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),Z4259,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5273 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1902,Z6126,Z1902,Z1902⟩,⟨(R u121 Z2951 121),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z519,Z4414,Z519,Z519⟩,⟨Z1340,Z5406,Z1340,Z1340⟩,⟨(R u57 Z2095 57),(R (R Z6802 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨(R u7 Z714 7),Z4598,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R Z5568 u117 117),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z7176,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z5203,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1770,(R Z5779 u117 117),Z1770,Z1770⟩,⟨Z2637,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z369 71),Z4294,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5305,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1963,(R (R Z6386 u44 44) u108 108),Z1963,Z1963⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4455 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1388,(R Z5450 u117 117),Z1388,Z1388⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6878 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3412⟩,⟨⟨(R u78 Z797 78),Z4654,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1600 u79 79),Z5603,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u127 Z2435 127),Z7258,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4714 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1669 1),Z5657,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7334,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4202,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5231 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1818,(R Z5848 u117 117),Z1818,Z1818⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z456,Z4338,Z456,Z456⟩,⟨(R u57 Z1239 57),Z5347,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2013 71),(R (R Z6586 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R u78 Z631 78),Z4524,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1443,Z5488,Z1443,Z1443⟩,⟨Z2228,(R (R Z6978 u44 44) u108 108),Z2228,Z2228⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,Z4828,Z899,Z899⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨Z2560,(R (R Z7470 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),Z4232,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,Z5258,Z1107,Z1107⟩,⟨Z1857,Z6026,Z1857,Z1857⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z7812 u44 44) u108 108),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u78 Z484 78),Z4384,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1288,(R Z5378 u117 117),Z1288,Z1288⟩,⟨Z2067,Z6719,Z2067,Z2067⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u78 Z693 78),Z4562,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1498 u125 125),Z5536,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),(R Z7025 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z4890 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R Z5743 u117 117),Z1755,Z1755⟩,⟨Z2613,(R (R Z7608 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z4264,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5283,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1922 u117 117),(R Z6162 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2956 121)⟩,⟨⟨Z535,Z4426,Z535,Z535⟩,⟨Z1358,Z5423,Z1358,Z1358⟩,⟨Z2105,(R (R Z6825 u44 44) u108 108),Z2105,Z2105⟩,Z3357⟩,⟨⟨(R u7 Z723 7),Z4614,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z5577 u117 117),Z1564,Z1564⟩,⟨Z2402,(R (R Z7211 u44 44) u108 108),Z2402,Z2402⟩,Z3614⟩⟩,⟨⟨⟨Z163,Z4012,Z163,Z163⟩,⟨(R u84 Z1013 84),Z5210,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1782,Z5794,Z1782,Z1782⟩,⟨(R Z2661 u116 116),(R Z7671 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4300 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z5318,Z1210,Z1210⟩,⟨(R Z1974 u118 118),Z6426,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨Z578,Z4470,Z578,Z578⟩,⟨Z1392,Z5456,Z1392,Z1392⟩,⟨Z2171,(R (R Z6897 u44 44) u108 108),Z2171,Z2171⟩,Z3424⟩,⟨⟨Z802,Z4668,Z802,Z802⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5611,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),(R (R Z7268 u44 44) u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4773,Z873,Z873⟩,⟨(R u1 Z1678 1),(R Z5668 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4210,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1076,Z5238,Z1076,Z1076⟩,⟨Z1824,(R Z5864 u117 117),Z1824,Z1824⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7753 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4354 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1250 57),Z5355,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2021 71),(R (R Z6614 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z651 u79 79),Z4531,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5495 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),(R (R Z6988 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z4838,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1730,Z5719,Z1730,Z1730⟩,⟨(R u54 Z2566 54),(R Z7510 u116 116),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4237 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1125 u118 118),Z5262,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6058,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z7823 u44 44) u108 108),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z496,Z4392,Z496,Z496⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5386 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2072 120),(R Z6754 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3321⟩,⟨⟨(R u78 Z700 78),(R Z4574 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u126 Z1535 126),Z5552,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u125 125),(R Z7072 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3574⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,⟨(R u84 Z948 84),Z5193,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1759,Z5759,Z1759,Z1759⟩,⟨Z2620,Z7634,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z361 71),Z4272,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5292,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1927 54),Z6246,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z545 u79 79),Z4434,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1368,Z5431,Z1368,Z1368⟩,⟨(R u121 Z2119 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨Z768,Z4630,Z768,Z768⟩,⟨Z1581,Z5591,Z1581,Z1581⟩,⟨Z2408,Z7227,Z2408,Z2408⟩,Z3619⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4026,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5214,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1793,Z5802,Z1793,Z1793⟩,⟨Z2665,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z402 1),Z4314,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1217 120),Z5327,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1981 7),Z6446,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z586,Z4486,Z586,Z586⟩,⟨Z1423,(R Z5460 u117 117),Z1423,Z1423⟩,⟨(R Z2186 u108 108),Z6920,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3430⟩,⟨⟨(R u1 Z817 1),(R Z4677 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1635,(R Z5621 u117 117),Z1635,Z1635⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7276 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z4782,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z5681,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2524 57),(R (R (R Z7393 u44 44) u108 108) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u78 Z288 78),Z4216,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u54 Z1083 54),(R Z5243 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1831,Z5982,Z1831,Z1831⟩,⟨(R Z2848 u56 56),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z473 78),Z4370,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),Z5363,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2035,Z6642,Z2035,Z2035⟩,(R u127 Z3254 127)⟩,⟨⟨(R u78 Z684 78),(R Z4539 u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1476,Z5511,Z1476,Z1476⟩,⟨Z2295,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2295,Z2295⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R Z4855 u117 117),Z908,Z908⟩,⟨Z1743,(R Z5728 u117 117),Z1743,Z1743⟩,⟨Z2576,(R (R (R Z7562 u44 44) u108 108) u116 116),Z2576,Z2576⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4248,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,Z5268,Z1129,Z1129⟩,⟨Z1879,(R (R Z6086 u44 44) u108 108),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z7835 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z512,Z4400,Z512,Z512⟩,⟨Z1336,Z5397,Z1336,Z1336⟩,⟨Z2078,Z6780,Z2078,Z2078⟩,Z3333⟩,⟨⟨(R u78 Z704 78),Z4583,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5560,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7154 u44 44) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3990,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z5198,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1763,(R Z5770 u117 117),Z1763,Z1763⟩,⟨Z2632,(R Z7641 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z365 71),Z4286,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5298,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1937,Z6350,Z1937,Z1937⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z551,Z4446,Z551,Z551⟩,⟨Z1373,Z5438,Z1373,Z1373⟩,⟨(R u121 Z2126 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R Z780 u14 14),Z4643,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1590,Z5599,Z1590,Z1590⟩,⟨Z2429,(R Z7250 u28 28),Z2429,Z2429⟩,Z3645⟩⟩,⟨⟨⟨Z189,Z4042,Z189,Z189⟩,⟨Z1032,Z5220,Z1032,Z1032⟩,⟨Z1799,Z5817,Z1799,Z1799⟩,⟨Z2680,(R (R Z7708 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z421 65),Z4320,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,(R Z5336 u117 117),Z1222,Z1222⟩,⟨(R u7 Z1992 7),(R (R Z6518 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z596 u108 108),(R Z4498 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1428 84),Z5468,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2200,(R Z6957 u116 116),Z2200,Z2200⟩,Z3443⟩,⟨⟨(R u1 Z827 1),Z4686,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1644,Z5633,Z1644,Z1644⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z7288 u44 44) u108 108) u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4696 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1656 u128 128),(R Z5643 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7320,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4196,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5228,Z1054,Z1054⟩,⟨Z1815,Z5838,Z1815,Z1815⟩,⟨Z2735,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨Z436,Z4330,Z436,Z436⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5344,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u71 Z2007 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z618,Z4515,Z618,Z618⟩,⟨(R u84 Z1437 84),Z5479,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2213 u44 44),Z6973,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z4820,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R Z5694 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z7450 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z4228,Z296,Z296⟩,⟨(R u54 Z1095 54),Z5252,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1845,Z6010,Z1845,Z1845⟩,⟨(R u127 (R u120 Z2859 120) 127),(R (R (R Z7792 u44 44) u108 108) u116 116),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z481,Z4380,Z481,Z481⟩,⟨(R u121 Z1279 121),Z5368,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2059 120),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z690 78),Z4554,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1495 u125 125),(R Z5528 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2332,(R (R Z7018 u44 44) u108 108),Z2332,Z2332⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,(R Z4872 u117 117),Z928,Z928⟩,⟨Z1752,Z5738,Z1752,Z1752⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7594 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z4260,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1919,(R Z6130 u28 28),Z1919,Z1919⟩,(R u121 Z2952 121)⟩,⟨⟨Z522,Z4415,Z522,Z522⟩,⟨Z1341,(R Z5408 u117 117),Z1341,Z1341⟩,⟨(R u57 Z2097 57),(R (R Z6814 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3352⟩,⟨⟨(R u7 Z716 7),Z4600,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5570,Z1554,Z1554⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7181,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3610⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,⟨(R u84 Z1007 84),(R Z5204 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1771,(R Z5784 u117 117),Z1771,Z1771⟩,⟨Z2651,(R (R Z7650 u28 28) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),(R Z4297 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5308 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1965,(R Z6394 u116 116),Z1965,Z1965⟩,(R u57 Z3022 57)⟩,⟨⟨Z573,(R Z4456 u117 117),Z573,Z573⟩,⟨Z1389,Z5452,Z1389,Z1389⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z6879 u44 44) u108 108) u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R u78 Z798 78),(R Z4658 u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1606,(R Z5604 u117 117),Z1606,Z1606⟩,⟨Z2438,(R (R Z7261 u44 44) u108 108),Z2438,Z2438⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z4715 u117 117),Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5659 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u108 108) u128 128),Z7336,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4206,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),Z5235,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1819,(R Z5853 u117 117),Z1819,Z1819⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z460,Z4342,Z460,Z460⟩,⟨(R u57 Z1242 57),(R Z5348 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),(R Z6594 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u78 Z632 78),Z4526,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1447,(R Z5490 u117 117),Z1447,Z1447⟩,⟨Z2233,(R Z6980 u116 116),Z2233,Z2233⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z4829,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,Z5711,Z1724,Z1724⟩,⟨(R u54 Z2561 54),(R (R Z7483 u44 44) u108 108),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z321 71),Z4234,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5259,Z1108,Z1108⟩,⟨(R (R Z1865 u108 108) u116 116),Z6038,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R (R Z7813 u44 44) u108 108) u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u78 Z485 78),Z4386,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5380,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2068 120),(R (R Z6727 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3317⟩,⟨⟨(R u78 Z695 78),Z4566,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1499 u125 125),Z5537,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),(R (R (R Z7032 u44 44) u108 108) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3927,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z4892,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,Z5745,Z1756,Z1756⟩,⟨Z2616,(R (R Z7614 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨(R u7 Z342 7),Z4266,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z5286,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1923 u117 117),(R Z6194 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z540 u79 79),Z4428,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1363 u28 28),Z5424,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2112 121),(R (R Z6835 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3359⟩,⟨⟨(R u7 Z725 7),Z4616,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u63 63),(R Z5582 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2403,Z7220,Z2403,Z2403⟩,Z3615⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4014,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),Z5211,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1787,Z5796,Z1787,Z1787⟩,⟨(R Z2662 u116 116),(R (R Z7674 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4306,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1212 120),Z5321,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z1975 u118 118),Z6430,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z580,Z4474,Z580,Z580⟩,⟨Z1393,Z5457,Z1393,Z1393⟩,⟨Z2180,Z6905,Z2180,Z2180⟩,Z3425⟩,⟨⟨(R Z809 u79 79),Z4674,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5613 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2449 u79 79),Z7272,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,Z4778,Z881,Z881⟩,⟨(R u65 Z1689 65),Z5670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R (R Z7360 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z270,Z4211,Z270,Z270⟩,⟨Z1077,Z5239,Z1077,Z1077⟩,⟨Z1825,Z5954,Z1825,Z1825⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z469,(R Z4356 u117 117),Z469,Z469⟩,⟨(R u57 Z1251 57),Z5357,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2022 71),(R Z6622 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u78 Z679 78),Z4532,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5497,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2239 u108 108),(R Z6990 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),Z4843,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1732,(R Z5721 u117 117),Z1732,Z1732⟩,⟨(R u54 Z2567 54),(R (R Z7518 u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4239 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),Z5263,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6070,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2939 57),(R (R Z7827 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,Z4394,Z499,Z499⟩,⟨Z1325,Z5388,Z1325,Z1325⟩,⟨(R u120 Z2073 120),(R (R Z6760 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3322⟩,⟨⟨(R u78 Z701 78),(R Z4575 u117 117),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5553,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 Z2377 126),(R (R Z7078 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z5194,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1760,(R Z5764 u117 117),Z1760,Z1760⟩,⟨Z2623,Z7636,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z362 71),Z4274,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5293,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1930 54),Z6270,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z546,Z4438,Z546,Z546⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨(R u121 Z2121 121),(R Z6845 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3376⟩,⟨⟨Z777,(R Z4635 u117 117),Z777,Z777⟩,⟨(R u127 Z1583 127),Z5592,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2425 u63 63),Z7231,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3620⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,⟨(R (R u84 Z1021 84) u116 116),Z5216,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1794,(R Z5803 u117 117),Z1794,Z1794⟩,⟨Z2668,(R (R Z7695 u28 28) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z405 1),Z4315,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1219 84),Z5329,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1984 7),Z6450,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z589,Z4490,Z589,Z589⟩,⟨Z1424,Z5462,Z1424,Z1424⟩,⟨Z2187,Z6921,Z2187,Z2187⟩,Z3433⟩,⟨⟨(R u1 Z821 1),(R Z4678 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1637,Z5626,Z1637,Z1637⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7277,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z886 u20 20),Z4788,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5683 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2525 57),(R Z7413 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z289,Z4218,Z289,Z289⟩,⟨(R u54 Z1086 54),Z5247,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1834,(R Z5990 u28 28),Z1834,Z1834⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7767 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z476,Z4371,Z476,Z476⟩,⟨(R u121 Z1271 121),Z5364,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2041,(R Z6646 u116 116),Z2041,Z2041⟩,(R u127 Z3255 127)⟩,⟨⟨(R u78 Z685 78),(R Z4540 u117 117),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1481,Z5514,Z1481,Z1481⟩,⟨Z2310,(R (R Z6999 u28 28) u116 116),Z2310,Z2310⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z4857,Z909,Z909⟩,⟨Z1744,Z5730,Z1744,Z1744⟩,⟨(R u54 Z2579 54),Z7567,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z334,Z4254,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1888,(R Z6094 u116 116),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R (R (R Z7838 u44 44) u108 108) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,Z4402,Z514,Z514⟩,⟨Z1337,(R Z5399 u117 117),Z1337,Z1337⟩,⟨Z2083,(R Z6783 u28 28),Z2083,Z2083⟩,Z3337⟩,⟨⟨(R u7 Z707 7),Z4584,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R Z5562 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2386 126),(R (R Z7159 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3994,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z5199,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1764,Z5774,Z1764,Z1764⟩,⟨Z2633,Z7642,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z366 71),Z4290,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5299 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1951,Z6354,Z1951,Z1951⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z557,Z4447,Z557,Z557⟩,⟨Z1375,(R Z5439 u117 117),Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z6866,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R Z782 u14 14),Z4644,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u127 Z1592 127),Z5600,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2430 127),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3647⟩⟩,⟨⟨⟨Z194,Z4043,Z194,Z194⟩,⟨Z1038,Z5222,Z1038,Z1038⟩,⟨Z1805,Z5821,Z1805,Z1805⟩,⟨(R u54 Z2723 54),(R (R Z7714 u44 44) u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u65 Z422 65),Z4322,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1223 120),Z5338,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1993 7),(R Z6538 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z597 u108 108),(R Z4500 u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1429 84),(R Z5469 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2204,Z6959,Z2204,Z2204⟩,Z3445⟩,⟨⟨(R u65 Z840 65),Z4687,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1646,(R Z5634 u117 117),Z1646,Z1646⟩,⟨Z2482,(R Z7290 u116 116),Z2482,Z2482⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1658 u128 128),(R Z5648 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7332,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4199,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,Z5229,Z1060,Z1060⟩,⟨Z1816,(R Z5839 u117 117),Z1816,Z1816⟩,⟨Z2738,(R (R Z7739 u28 28) u116 116),Z2738,Z2738⟩⟩,⟨⟨Z440,Z4331,Z440,Z440⟩,⟨(R u120 Z1228 120),Z5345,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2010 71),(R Z6566 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z620 u14 14),Z4518,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1438 84),(R Z5484 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2214 u44 44),Z6975,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z4822 u117 117),Z895,Z895⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4229,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,(R Z5254 u117 117),Z1104,Z1104⟩,⟨Z1848,(R (R Z6014 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u127 (R u120 Z2860 120) 127),(R (R Z7799 u44 44) u108 108),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z482,Z4382,Z482,Z482⟩,⟨(R u121 Z1280 121),(R Z5369 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2062 120),(R Z6702 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z691 78),Z4555,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1496 u125 125),Z5534,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,(R Z7020 u116 116),Z2334,Z2334⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,Z4883,Z932,Z932⟩,⟨Z1753,(R Z5739 u117 117),Z1753,Z1753⟩,⟨(R Z2611 u118 118),(R (R Z7595 u28 28) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z339 7),Z4262,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5279,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1920 u117 117),Z6138,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2953 121)⟩,⟨⟨Z523,Z4416,Z523,Z523⟩,⟨Z1352,(R Z5413 u117 117),Z1352,Z1352⟩,⟨(R u57 Z2099 57),Z6815,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3353⟩,⟨⟨(R u7 Z719 7),Z4602,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,Z5572,Z1555,Z1555⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7192 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3611⟩⟩,⟨⟨⟨Z156,Z4010,Z156,Z156⟩,⟨(R u84 Z1008 84),Z5206,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1773,Z5790,Z1773,Z1773⟩,⟨Z2658,(R Z7651 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z386,(R Z4298 u117 117),Z386,Z386⟩,⟨(R Z1206 u56 56),Z5314,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1971 u118 118),Z6398,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨Z574,Z4462,Z574,Z574⟩,⟨Z1390,Z5454,Z1390,Z1390⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6880 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3417⟩,⟨⟨(R u78 Z799 78),(R Z4660 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1614,Z5608,Z1614,Z1614⟩,⟨(R u127 Z2439 127),(R Z7263 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z4716 u117 117),Z864,Z864⟩,⟨(R u1 Z1674 1),Z5661,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z7337,Z2507,Z2507⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨(R Z1074 u117 117),Z5236,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1821,Z5855,Z1821,Z1821⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7751 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R Z461 u14 14),Z4347,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1244 57),Z5350,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2018 71),Z6602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u78 Z635 78),Z4529,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1461,Z5492,Z1461,Z1461⟩,⟨(R Z2236 u108 108),Z6981,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z4833,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1726,(R Z5713 u117 117),Z1726,Z1726⟩,⟨Z2563,(R (R (R Z7484 u44 44) u108 108) u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z322 71),Z4235,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,Z5260,Z1114,Z1114⟩,⟨(R Z1866 u108 108),Z6046,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7814 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z490,Z4387,Z490,Z490⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5382,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2070 120),(R Z6738 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3318⟩,⟨⟨(R u78 Z696 78),Z4567,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u126 Z1530 126),(R Z5538 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u125 125),(R Z7043 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z4894 u117 117),Z943,Z943⟩,⟨Z1757,(R Z5748 u117 117),Z1757,Z1757⟩,⟨Z2617,(R (R Z7627 u44 44) u108 108),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z343 7),Z4270,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5288 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1924,Z6206,Z1924,Z1924⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z541 u79 79),Z4430,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1364 u28 28),Z5425,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2115 121),(R Z6841 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372⟩,⟨⟨Z758,Z4622,Z758,Z758⟩,⟨(R Z1579 u63 63),Z5587,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2405,(R (R Z7223 u44 44) u108 108),Z2405,Z2405⟩,Z3616⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4018,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5212,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1788,(R Z5798 u117 117),Z1788,Z1788⟩,⟨(R Z2663 u116 116),(R Z7676 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4307,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),(R Z5323 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1976 u118 118),(R (R Z6434 u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨Z583,Z4478,Z583,Z583⟩,⟨Z1421,Z5458,Z1421,Z1421⟩,⟨(R Z2183 u108 108),Z6910,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3427⟩,⟨⟨Z811,Z4675,Z811,Z811⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5618,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z7274 u44 44) u108 108),Z2454,Z2454⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,Z4779,Z882,Z882⟩,⟨(R u65 Z1692 65),Z5674,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),(R (R Z7373 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u78 Z284 78),Z4212,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1079,Z5241,Z1079,Z1079⟩,⟨Z1828,Z5974,Z1828,Z1828⟩,⟨Z2825,(R (R Z7757 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z470,Z4362,Z470,Z470⟩,⟨(R u121 Z1265 121),(R Z5359 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2023 71),Z6634,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u78 Z680 78),Z4535,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5499 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2240 u108 108),(R Z6992 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R Z4845 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1740,Z5723,Z1740,Z1740⟩,⟨(R u54 Z2572 54),(R Z7520 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4240 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),(R Z5264 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6074,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z2940 57),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z503,Z4396,Z503,Z503⟩,⟨Z1326,Z5391,Z1326,Z1326⟩,⟨(R u120 Z2075 120),Z6767,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3323⟩,⟨⟨(R u78 Z702 78),(R Z4576 u117 117),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u126 Z1539 126),(R Z5555 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2380 126),(R (R Z7091 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5196,Z969,Z969⟩,⟨Z1761,Z5766,Z1761,Z1761⟩,⟨Z2626,Z7637,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z363 71),Z4278,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5294 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1934 54),(R Z6310 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z547,Z4439,Z547,Z547⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨(R u121 Z2123 121),(R (R Z6852 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3378⟩,⟨⟨Z778,(R Z4636 u117 117),Z778,Z778⟩,⟨(R u127 Z1586 127),(R Z5594 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2426 u63 63),(R (R Z7244 u44 44) u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4028,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5217,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1796,Z5805,Z1796,Z1796⟩,⟨Z2669,(R Z7696 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z415 65),Z4316,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5331,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1986 7),(R (R Z6478 u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z593,Z4492,Z593,Z593⟩,⟨(R u84 Z1425 84),Z5464,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2188 u108 108),Z6925,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3437⟩,⟨⟨(R u1 Z823 1),(R Z4679 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1638,(R Z5628 u117 117),Z1638,Z1638⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7283 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z4795 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),Z5685,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R (R Z7419 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4220,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨Z1837,Z5998,Z1837,Z1837⟩,⟨(R u127 (R u120 Z2856 120) 127),(R (R Z7768 u28 28) u116 116),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u78 Z478 78),Z4374,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1274 121),Z5365,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2048,Z6650,Z2048,Z2048⟩,(R u127 Z3256 127)⟩,⟨⟨(R u78 Z686 78),Z4546,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1484,(R Z5517 u117 117),Z1484,Z1484⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7000 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,Z4862,Z910,Z910⟩,⟨Z1746,Z5732,Z1746,Z1746⟩,⟨(R Z2584 u58 58),(R (R Z7574 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z4255,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1898,Z6102,Z1898,Z1898⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7844 u44 44) u108 108) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z515,(R Z4407 u117 117),Z515,Z515⟩,⟨Z1338,Z5403,Z1338,Z1338⟩,⟨(R u57 Z2086 57),(R (R Z6789 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3339⟩,⟨⟨(R u7 Z710 7),Z4590,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5566,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u126 Z2388 126),(R (R Z7163 u44 44) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3996,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z5201,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1767,(R Z5775 u117 117),Z1767,Z1767⟩,⟨Z2634,(R Z7643 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z367 71),Z4291,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5301,Z1182,Z1182⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,Z3018⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4448,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1379,Z5443,Z1379,Z1379⟩,⟨Z2131,(R (R Z6870 u44 44) u108 108),Z2131,Z2131⟩,Z3386⟩,⟨⟨(R u78 Z795 78),Z4650,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u127 Z1594 127),Z5601,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2432,(R Z7254 u28 28),Z2432,Z2432⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4044,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5224,Z1044,Z1044⟩,⟨Z1808,(R Z5824 u117 117),Z1808,Z1808⟩,⟨(R u54 Z2725 54),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u65 Z424 65),Z4325,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),Z5341,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1995 7),(R Z6542 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z598 u108 108),Z4506,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1431 84),Z5475,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2207,Z6964,Z2207,Z2207⟩,Z3446⟩,⟨⟨(R u65 Z843 65),Z4688,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,Z5638,Z1649,Z1649⟩,⟨Z2484,(R Z7292 u116 116),Z2484,Z2484⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27805 ok27805)
