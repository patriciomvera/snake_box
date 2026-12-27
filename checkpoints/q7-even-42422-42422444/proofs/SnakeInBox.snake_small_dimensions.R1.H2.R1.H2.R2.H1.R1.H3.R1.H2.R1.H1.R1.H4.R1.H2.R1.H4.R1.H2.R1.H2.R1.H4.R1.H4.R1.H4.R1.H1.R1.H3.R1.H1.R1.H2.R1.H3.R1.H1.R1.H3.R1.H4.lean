import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s28235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704904257503260) (lf 57349) (lf 57349)) (node (lf 11208507526) (lf 112157702848570) (lf 11208507526) (lf 11208507526)) (node (lf 7449747535) (lf 6051225687487578062860) (lf 7449747535) (lf 7449747535)) (lf 2040053)) (node (node (lf 614411) (lf 918833285130780712) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1053954470105055308) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 6272613643467817746454) (lf 1761367) (lf 1761367)) (lf 3227941)) (node (node (lf 5704425477) (lf 810742494550982700) (lf 5704425477) (lf 5704425477)) (node (lf 14161584323) (lf 128650377511008) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 6789149506826970382372) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539285)) (node (node (lf 720662262378037388) (lf 8043735278220454035508) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120437257) (lf 8191075019440519381000) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 909834883848290372) (lf 66528037642313) (lf 66528037642313)) (lf 9060139048))) (node (node (node (lf 1597587) (lf 1116978477548355612) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 1117018059967332410) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845519) (lf 7674674273965792755724) (lf 16040845519) (lf 16040845519)) (lf 1941725)) (node (node (lf 918828892453732493) (lf 136347495350312) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1387139475112869924) (lf 8486484175180238897236) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711868617) (lf 8191102048734865047574) (lf 16711868617) (lf 16711868617)) (lf 3244337)) (node (node (lf 954862087519248516) (lf 7527172396562072010796) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 117111478853827) (lf 1103496268921569316) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139264581) (lf 6789194543922755797030) (lf 57731139264581) (lf 57731139264581)) (lf 3342687)) (node (node (lf 10805813393) (lf 98963563479092) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 747672311913824264) (lf 58829979639883) (lf 58829979639883)) (lf 131407411962027) (lf 98965106982964))) (node (node (node (lf 13221568645) (lf 9150539909450900865052) (lf 13221568645) (lf 13221568645)) (node (lf 11544125602) (lf 954873079682203720) (lf 11544125602) (lf 11544125602)) (node (lf 114912791167120) (lf 6051252713483388846100) (lf 114912791167120) (lf 114912791167120)) (lf 3178761)) (node (node (lf 3288604689) (lf 1053954470104891432) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695318) (lf 981902372954128470) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610245066955) (lf 936831192845123606) (lf 122610245066955) (lf 122610245066955)) (lf 3473723)) (node (node (lf 2214764553) (lf 981879284283686956) (lf 2214764553) (lf 2214764553)) (node (lf 7822338331541218279556) (lf 7453115184498247565320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 999890383721447462) (lf 61029942616103) (lf 61029942616103)) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 112157702848566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053962173263995074) (lf 7674737322161552801800) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 62129856929895) (lf 109960223260744))) (node (node (node (lf 1630343) (lf 1116978477548830748) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 1026930673720262728) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 7674593213570546450452) (lf 14698569875) (lf 14698569875)) (lf 3227925)) (node (node (lf 3422724115) (lf 119854284357672) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 1035947767908532314) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 6493992592248802672672) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 1286173) (lf 98963563135028) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 6789077433839769534472) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 7305793459875714990136) (lf 62129454243941) (lf 62129454243941)) (lf 3408249)) (node (node (lf 125906229436549) (lf 136347495694390) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301381) (lf 7231790286609372577804) (lf 121510062301381) (lf 121510062301381)) (lf 7584161841) (lf 9060614240)))) (node (node (node (node (lf 286731) (lf 810733698457960476) (lf 286731) (lf 286731)) (node (lf 31338833174565) (lf 1117009263874179130) (lf 31338833174565) (lf 31338833174565)) (node (lf 6375989319) (lf 6051252709085342334988) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 81000833945388945089052676) (lf 98962489376808) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 1026932872743518284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104419007622332438) (lf 6125057705276382412822) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326247)) (node (node (lf 99516339626131) (lf 9150395803058917769260) (lf 99516339626131) (lf 99516339626131)) (node (lf 15235342531) (lf 9150621013826612281444) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 765702103586127908) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 990879889489035404) (lf 8634031088580233429044) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114912455614661) (lf 6493992579054663139336) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 1071964470836527172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9060483112))) (node (node (node (lf 872488965) (lf 7822320292945868685340) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 7822338331533634011208) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192781) (lf 936825695286984716) (lf 62128917192781) (lf 62128917192781)) (lf 991345)) (node (node (lf 81605370723245044590002182) (lf 7516667944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112755220) (lf 1035944469373648980) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16644751560) (lf 6789194535126662774806) (lf 16644751560) (lf 16644751560)) (lf 3391797)) (node (node (lf 5838725143) (lf 9150485875051465343020) (lf 5838725143) (lf 5838725143)) (node (lf 125908377182403) (lf 134702523285560) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339044) (lf 7305739406784581795878) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375461)) (node (node (lf 2885984291) (lf 1035926877858742324) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 6789194527430081380360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1071986469458690218) (lf 116557292929078))) (node (node (node (lf 11074183301) (lf 981870487116922908) (lf 11074183301) (lf 11074183301)) (node (lf 15704875170) (lf 981894676372734024) (lf 15704875170) (lf 15704875170)) (node (lf 6107603027) (lf 7231844334202947633172) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 10805715085) (lf 116554675683368) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813353) (lf 1035945568885276758) (lf 31339772813353) (lf 31339772813353)) (node (lf 999920078253867210) (lf 7305631313796454940698) (lf 999920078253867210) (lf 999920078253867210)) (lf 3547567)) (node (node (lf 1261038684136980488) (lf 94565516967980) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 8412670172896167501956) (lf 5682263782215928414216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 882798992432857130) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244399)) (node (node (lf 55528357437477) (lf 116555749425206) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 8191291192222633558024) (lf 44535388921869) (lf 44535388921869)) (lf 13503521126143666798638) (lf 963886877550231636))) (node (node (node (lf 4899282953) (lf 918828887084204072) (lf 4899282953) (lf 4899282953)) (node (lf 130303739076749) (lf 1053952271484534856) (lf 130303739076749) (lf 130303739076749)) (node (lf 186922681647124) (lf 792714905257377812) (lf 186922681647124) (lf 186922681647124)) (lf 3490073)) (node (node (lf 12013707411) (lf 128649974775848) (lf 12013707411) (lf 12013707411)) (node (lf 1515697) (lf 9150612001129799385178) (lf 1515697) (lf 1515697)) (node (lf 12913153249393756454942) (lf 6789149504627947126816) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457357)) (node (node (lf 18143888187405) (lf 98963563167796) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 8191029983444245594120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 7453376419664914595896) (lf 66528037642343) (lf 66528037642343)) (lf 3539321)) (node (node (lf 1026919682161262724) (lf 1117021358502264886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793800333) (lf 8191020978444014092300) (lf 121509793800333) (lf 121509793800333)) (lf 974899) (lf 136348502524016)))) (node (node (node (node (lf 1106053) (lf 8486313007608072929308) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 119854284357690) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 6272640659568023879692) (lf 14027448519) (lf 14027448519)) (lf 7986798647)) (node (node (lf 112710479126669) (lf 1116991671687872552) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 1053954470507790412) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 7231862349700968775702) (lf 14967038151) (lf 14967038151)) (lf 3162411)) (node (node (lf 117108525670533) (lf 1116987273641377836) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 1117019159479058534) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 7674674287159932289060) (lf 15369789603) (lf 15369789603)) (lf 3440987)) (node (node (lf 2080595991) (lf 963869282746941492) (lf 2080595991) (lf 2080595991)) (node (lf 13490512009) (lf 7674584199774221926408) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 936859780147445834) (lf 61030076604459) (lf 61030076604459)) (lf 136348502523944))) (node (node (node (lf 1409392645) (lf 9150485866255372320796) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826474012186542088) (lf 8412634141893413404744) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 101553901350691461298487312) (lf 6493929535256949604372) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3187075)) (node (node (lf 13825605766) (lf 981894675969933352) (lf 13825605766) (lf 13825605766)) (node (lf 101716973625493) (lf 8486529211176512684116) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033349713947) (lf 8781478923887937257494) (lf 50033349713947) (lf 50033349713947)) (lf 3522869)) (node (node (lf 117657878806662) (lf 954857685445673004) (lf 117657878806662) (lf 117657878806662)) (node (lf 125908377215173) (lf 5460866824533992112136) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 828753597881057318) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 11476967587) (lf 7516667958) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 7305739390291907379208) (lf 120410282221763) (lf 120410282221763)) (lf 15906726117) (lf 136348502523958))) (node (node (node (lf 1105927) (lf 1035913683048071196) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 981894677446475848) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 6125057704176870785044) (lf 14430150867) (lf 14430150867)) (lf 3260685)) (node (node (lf 11879456905) (lf 981902372551442472) (lf 11879456905) (lf 11879456905)) (node (lf 66524279136297) (lf 1026938370301657174) (lf 66524279136297) (lf 66524279136297)) (node (lf 999919527894007962) (lf 747682207518474266) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439)) (node (node (lf 50031738740763) (lf 9150620983040286703660) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687883331) (lf 6493920521460625080328) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 936842187961401386) (lf 131407143526567) (lf 131407143526567)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 1035945568885194806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495239061920104460) (lf 5534689831825006821388) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411994831) (lf 1035944471588290644))) (node (node (node (lf 900799099506311300) (lf 94564442800168) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 9150539935839179931724) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916741) (lf 8191183112428646236180) (lf 14295916741) (lf 14295916741)) (lf 3277083)) (node (node (lf 14161207443) (lf 1053967664244621352) (lf 14161207443) (lf 14161207443)) (node (lf 12349472928) (lf 1117012562409291866) (lf 12349472928) (lf 12349472928)) (node (lf 14967070935) (lf 7674674284960909033504) (lf 14967070935) (lf 14967070935)) (lf 3260753)) (node (node (lf 88521223397525) (lf 8043681235024925491252) (lf 88521223397525) (lf 88521223397525)) (node (lf 1646665) (lf 7674539163777948139528) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 7674755362948341383224) (lf 66527500754985) (lf 66527500754985)) (lf 3383707)) (node (node (lf 56627600613411) (lf 981894675969933370) (lf 56627600613411) (lf 56627600613411)) (node (lf 8707800064226900869260) (lf 6051207673089068548108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1666396739890462770) (lf 954848888546983964)))) (node (node (node (node (lf 1204359) (lf 900805692213346332) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 128649974775866) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 765688909446594572) (lf 14966972619) (lf 14966972619)) (lf 1693419988264484920)) (node (node (lf 112711552966797) (lf 119852807667752) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170915) (lf 963886876006727764) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 6494001593950499291158) (lf 122609976533143) (lf 122609976533143)) (lf 3457325)) (node (node (lf 954848892909928580) (lf 94564442914860) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 1103472078054785036) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 891802893152731172) (lf 15772442819) (lf 15772442819)) (lf 3211615)) (node (node (lf 2214846493) (lf 9150566944242804670516) (lf 2214846493) (lf 2214846493)) (node (lf 936859236700815496) (lf 6789149491433807593480) (lf 936859236700815496) (lf 936859236700815496)) (lf 1630361895557480490) (lf 98965106671668))) (node (node (node (lf 4630814725) (lf 8412670146501176623132) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 8043735289215570313288) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912791199944) (lf 6051225691885624573972) (lf 114912791199944) (lf 114912791199944)) (lf 3350935)) (node (node (lf 3288473613) (lf 1053952271081603112) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296204436) (lf 9150621005030519259220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558295504352788506) (lf 7674737329858134196246) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522871)) (node (node (lf 3825393685) (lf 963864884700430380) (lf 3825393685) (lf 3825393685)) (node (lf 117111747289221) (lf 6124949611188743929864) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 7674737338654227218470) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383)) (node (node (lf 12013854883) (lf 109957605818422) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 7453367386077380771848) (lf 129207314768067) (lf 129207314768067)) (lf 15906676909) (lf 954873081225707592))) (node (node (node (lf 581639) (lf 9150611967044938924060) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 1053952271081799752) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698602707) (lf 7674584206371291693076) (lf 14698602707) (lf 14698602707)) (lf 3244303)) (node (node (lf 14027202705) (lf 119853210615848) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 1053959968065929302) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 7674728324857902694426) (lf 14832804045) (lf 14832804045)) (lf 3293511)) (node (node (lf 119857237680274) (lf 954862082686631988) (lf 119857237680274) (lf 119857237680274)) (node (lf 98531217821735768159698950) (lf 6051207670890045292552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857387704486) (lf 909823888732012592) (lf 130857387704486) (lf 130857387704486)) (lf 3506547)) (node (node (lf 125906229436579) (lf 119854284357686) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871749) (lf 6124985642184786214924) (lf 130305886871749) (lf 130305886871749)) (lf 62129856913489) (lf 1117010364392734806))) (node (node (node (lf 109960827576452) (lf 1116987273641295912) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449485359) (lf 981896876469731404) (lf 7449485359) (lf 7449485359)) (node (lf 14832803989) (lf 891794097059708948) (lf 14832803989) (lf 14832803989)) (lf 3522845)) (node (node (lf 1220629) (lf 1117019159478976552) (lf 1220629) (lf 1220629)) (node (lf 6644342851) (lf 1117018059967332448) (lf 6644342851) (lf 6644342851)) (node (lf 6510338129) (lf 7674737335355692335136) (lf 6510338129) (lf 6510338129)) (lf 3391829)) (node (node (lf 88521223348365) (lf 900818889037381684) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874311) (lf 6493974564656153624584) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227497) (lf 1071957873766760504) (lf 62129454227497) (lf 62129454227497)) (lf 954848891969896476)) (node (node (lf 88859811084653856798556166) (lf 1053952271081603130) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 7231799293808627335180) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 85769423487004))))) (node (node (node (node (node (lf 286725) (lf 8412490002516081475612) (lf 286725) (lf 286725)) (node (lf 126455045701766) (lf 1117004865827602490) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302214727) (lf 7231817308207136849932) (lf 5302214727) (lf 5302214727)) (lf 2007269)) (node (node (lf 1155085) (lf 954862082686615592) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 112157703012428) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 7231844335302459260950) (lf 47834326425623) (lf 47834326425623)) (lf 3162407)) (node (node (lf 5704687637) (lf 7822230229749414133804) (lf 5704687637) (lf 5704687637)) (node (lf 15235326147) (lf 1117021358502264928) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 7674593222366639472676) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 990879889489084564) (lf 954862083492184116) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259970569) (lf 720650714149552136) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 8191291225207982391364) (lf 66528037642281) (lf 66528037642281)) (lf 109960223064104))) (node (node (node (lf 1597603) (lf 900805692213379100) (lf 1597603) (lf 1597603)) (node (lf 57728185999397) (lf 1117019159478976570) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712209) (lf 828739304229896204) (lf 1712209) (lf 1712209)) (lf 16376496348)) (node (node (lf 918828892453707908) (lf 109955995090984) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1387139475112869908) (lf 981901274516242516) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16711852233) (lf 747680008495218710) (lf 16711852233) (lf 16711852233)) (lf 3309873)) (node (node (lf 1237015) (lf 8043681230626878980140) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 134701181108260) (lf 125907571876035) (lf 125907571876035)) (node (lf 55531981545509) (lf 7674638259462424887334) (lf 55531981545509) (lf 55531981545509)) (lf 3440993)) (node (node (lf 10805805200) (lf 1116991671688233012) (lf 10805805200) (lf 10805805200)) (node (lf 99739700883462732043010058) (lf 6494019600652427411464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411765419) (lf 1035926879402246196))) (node (node (node (lf 10000375941) (lf 8043744272225569259548) (lf 10000375941) (lf 10000375941)) (node (lf 128654404575394) (lf 9150539933640156676168) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912656949392) (lf 6125039689778361270292) (lf 114912656949392) (lf 114912656949392)) (lf 3211529)) (node (node (lf 5436088337) (lf 112157702848552) (lf 5436088337) (lf 5436088337)) (node (lf 93696104703966975552176150) (lf 981902374027870294) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245066907) (lf 999881587628425238) (lf 122610245066907) (lf 122610245066907)) (lf 3506491)) (node (node (lf 3825377289) (lf 9150566939844758159404) (lf 3825377289) (lf 3825377289)) (node (lf 8412634141899923931268) (lf 7674476113383164837896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 7453277332776530870314) (lf 57731273252903) (lf 57731273252903)) (lf 3441003)) (node (node (lf 1351717) (lf 1117004865827602486) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 891787499989942280) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129856897071) (lf 1026930675263766600))) (node (node (node (lf 1122313) (lf 810742494416699432) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 9150611991234194735176) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 8191102047635353419796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227927)) (node (node (lf 1812127763) (lf 1117012562409111592) (lf 1812127763) (lf 1812127763)) (node (lf 172627285393450) (lf 119854284406874) (lf 172627285393450) (lf 172627285393450)) (node (lf 53332690034775) (lf 7231862355198526914592) (lf 53332690034775) (lf 53332690034775)) (lf 3244363)) (node (node (lf 18143888236565) (lf 1116991671687888948) (lf 18143888236565) (lf 18143888236565)) (node (lf 118211393151171) (lf 7231799291609604079624) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 7453367412465659838520) (lf 66527500755045) (lf 66527500755045)) (lf 3449251)) (node (node (lf 810742502000967812) (lf 125351842578486) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 7305577262904345001996) (lf 130306155323589) (lf 130306155323589)) (lf 62129454063665) (lf 136348502524000)))) (node (node (node (node (lf 548875) (lf 7379508363183486566428) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 117654187327546) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 7231844329804901122060) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 81000834017446539126980612) (lf 1026919677798285352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 9150611993433217990732) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14967038163) (lf 6272631657866327261206) (lf 14967038163) (lf 14967038163)) (lf 3408169)) (node (node (lf 117108525670547) (lf 94564442882092) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161633475) (lf 9150639028225121796196) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 6789194542823244169252) (lf 15504023779) (lf 15504023779)) (lf 3539287)) (node (node (lf 2214846491) (lf 954862084565925940) (lf 2214846491) (lf 2214846491)) (node (lf 13490512069) (lf 6789140484234552836104) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 936857581124190278) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 126452897726504))) (node (node (node (lf 1409359877) (lf 900805693824106524) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 7896125307828606435400) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192777) (lf 5903633724897170210836) (lf 62128917192777) (lf 62128917192777)) (lf 991329)) (node (node (lf 1187975) (lf 136347495383080) (lf 1187975) (lf 1187975)) (node (lf 101716973740197) (lf 1053958868151566420) (lf 101716973740197) (lf 101716973740197)) (node (lf 16644735176) (lf 792716004769005590) (lf 16644735176) (lf 16644735176)) (lf 3424565)) (node (node (lf 5838921751) (lf 918828889500385324) (lf 5838921751) (lf 5838921751)) (node (lf 117111747322053) (lf 134703328591940) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603336999258325028) (lf 7453313359374526644262) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845)) (node (node (lf 2886000675) (lf 1053941276368257076) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 8191147077034557440008) (lf 113813212455107) (lf 113813212455107)) (lf 1071986469458493610) (lf 117656804573238))) (node (node (node (lf 13221666949) (lf 981870488190664732) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 8412697192288196706376) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 7305631310497920057364) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 11879456909) (lf 1026937269984591912) (lf 11879456909) (lf 11879456909)) (node (lf 3825655861) (lf 117655261151318) (lf 3825655861) (lf 3825655861)) (node (lf 999920078253867162) (lf 720660609754202138) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178821)) (node (node (lf 1261038684136964104) (lf 1116987273641721900) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 1630279) (lf 5903624711100845686792) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 891806191687614506) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3285391)) (node (node (lf 55528894308389) (lf 1117009263874179126) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 936823496263729160) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143398363182) (lf 981901276059746388))) (node (node (node (lf 79791760605864921497911300) (lf 954857684640038952) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 1117002666804641864) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 7305739396888977145876) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522841)) (node (node (lf 14161191059) (lf 7516979240) (lf 14161191059) (lf 14161191059)) (node (lf 1515681) (lf 1035947768579670106) (lf 1515681) (lf 1515681)) (node (lf 12913153249393488019486) (lf 7674593220167616217120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178833)) (node (node (lf 1279039888305635348) (lf 1116991671687921716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8486466154191170060422) (lf 675614717875765256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 7674737348549831868472) (lf 62129454243913) (lf 62129454243913)) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 136347495825462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 666609717644263436) (lf 130305886822541) (lf 130305886822541)) (lf 811091) (lf 774704900767809564)))) (node (node (node (node (lf 1204357) (lf 8633886960198017777692) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 1117012562409111610) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966989007) (lf 6494001588452941152268) (lf 14966989007) (lf 14966989007)) (lf 7986667575)) (node (node (lf 112711552868493) (lf 3892756520) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 9150639015030982262860) (lf 3691421747) (lf 3691421747)) (node (lf 14967038103) (lf 7674584207470803320854) (lf 14967038103) (lf 14967038103)) (lf 3195179)) (node (node (lf 117110136348821) (lf 900814488306401324) (lf 117110136348821) (lf 117110136348821)) (node (lf 46734412161093) (lf 1117021358502314090) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 828752498369429540) (lf 15772475619) (lf 15772475619)) (lf 3473755)) (node (node (lf 6375596059) (lf 963869283820683316) (lf 6375596059) (lf 6375596059)) (node (lf 14027399365) (lf 8191093033839028895752) (lf 14027399365) (lf 14027399365)) (node (lf 1630363545429098570) (lf 999913473465630800) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954857688062918700))) (node (node (node (lf 2483134469) (lf 918820093407363100) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678565896) (lf 8486421118188385828936) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 101553901350691461298454544) (lf 6789077440436839301140) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195139)) (node (node (lf 1187857) (lf 109957605818408) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319140) (lf 1026937270790029396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1558297154224275530) (lf 7453367393773962166294) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359031)) (node (node (lf 14362534022) (lf 8412670155297269645356) (lf 14362534022) (lf 14362534022)) (node (lf 117111478853765) (lf 5682227753418909384712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260036) (lf 8781478932684030279718) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539301)) (node (node (lf 12013838499) (lf 136347495383094) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 7674674271766769500168) (lf 129206375243971) (lf 129206375243971)) (lf 15906726093) (lf 109960223064122))) (node (node (node (lf 73735) (lf 85769423945756) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 9150566955237920948296) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 6272631656766815633428) (lf 14698586323) (lf 14698586323)) (lf 3326221)) (node (node (lf 14026940553) (lf 117654187327528) (lf 14026940553) (lf 14026940553)) (node (lf 8120639543) (lf 9150611998930776129622) (lf 8120639543) (lf 8120639543)) (node (lf 14832853205) (lf 792718203792261146) (lf 14832853205) (lf 14832853205)) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 9150638997438796218412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98530627489893313900199942) (lf 7305577260705321746440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 828759095439196208) (lf 127008828350631) (lf 127008828350631)) (lf 3359091)) (node (node (lf 88255274414891845003001860) (lf 117655261069366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301387) (lf 5682263784414951669772) (lf 121510062301387) (lf 121510062301387)) (lf 16040943823) (lf 981902375571374166))) (node (node (node (lf 900799099506311300) (lf 1026915279751708712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 963882477960216652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916693) (lf 828743702276407316) (lf 14295916693) (lf 14295916693)) (lf 3375389)) (node (node (lf 12013756563) (lf 125351842578472) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 1035953265466703968) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 7305793446681575456800) (lf 14967070927) (lf 14967070927)) (lf 3293521)) (node (node (lf 88521223397517) (lf 900818887963639860) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453701) (lf 693629116385280008) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 909828286778523704) (lf 57731273269289) (lf 57731273269289)) (lf 98965106622475)) (node (node (lf 56628003282983) (lf 109957605818426) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707854109071898132620) (lf 6124994649384040972300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007267) (lf 85768349745180)))) (node (node (node (node (lf 1335431) (lf 954848888547098652) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 7516979258) (lf 31339370061861) (lf 31339370061861)) (node (lf 16040714443) (lf 792710507210866700) (lf 16040714443) (lf 16040714443)) (lf 16712106168)) (node (node (lf 774704907479523460) (lf 6442893352) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148170899) (lf 9150548947436481200212) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 6789149499130388987926) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522861)) (node (node (lf 954862087519248530) (lf 1026915279751823404) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 55531042021381) (lf 134700510019610) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 936838889426518052) (lf 15772442787) (lf 15772442787)) (lf 3244383)) (node (node (lf 2214830097) (lf 1026919677798645812) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 7305658325498614562824) (lf 1663051) (lf 1663051)) (lf 131407546245323) (lf 900818890580885556))) (node (node (node (lf 9463472261) (lf 8486457122796149047324) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 954873078608461896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 941365585509941392) (lf 6789095454835348815892) (lf 941365585509941392) (lf 941365585509941392)) (lf 3514795)) (node (node (lf 5435957261) (lf 109958679560232) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 1053958868554301524) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350219) (lf 891795196571336726) (lf 122610379350219) (lf 122610379350219)) (lf 3359035)) (node (node (lf 2214780937) (lf 963864885774172204) (lf 2214780937) (lf 2214780937)) (node (lf 125907840311429) (lf 6272523563778688778248) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 891803992664358950) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539303)) (node (node (lf 15235080355) (lf 1035937872303685686) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300482) (lf 7674728314962298044424) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906480301) (lf 963880280480464968))) (node (node (node (lf 1122439) (lf 1035913683719208988) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 109958679756872) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 738671709728833556) (lf 14430134467) (lf 14430134467)) (lf 3260687)) (node (node (lf 7674638256168252833928) (lf 1026940568519524392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 9150639020528540401750) (lf 8120639529) (lf 8120639529)) (node (lf 14832803997) (lf 882790196339834906) (lf 14832803997) (lf 14832803997)) (lf 3342663)) (node (node (lf 14631010459) (lf 98962489393204) (lf 14631010459) (lf 14631010459)) (node (lf 127007083520195) (lf 6124994647185017716744) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008761233574) (lf 936845486496284720) (lf 127008761233574) (lf 127008761233574)) (lf 3539315)) (node (node (lf 99517413499013) (lf 1117012562409111606) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 6272559594774731063308) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457) (lf 125353386082400))) (node (node (node (lf 106507) (lf 98959670804520) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 9150566957436944203852) (lf 3154468903) (lf 3154468903)) (node (lf 14295802005) (lf 936830093333495828) (lf 14295802005) (lf 14295802005)) (lf 3178785)) (node (node (lf 5704425491) (lf 128650377510952) (lf 5704425491) (lf 5704425491)) (node (lf 5033746499) (lf 1053968763756265568) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 891800694129475616) (lf 53332689952801) (lf 53332689952801)) (lf 3424597)) (node (node (lf 121506840682645) (lf 918833286473154612) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535120453641) (lf 7231844327605877866504) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 7674737355146901635140) (lf 66527500738633) (lf 66527500738633)) (lf 963856091224653852)) (node (node (lf 88859811120682653817520134) (lf 109958679560250) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 7453160222693544607756) (lf 5436465227) (lf 5436465227)) (lf 1859763) (lf 1116978477548240924))))) (node (node (node (node (node (lf 548869) (lf 774704905331245084) (lf 548869) (lf 548869)) (node (lf 15436406918) (lf 116554675683386) (lf 15436406918) (lf 15436406918)) (node (lf 6375989323) (lf 7305604284502109274124) (lf 6375989323) (lf 6375989323)) (lf 2007253)) (node (node (lf 42334217805837) (lf 963869282075574312) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672361) (lf 1117004865827766348) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 7674566193072293806102) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 46732801187861) (lf 810742497369554988) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624729795) (lf 136347495825504) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 8191102056431446442020) (lf 6913040483) (lf 6913040483)) (lf 3408215)) (node (node (lf 990879889489084556) (lf 8412670159695316156468) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729796874249) (lf 6125057697579801018376) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 936856481612562500) (lf 62129453998121) (lf 62129453998121)) (lf 116557292929064))) (node (node (node (lf 873787397950718084) (lf 85769423634460) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112224777) (lf 1117021358502264890) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395977) (lf 7674728317161321299980) (lf 53331750395977) (lf 53331750395977)) (lf 1958111)) (node (node (lf 385055) (lf 117653516009512) (lf 385055) (lf 385055)) (node (lf 11363446580124630417428) (lf 9150566961834990714964) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14363033800) (lf 6494019608349008805910) (lf 14363033800) (lf 14363033800)) (lf 3326257)) (node (node (lf 5838659603) (lf 900814489917128748) (lf 5838659603) (lf 5838659603)) (node (lf 117111747289283) (lf 1103483074916057126) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 792724800862027814) (lf 57731139018789) (lf 57731139018789)) (lf 3490145)) (node (node (lf 1335331) (lf 1026919678603984948) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 7674611221371986198536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 129207851638955) (lf 9060171830))) (node (node (node (lf 11074117765) (lf 963856088607408156) (lf 11074117765) (lf 11074117765)) (node (lf 15704883371) (lf 963880277863219272) (lf 15704883371) (lf 15704883371)) (node (lf 1728595) (lf 6493974571253223391252) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 5436219409) (lf 1117004865827602472) (lf 5436219409) (lf 5436219409)) (node (lf 11437512781245968597014) (lf 9150566962934502342742) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 122610245001371) (lf 6051252716781923729434) (lf 122610245001371) (lf 122610245001371)) (lf 3522875)) (node (node (lf 1261038684136980500) (lf 1026915279752134700) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 8412670170696942895236) (lf 630578721601978376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65428391780423) (lf 792726999885283370) (lf 65428391780423) (lf 65428391780423)) (lf 3457387)) (node (node (lf 55528088969251) (lf 981901273039798326) (lf 55528088969251) (lf 55528088969251)) (node (lf 1679437) (lf 7674755336560062316552) (lf 1679437) (lf 1679437)) (lf 61030076833839) (lf 1035937874518523976))) (node (node (node (lf 2751537157) (lf 94561624227880) (lf 2751537157) (lf 2751537157)) (node (lf 130304007577765) (lf 1035937872975020104) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 747678908983590932) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 10134659219) (lf 125351037239336) (lf 10134659219) (lf 10134659219)) (node (lf 172627285393434) (lf 1117012562409160794) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332690001951) (lf 738678306798600224) (lf 53332690001951) (lf 53332690001951)) (lf 3342667)) (node (node (lf 18143888236557) (lf 900818886352912436) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023044291) (lf 7305586267904576503816) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 7674728341350577111096) (lf 57731273498697) (lf 57731273498697)) (lf 3473785)) (node (node (lf 1026919682631049378) (lf 1117018059967332406) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121510062301325) (lf 7453151215494289850380) (lf 121510062301325) (lf 121510062301325)) (lf 974947) (lf 126452897808486)))) (node (node (node (node (lf 548899) (lf 810733701276532764) (lf 548899) (lf 548899)) (node (lf 57727112241189) (lf 117655261069370) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449862223) (lf 7305631306099873546252) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 95117487743109) (lf 1035926877187244072) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 1035940071998275660) (lf 11879686289) (lf 11879686289)) (node (lf 14430134471) (lf 6493992586751244533782) (lf 14430134471) (lf 14430134471)) (lf 3457321)) (node (node (lf 117110136283283) (lf 1026915279751790636) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235375299) (lf 1117018059967430756) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 7674638258362913259556) (lf 15772459235) (lf 15772459235)) (lf 3359067)) (node (node (lf 2214846487) (lf 9150539922645040398388) (lf 2214846487) (lf 2214846487)) (node (lf 110514274869385) (lf 7231862342004387381256) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487591464) (lf 8781587036667273412678) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 7516520455))) (node (node (node (lf 2483101701) (lf 8486403079600620503068) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 8043699260418551283784) (lf 57728185999369) (lf 57728185999369)) (node (lf 101553310987325458780586000) (lf 6051207677487115059220) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 925793)) (node (node (lf 1695889) (lf 918844280247222312) (lf 1695889) (lf 1695889)) (node (lf 101716973740181) (lf 116555749523540) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 7674674279463350894614) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 84023517546408279781031942) (lf 9150503889449974857772) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840344261) (lf 134703731245130) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603338648727093284) (lf 7674674288259443916838) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424613)) (node (node (lf 6644129827) (lf 1116991671688364084) (lf 6644129827) (lf 6644129827)) (node (lf 120410416455883) (lf 792708308187611144) (lf 120410416455883) (lf 120410416455883)) (lf 1062978719843958954) (lf 9060483126))) (node (node (node (lf 13221798021) (lf 9150566931048665137180) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 8486484168583169130568) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 7674566191972782178324) (lf 6107586627) (lf 6107586627)) (lf 3195149)) (node (node (lf 14026940557) (lf 116555749425192) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 1117010363385905238) (lf 66524279136309) (lf 66524279136309)) (node (lf 999920078253801626) (lf 6272640667264605274138) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195205)) (node (node (lf 1269787) (lf 1026915280557473836) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 6051198663690790535176) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118569510) (lf 7674755355251759988778) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3309935)) (node (node (lf 55528088969221) (lf 981902372551442486) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535388872717) (lf 999873891047030792) (lf 44535388872717) (lf 44535388872717)) (lf 13503516619794991923246) (lf 116557293027412))) (node (node (node (lf 110510650499205) (lf 963864884028997672) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693907620) (lf 954875277631717452) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 186922681532436) (lf 7453313349478921994260) (lf 186922681532436) (lf 186922681532436)) (lf 3162395)) (node (node (lf 10403111059) (lf 136347495694376) (lf 10403111059) (lf 10403111059)) (node (lf 1450145) (lf 9150621008329054142554) (lf 1450145) (lf 1450145)) (node (lf 12913148743045081579550) (lf 747685506053357600) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211601)) (node (node (lf 1279038238836817932) (lf 7527172400960118521908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486466157489772093574) (lf 5903651732698609958920) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243881) (lf 891813888269008952) (lf 62129454243881) (lf 62129454243881)) (lf 3219847)) (node (node (lf 1026919682631049348) (lf 918844280247222330) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707854109071898132676) (lf 8781316788803793485836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811059) (lf 810733698323644444)))) (node (node (node (node (lf 1335429) (lf 810733702350274588) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 125351037239354) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040730831) (lf 6789149493632830849036) (lf 16040730831) (lf 16040730831)) (lf 2039929)) (node (node (lf 95118293049477) (lf 109955995058216) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959857203) (lf 1117004865827897420) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 738672809240461334) (lf 14430036119) (lf 14430036119)) (lf 3309867)) (node (node (lf 117110136283269) (lf 954857684640153644) (lf 117110136283269) (lf 117110136283269)) (node (lf 55530505183301) (lf 1103483072902791176) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 7674728330355460833316) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 6375596055) (lf 981883681256456244) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 738665112659066888) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098538) (lf 1071971067906293840) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116987273641295879))) (node (node (node (lf 4630618117) (lf 9150503880653881835548) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 918844282663174216) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 7674521155976508391444) (lf 114912858317001) (lf 114912858317001)) (lf 3260675)) (node (node (lf 1140957193) (lf 1026930672914726952) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319124) (lf 9150611997831264501844) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558297154224275482) (lf 7674728322658879438870) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408183)) (node (node (lf 2214780949) (lf 954857686519414828) (lf 2214780949) (lf 2214780949)) (node (lf 125907571875973) (lf 5903588682303826657288) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 7674728331454972461094) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359079)) (node (node (lf 15235063971) (lf 918844280247222326) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 828737105206640648) (lf 129207314784459) (lf 129207314784459)) (lf 15906726061) (lf 116557292929082))) (node (node (node (lf 188423) (lf 1116978477548699676) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 1026930672914923592) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 6493992585651732906004) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 11879587985) (lf 117655261069352) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 1035945569556414550) (lf 3825639465) (lf 3825639465)) (node (lf 14832853197) (lf 7674674281662374150170) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 120407060603027) (lf 1116987273641852972) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 7674512142180183867400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 7674728336952530599984) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)) (node (node (lf 99517413499043) (lf 1117010363385823286) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323595) (lf 5903624713299868942348) (lf 130306155323595) (lf 130306155323595)) (lf 16040911055) (lf 117656804655190))) (node (node (node (lf 109960357789828) (lf 1053936877918584872) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 9150548943038434689100) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 882786897804951572) (lf 117112149942421) (lf 117112149942421)) (lf 3440925)) (node (node (lf 14161240211) (lf 1117018059967332392) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 1053967664244621408) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 7674728328156437577760) (lf 14967038159) (lf 14967038159)) (lf 3342673)) (node (node (lf 86322065875085) (lf 8412616116499787612212) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 6051252706886319079432) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 936849884542795832) (lf 66528037642341) (lf 66528037642341)) (lf 9060139019)) (node (node (lf 56628540153895) (lf 1026930672914726970) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854107422429315212) (lf 6272568601973985820684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251) (lf 1026906483658653724)))) (node (node (node (node (lf 1597575) (lf 85768349859868) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 136347495694394) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 7231952416195958210572) (lf 14966972615) (lf 14966972615)) (lf 2007277)) (node (node (lf 918820095555379332) (lf 125351036895272) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 98968060313746) (lf 981901273442500692) (lf 98968060313746) (lf 98968060313746)) (node (lf 14430150857) (lf 7231871356900223533078) (lf 14430150857) (lf 14430150857)) (lf 3178801)) (node (node (lf 954862087049461892) (lf 1053936877918699564) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926090784102505085681668) (lf 1103483074781839396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 999889284209819684) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277151)) (node (node (lf 6509830173) (lf 1035926877187604532) (lf 6509830173) (lf 6509830173)) (node (lf 50033081294923) (lf 7674593206973476683784) (lf 50033081294923) (lf 50033081294923)) (lf 130307900137643) (lf 954862086109429812))) (node (node (node (lf 10000343173) (lf 8634031075386093895708) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 8412670170690432434248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 941365585509941392) (lf 7231817312605183361044) (lf 941365585509941392) (lf 941365585509941392)) (lf 3547567)) (node (node (lf 3288473609) (lf 1117002666804314152) (lf 3288473609) (lf 3288473609)) (node (lf 11437233557518980268054) (lf 9150639019429028773972) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 122610379350171) (lf 7674755344256643710998) (lf 122610379350171) (lf 122610379350171)) (lf 3391803)) (node (node (lf 3825475607) (lf 9150548925446248644652) (lf 3825475607) (lf 3825475607)) (node (lf 125908377182341) (lf 6493884492663606050824) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 936839988938145830) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 12013887651) (lf 109958679560246) (lf 12013887651) (lf 12013887651)) (node (lf 1053955576194228418) (lf 8191237149027105013768) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1067481769849749676) (lf 981894678989979720))) (node (node (node (lf 1237127) (lf 9150620974244193681436) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1117002666804510792) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 6494001592850987663380) (lf 14430134419) (lf 14430134419)) (lf 3293455)) (node (node (lf 1204243) (lf 1035947767908483112) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 1117010363386036310) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 936833391868379162) (lf 14832738461) (lf 14832738461)) (lf 3457353)) (node (node (lf 119857237680274) (lf 1026919677798301748) (lf 119857237680274) (lf 119857237680274)) (node (lf 118211393167559) (lf 6272568599774962565128) (lf 118211393167559) (lf 118211393167559)) (node (lf 130857387475110) (lf 999895881279586352) (lf 130857387475110) (lf 130857387475110)) (lf 3252619)) (node (node (lf 125906229502117) (lf 125351037239350) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793849485) (lf 6493920523659648335884) (lf 121509793849485) (lf 121509793849485)) (lf 62129856716849) (lf 126452897726560))) (node (node (node (lf 221195) (lf 98959939239976) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 1026932871938179148) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 693636812966674454) (lf 121510330671253) (lf 121510330671253)) (lf 3277089)) (node (node (lf 3557007381) (lf 1117021358502264872) (lf 3557007381) (lf 3557007381)) (node (lf 13356277955) (lf 126451354222688) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 936836690403262496) (lf 6510338081) (lf 6510338081)) (lf 3473749)) (node (node (lf 121506840682637) (lf 918833287546896436) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259986953) (lf 7305631303900850290696) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738601) (lf 891820485338775620) (lf 66527500738601) (lf 66527500738601)) (lf 1035913685262712860)) (node (node (lf 88859811120685952419553286) (lf 1117002666804314170) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 7674521151578461880332) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 548871) (lf 9150359765465805717532) (lf 548871) (lf 548871)) (node (lf 26940786663461) (lf 116555749425210) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 693631315408535564) (lf 7449731147) (lf 7449731147)) (lf 2007221)) (node (node (lf 80999653353768227677749252) (lf 981883680853491752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 8486529206778466173004) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672278) (lf 720658410730946582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309863)) (node (node (lf 83418980840616371454885892) (lf 810742498443296812) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 14161600707) (lf 1035953266137808996) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 747687705076613156) (lf 7181475939) (lf 7181475939)) (lf 3424599)) (node (node (lf 990878240020267148) (lf 8486457135990288580660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12101532530700077006856) (lf 6272631650169745866760) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500509225) (lf 999906876395864132) (lf 66527500509225) (lf 66527500509225)) (lf 117656804573224))) (node (node (node (lf 1089541) (lf 1116978477548388380) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 136347495825466) (lf 31339370061833) (lf 31339370061833)) (node (lf 62127843418185) (lf 909804097522712588) (lf 62127843418185) (lf 62127843418185)) (lf 1949918)) (node (node (lf 647199) (lf 6442926120) (lf 647199) (lf 647199)) (node (lf 1387137825643986964) (lf 1026937269984690260) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16644751572) (lf 7453250300183650320406) (lf 16644751572) (lf 16644751572)) (lf 3375413)) (node (node (lf 3691241495) (lf 900814490990870572) (lf 3691241495) (lf 3691241495)) (node (lf 125907840311491) (lf 1103483075587145776) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 7231952430489609371686) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3514795)) (node (node (lf 2617548835) (lf 9150611980239078457396) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 765686710423339016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1071986469458690250) (lf 109960223064118))) (node (node (node (lf 13221601413) (lf 963856089681149980) (lf 13221601413) (lf 13221601413)) (node (lf 128654404575394) (lf 963880278936961096) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839167571) (lf 6789122476433113088020) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 9731940489) (lf 981901273039798312) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 1026938369496318038) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 7231844337501482516506) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 1261038683465875464) (lf 1035922479141093420) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8412670172895966150788) (lf 5534689829625983565832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 828755796904312874) (lf 61029808136231) (lf 61029808136231)) (lf 3162479)) (node (node (lf 29140078370853) (lf 116554675683382) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 909801898499457032) (lf 44535388921925) (lf 44535388921925)) (lf 110620845065368920025317422) (lf 109960223391816))) (node (node (node (lf 2751602697) (lf 94561892663336) (lf 2751602697) (lf 2751602697)) (node (lf 130304007577741) (lf 9150620998433449492552) (lf 130304007577741) (lf 130304007577741)) (node (lf 186922681647172) (lf 6494019607249497178132) (lf 186922681647172) (lf 186922681647172)) (lf 3408153)) (node (node (lf 10403094675) (lf 126450683084840) (lf 10403094675) (lf 10403094675)) (node (lf 1414162721943142426) (lf 1026940569324912730) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 6494001599448057430048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375437)) (node (node (lf 15944730714125) (lf 98962489425972) (lf 15944730714125) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 7674521149379438624776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 882806689014251576) (lf 57731273498665) (lf 57731273498665)) (lf 3506553)) (node (node (lf 1026915284114751620) (lf 1117019159478976566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 7674512144379207122956) (lf 130306155323533) (lf 130306155323533)) (lf 974931) (lf 126451354222603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412526031313100505116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 1117010363385823290) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027448523) (lf 738667311682322444) (lf 14027448523) (lf 14027448523)) (lf 7986798679)) (node (node (lf 95118293082253) (lf 98963563118632) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879678096) (lf 9150621000632472748108) (lf 11879678096) (lf 11879678096)) (node (lf 14430134423) (lf 6789140491931134230550) (lf 14430134423) (lf 14430134423)) (lf 3522857)) (node (node (lf 99516339626117) (lf 94565516623916) (lf 99516339626117) (lf 99516339626117)) (node (lf 8338874188302428700867) (lf 9150639029324633423974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 792723701350400036) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 6375612447) (lf 8043744285419708792884) (lf 6375612447) (lf 6375612447)) (node (lf 14027399367) (lf 7305649318299359805448) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 999907975907491910) (lf 1925227) (lf 1925227)) (lf 9060614184))) (node (node (node (lf 4630585349) (lf 900805694897848348) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826477860678582308) (lf 918844281589432392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 101553901283135817486237712) (lf 6124994653782087483412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162371)) (node (node (lf 1695879) (lf 954873077803057192) (lf 1695879) (lf 1695879)) (node (lf 99517816152213) (lf 1117009263874277460) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 828744801788035094) (lf 52232909840411) (lf 52232909840411)) (lf 3506485)) (node (node (lf 10134634630) (lf 8043735273822407524396) (lf 10134634630) (lf 10134634630)) (node (lf 112713432342661) (lf 134705073422430) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909316706469) (lf 8191183122324250886182) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 11208532131) (lf 6442926134) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 7231952413996934955016) (lf 129206509478091) (lf 129206509478091)) (lf 1071985919098699946) (lf 126452897726518))) (node (node (node (lf 7231862348606289805445) (lf 1026906483659112476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 8634058121173113978952) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 720657311219318804) (lf 6107586579) (lf 6107586579)) (lf 3244301)) (node (node (lf 10805715081) (lf 1117009263874179112) (lf 10805715081) (lf 10805715081)) (node (lf 3825655849) (lf 8486529212276024311894) (lf 3825655849) (lf 3825655849)) (node (lf 990912328639266970) (lf 6789149501329412243482) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227973)) (node (node (lf 50031738724379) (lf 9150611975841031946284) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 6124985639985762959368) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 909820590197129258) (lf 131407143526599) (lf 131407143526599)) (lf 3342703)) (node (node (lf 55528894341157) (lf 117654187327542) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104516) (lf 1071931485487693832) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16040943847) (lf 1026937272333533268))) (node (node (node (lf 79174032212100) (lf 981879282806915112) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 954875278705459276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832804051) (lf 7674674278363839266836) (lf 14832804051) (lf 14832804051)) (lf 3244315)) (node (node (lf 12013723795) (lf 1035953265466703912) (lf 12013723795) (lf 12013723795)) (node (lf 12416589985) (lf 1053962167089184858) (lf 12416589985) (lf 12416589985)) (node (lf 122610245099727) (lf 792721502327144480) (lf 122610245099727) (lf 122610245099727)) (lf 3244369)) (node (node (lf 1279039888305586188) (lf 7822320306140008218676) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486466157489704943750) (lf 7231817306008113594376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 8781541992974418231352) (lf 66527500755017) (lf 66527500755017)) (lf 3416479)) (node (node (lf 1368103) (lf 954873077803057210) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 5682272791614206427148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987) (lf 900805692213231644)))) (node (node (node (node (lf 1597573) (lf 9150395794262824747036) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 126450683084858) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893198023) (lf 747674510937079820) (lf 13893198023) (lf 13893198023)) (lf 8121032761)) (node (node (lf 112710479093893) (lf 112155286749224) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 963886874932985940) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 6272640665065582018582) (lf 122609976631495) (lf 122609976631495)) (lf 3375405)) (node (node (lf 810733704834072708) (lf 981879282807029804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 55531042054213) (lf 1103463281961631756) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 882795693897973796) (lf 15504007331) (lf 15504007331)) (lf 3162463)) (node (node (lf 1318945) (lf 981883682330198068) (lf 1318945) (lf 1318945)) (node (lf 14027399305) (lf 6494001586253917896712) (lf 14027399305) (lf 14027399305)) (lf 1630363545428901930) (lf 98965106638900))) (node (node (node (lf 4630683653) (lf 954848889352650780) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 9150503904843137646664) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724066449) (lf 675621314945531924) (lf 114912724066449) (lf 114912724066449)) (lf 3318163)) (node (node (lf 2214731789) (lf 1035937872303685672) (lf 2214731789) (lf 2214731789)) (node (lf 1098977826827436180) (lf 1035944470044786772) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224209946) (lf 882787997316579350) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473719)) (node (node (lf 1543675913) (lf 9150539918246993887276) (lf 1543675913) (lf 1543675913)) (node (lf 125908377247941) (lf 6051162634893771505672) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 882796793409601574) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231)) (node (node (lf 11476983971) (lf 954873077803057206) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 7305793433487435923464) (lf 120410416439491) (lf 120410416439491)) (lf 15906676941) (lf 117656804573242))) (node (node (node (lf 319495) (lf 1026906484464451612) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 1035937872303882312) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 7231862348601457147924) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 14027071633) (lf 1117010363385823272) (lf 14027071633) (lf 14027071633)) (node (lf 66524279119913) (lf 9150621006130030886998) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 828747000811290650) (lf 14832853149) (lf 14832853149)) (lf 3260743)) (node (node (lf 10470252690) (lf 900818886352879668) (lf 10470252690) (lf 10470252690)) (node (lf 98531217821735768226848774) (lf 666607518621007880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857387704518) (lf 882802290967740464) (lf 130857387704518) (lf 130857387704518)) (lf 3424627)) (node (node (lf 125905692565667) (lf 119853210615862) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849541) (lf 6051198665889813790732) (lf 121509793849541) (lf 121509793849541)) (lf 131407344877774) (lf 1035945571099918422))) (node (node (node (lf 109960827576454) (lf 94565516541992) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 981896875395989580) (lf 3288719399) (lf 3288719399)) (node (lf 14832804037) (lf 7674737328758622568468) (lf 14832804037) (lf 14832804037)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 126451354222632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 125351842578528) (lf 5033730115) (lf 5033730115)) (node (lf 122610177982670) (lf 882793494874718240) (lf 122610177982670) (lf 122610177982670)) (lf 3375445)) (node (node (lf 121506572230797) (lf 8486403092794760036404) (lf 121506572230797) (lf 121506572230797)) (node (lf 40136939708425) (lf 6125039683181291503624) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 999900279326097464) (lf 62129454227529) (lf 62129454227529)) (lf 810733703893778460)) (node (node (lf 88858040197222780681601030) (lf 1035937872303685690) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898083468) (lf 6493929530858903093260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007219) (lf 1053928081825529884)))) (node (node (node (node (lf 1335443) (lf 85769423601692) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 125351842578490) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 7453313345080875483148) (lf 16040714439) (lf 16040714439)) (lf 2007261)) (node (node (lf 918828891648401540) (lf 7516635176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 8412697198885266473044) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 7674593214670058078230) (lf 16711868629) (lf 16711868629)) (lf 3211569)) (node (node (lf 7822230220957683957892) (lf 1116987273641410604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97926681079912863791333380) (lf 1103489671851704356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 6789167522324991524902) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 10625756950164884652048) (lf 1053941275965521972) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 8191102041038283653128) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962059) (lf 963869285364187188))) (node (node (node (lf 11074084997) (lf 954848890426392604) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 8486457146985404858440) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912791199888) (lf 7305604288900155785236) (lf 114912791199888) (lf 114912791199888)) (lf 3383707)) (node (node (lf 5435957257) (lf 112156629106728) (lf 5435957257) (lf 5435957257)) (node (lf 11437512781245968695334) (lf 1117009263874408532) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733439179) (lf 909809595080851478) (lf 121510733439179) (lf 121510733439179)) (lf 3440955)) (node (node (lf 3825393673) (lf 981879283209945132) (lf 3825393673) (lf 3825393673)) (node (lf 8412670172896167502018) (lf 7231754255613330292744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 8781587019075087368230) (lf 61029942616135) (lf 61029942616135)) (lf 3359083)) (node (node (lf 15235113123) (lf 112156629106742) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173398221003) (lf 882780300735184904) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1957999) (lf 109957605818375))) (node (node (node (lf 1368199) (lf 9150638988642703196188) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 8486529204579442917448) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 6789149498030877360148) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 1812111379) (lf 1053962166686400552) (lf 1812111379) (lf 1812111379)) (node (lf 16644513972) (lf 1026940568519573594) (lf 16644513972) (lf 16644513972)) (node (lf 995415378645057692) (lf 6125057710773940551712) (lf 995415378645057692) (lf 995415378645057692)) (lf 3162443)) (node (node (lf 14631002258) (lf 1035926877187260468) (lf 14631002258) (lf 14631002258)) (node (lf 127007486189767) (lf 6493929528659879837704) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 1071953475720249392) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375481)) (node (node (lf 125905692565637) (lf 7516979254) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 6789068428839538032652) (lf 130305886871693) (lf 130305886871693)) (lf 7584161873) (lf 126450683084811))) (node (node (node (lf 352267) (lf 900818886352863272) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1035940071327137868) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 6125039690877872898070) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195173)) (node (node (lf 5704491029) (lf 136347495825448) (lf 5704491029) (lf 5704491029)) (node (lf 13624713411) (lf 1117019159478976608) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 6494001601647080685604) (lf 6510223393) (lf 6510223393)) (lf 3490133)) (node (node (lf 121506572181645) (lf 9150503893848021368884) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874309) (lf 7674566185375712411656) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 7674755369545411149892) (lf 57731139051561) (lf 57731139051561)) (lf 98965106622504)) (node (node (lf 88859811120685952352403462) (lf 112156629106746) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 675616916899020812) (lf 6376005711) (lf 6376005711)) (lf 134155586912434) (lf 7822194192156302082076))))))
set_option maxRecDepth 524288 in
private def p28235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13740d1474f80c239823a6c3fd1c891d2e03d8e4680d7014c03541f780ae07da045c07b011508ee03f823a82a701f40a9435580b20d52043c07b010d0e9604083a486a701641a9435980b20d621abc05906ad07ee02b81fa83ff015c0ff41f980ae07e2096c05502590e8e04083a2874f02041d3408980f602223a3c429079d08f603f823c875302041d4406f80ba01ba396c7630ead1c1e3b187068e4f1d8c39646818eba1a02330c75d0cc119563b586548dbf1dac3a346c98ed61b7a362c6c90d891ac636486b08d371b2434d468f8d921a3a33cc6c90cf119ae364866a8e4b1c9c39247098e4e1c2237fc7270dfd19de39386768e8b1d443a247398ea21ce2374c7510dd11b763a886dc8e5f1d4439746358ee218d239fc7710e7d1cd63b887348d8f1b1c3a747218d8e1c8237ac6c70de91c7e38f874c8e7b1c7c39e471d8e961c7233ec74b0cf918ce3b686328d9b1db4366467f8eda19fa2f8c75b0be11d4e3ac85f08c6b1d4c2f8400f8c6a003a319c633001d39d606b8db48a6b180c29a42b78c0e0ada101c05f0405081602f820486d301841b4413380ba04ca03bc05b00ed04c602e81308a67180c299453b8c0614ea29bc6030a6d14e6301853888ff181423f407380b601ca15ac60705690ae630382b88567181c159436b80c20daa1b6c06106d90d9e03083669b830c146e04db3807e36ca6dbc0411b6d39ce28c80249ce316cc3114e6f8d5a1a663a886989cdb05840d14e6b83ce16dc3114e698b760fb21b7c06106dd399e06b843c8dcb1b1c372466d8c961dac3364e6580f602e41298033010d398e01083468cb7016c01f80728153196c0544e158076016c70a4dbb807e36ea6e7c03f1b9d398606c84110161397e06c8e5d882602c231cc639011501e602080789cb70dec72cc5dd085d395e36886409cab1d5439b41fd83fa02a2729c6d30dc31db43704e5181aa068a727c4f909d139360658e4b80be02c2724c3810859390672083c29c8f00a40454e4387f6014c17d8e429c8b014c721c37b06a9196632c80a89c83007405846598cb21914035465f8cbe02a271fc47b095536b627d8dac8edf191437746558caa02a20f6c1ed03f11d563b787550be138f60d882729c771914350468789f610ca0fec68703f9385e00780a91c2e18ca34ac71f0d2938e602e849302611b3e3ae86ce8db71b1c36d4e379bf2389a31cc639015138d60d881e28caf195c0544dad815210cc6d686549c6703940974e298c8a193a70fc44b09c612d235ec76f0d791ae602d803d0d71262602d8e28907b1bd4363865284c7032c1318e1e8c6318c437a4813907a262407f8812907b03f4081883c9c631ab4346c7510d1918ee31d86fe9c5f098c0c4470f8ede1c3a32ec65d01511be63b786f89c5b0a541514e2b852a0b92714c0d100dd389e14a82a09c4b0bc4703c0c91c0d388e20a80b0825f017409746bb852a1aea348c76b0d211a163ae86848c8b1d74322466380aa02a4331812c8d770a846fa82e48d3f1dc435d46938d261a7c144464d8eda1932704ce090511384e2f88e130e51387e022809a9c331db434946879c321a12341c0571c3d18e632a876b0c9518de01d803d030d18c605486390cbd001634186870c6218dc32086d90009388632c80a8800b001403546d58eba1b5270fc1ab03f1387617d848506b10a1e04382870c9a1a7e3b6869e80df00f40374071807a01c270dc40f0161198e3318e198eba1962351c6370d45001600283549c0f05e4703420180be0802338c74b0ce11b463b586d09c2f1db432b4e15818e01ba709c7710ea5384631b86868e831dbc3a041ed8d0e02a431b865c83cb079400a81ec9c1f0e5403a4e0d81da057a705c2871c1302a434e876b0ca9381e021809a9c0b017c0d7820080eb016c03a4e03802e008c0f14e0181a20a3a35cc0cf00dd18f631e86b89beb37d435d4dff837206ec2ff4ddb89ba376a6fec6b91bb218f4385463b8c761d9a6fdc09107ed05ae0a7816a9bf31d84354c76f0d5137de6e180248d671dc43594df58ee21a9a6f9c44908d137c626a86229bdf111c6ec4ded82560b023abc7570be119d633a86fb8ec61bea6f5c0f30bfd186e300861a8e2b035c178470d829619a631d86688c7f18fc38684b28d871c5439386c29bd31dc43864de7896a17c438887630ead379637b87038ee21c0a6f1cddf0bfd378633a86ab8ec61aaa6efc01f004214726eec1bf0485376e0d0809103093766309812b090d375e2f98da68c5f13642db833707d9113e224844f063b0c7400786cb0ed618ba221c5b309aa0ed41f64439887202b42214dd5888e119a6e9c01300420d026e8c1b10485373620e8dcc892f126424b80f69b9f016c068806e9b570c146d54dcd892213da6e5c417060a0f0a6e4c2890d061dac34e4dc7815a068a038c05b019e01c2332c6d70e9619926e2c0af0049370e0d981b5836a17fa6e0c061082e0d9a6dfc419078536f621080b088c703ac2314dbb819e36e602d806e9b6f033c02d839500e11c5e3b587169b6b104c2204db380b603440394db1885a36be3688dad8ed61baa6d5c417077536a60f081d9004917d62fa8da789ba188a6d2c1b70481368e1cf85968e571dbc3954da1873e12e26cfc0f502b136762fc82010ab5366e22a845700493666271844b0965365e213842b1509) (q (ReplayFast.packedGroup 6 0x3fac7f68b919a0608645c84fed80be016c106822517393fae02f805b179634f41058d1a9fd309943114fe78f0e04ac3c04fe58422082c6854fe39fc60b2c167877e9fc71e0416a87969fc316e429d4fdf84162f2a7eec06100be3f6e285855a9be3111c2c58de51bb11e3e3c4862d0f1d19fe2dd8df08b17040c78941fb85d2186a0e9c1a70da61b6433f8e110e7a074c0fd82cd0b153f666dc80150401001600281f89faf17e42fe81c09f8b1254098466d8176064c0b384af1d1219b47e24fd5834e3f4e13f81f89fa310b473cce790ddd3ed601d8fb49c1f01047074fcf9b8a0da27e6c41f06d13f2e677821119d93f262e885130aad3f1e17f83ba9f8b037c0b381529f87130c0af4fc19bfe08027dfc055032a19727dec30d0bfd3eee07480150532045a7dcc04b08f60d1a7dbc175024113be26a83ad09dd3ed606380729f67106c2cf830d07791c4e3a287129f631cfc3534faf8c1a3eb631588398c52277a3bcc77901fa040c41c4779901e03fc4c247779f5a1ddc08187789f5b03fc07e879c9bcf0a5c0a78de6950f141c2848a869f5711442ff4fa9807a01d27d3c31708da1bf4380872f0d6214ac2f682a49f4b0c5c2f4c5070a4d179e2f385e91ebd3e8e22c84c91e1e126a7d0c1cb054a1ab4357872f0dfe14a42f584689f3f0ed41fa4f9d8a1614ca786c5071e1a164a7cdc29b021a0ada7ccc5c10a12164a7cbc5bb013209ba7cac323066a0092731c0131cc53e4e02380a29f23141c2948f0b9e161cca7c7c0ff1e253e362fd82b29f1707242964e558c222ff60fa8e5497f33e2c5fe83c717f13e2e1e483cb19693e2617d8e169f0f0a3c1784f8586321d4e3a98f838dfe119a7c0c6ff0ea53dfe26e83f29efb14a47bdc72f0d593de614980fd05453dde14982a29eeb31040b28bd69ee707247b8c5070a513dbe2fd82b69edb15e42944f6b8a0e08dc2ca4f69873e12ca7b3c39f188b08dc2cb4c4398862d2c10882e9188937b63098dec9ecb310c5a58219189d3d8e2838237073e16627b0c44902063d7e2348f5d85463d6e35887009eb318840c24ccd846e33327abc44b1b413d563a286c09ea7072478a4f5188b23d3e27884d09e9b181c3114f4b808e027a7a4c1bd037e17fa7a3c1af04053d1606c843e9e870ef41e184d51e213d0604084050ca93cfe11582271a613cf623b84aa9e7703540584f3984b63cde0d88240844f089c5d682151a49089e114820f044e2e8279ac57b0aea2992799c5690ade158c5304f318a0e14aa797c3c9078e2f82796c6fb0e853cae2d785b307753ca620f8626858b035c0648be6857b0af42f482c49e4f124418486270a9e0da2349c5910d251a4625783a2847b012408e4151880e164413e80bb0792022432586910d920e941d38007001a3b840a8823c8edf1dbc2174f2581e6057a319c6330c853c8e02680249e430a342dd809304dd06a613a81a9049a08ea78fc40b0a7e0d5278ec4951e3703b40984f0f882e3c3a78cc2670196027a78bc4dd0132062278ac5050a513c4e22384689e231164265412181ce055a08dc1210026046a787c30506d13c3629387270e850d2628881d70a690cfe19f801706913c2e35882a09e1317ec29c4f078df21cac29385eb08cd3c16229847e9e07077415b4f01866e11fa77fc3370a713bf66fa8e2c9df71bec35f4ef98a1a169a77bc4d5076a132277ac51100491b3636686ec9de7044423f4ef18a22143c0124eef88a613223f3c113056d1f7e3f387de9ddb04140b646738d3e19ca775c6e90e253ba614a82e68fcf18b43f34ee7810201fc28385989dcb106c2eb4ee380ae1b6436a8e111c4200240fc4ee18102101c32a4edf819202c276ec01303c53b6e6ed80b09db313542674ed785fa0e2c1b34e559caa152272ec2b1009207a272bc64d0da51d5e1aa8e5700d5199606b8e5c825b015424287570cca04b276ac6070c0607a2769c02f017a08ac1c1806a9da3144c2d34ecf80760272766c0ed025d13be277845909913b2e07681569d9316ec1fa4ec78bb214fc2e34ec581e6055a761c0e702e2055a760c1e503ce0a6415a4ebf817600d41e6808a9d1f16c47474ebd82ae056c07a84c88d2709340d486929d770e5c03b4e738a3639ca75cc54f0bfd3ade26c86050c453ad626d86229d670dbc1cc4eb186120c1c2ff4eaf88220da2756c72d0e2212ca0fbc68503ed3aae20e836e9d530ffc32a4ea7803e045a752c5b30b593a8e2e986269d4304bc74fc0131b713a7628685329d3701740584e9985ea0d4a74bc04d06813a5602e8e229d2707e400683549d2309dc2a085db0b8d3a3e28685ac9d1b10741b34e8b852a0b8a744c3cd01113a1e20883669d0b0bf41a04e8380460d0a740cdc303cd39fe30086229b9309dc2a085db1b9207e22e4c71f0b9139f624981329cf7370c0f54e798c8a01aa73bc5dd051539862a18e5b85ea0d52724c5b504d91a4e13a86930475391e375842c91f716cc47d4e45865a16dc6eb85328e131c243a94e1d8c7a17c23b8c5b504dd0c0e06b81a286030c0c18085fe8edb011413483eb013d1dae13486228ec7064c32a475d8d661a9a31cc03d1b710a1e13b8207017200cc129807b050d113e03d863883db015c0f641fd80ae07f2226c44d089d1d6e0628e5a800b01640024759817e3922343c3ff0d0d1d5e2028e1c8ea3) (ReplayFast.packedGroup 6 0x18a43f04b6996a60e1463c4b5f8c3218d43af4b4986e21ed25a3c6ad0d1a08c259ac37517752cce28585348f6f1edc5d047e58032004408e81190faf181c6d342878156017c67a8d3503460bbc0bc81611aaa0a1c61247d386e201843da8d8a8f9b0df43da8c7a8f5f1aa415447ab831a2f423d1c7a307060ddc6b647a39ac20df46b347938f2633240b38c0c8f2705a40b18c048f1f114426c8f008f0b16ec04c83f68f070bec1d147818f022d2c598816516911e063c08b3502ce2db23c0c16902c62cca3bfc1cf0a591dd6030805b17620de45da475780c2016c5ab837916a5000e00680030ead0d46030805d00b62dac1bc8b6483f7018402d8b8306f22df20f9c5050a4d07c626a8f4c82531904368835280cb07ec2118601015e018402f805d00b60064008877f0942128c1cc861b05ba047409481f10f9a13dc0f9835104560194651435180be01741a88c2f193205041778c7e86a3017c09d81371eca0bbc62e41f380be016c00c8011023a017400d8ba1169e2d6c09a877716ee135c1778623172e087c5c2853103d107c63bf84a1094607ec30d82dd025218040f881f3042604a410680190022047402d835105d22d421a8c351015e016c008801b026a1ddc3ba8b79171213dc0f181e909ae1f123bac0af00b6004400d82ef17022dd427b81e309ae3fa21a8c01900220474057805d00b6006c5a38b6916be2d643bb84f705de078c26b8e2e83e7017402d806516d507c600c8011023a017410c821100ca32ac61b82ef0282321a094c7810f0e1f4c3c240658032004408e806100b604a40328c79026e2f0a094c05f00b604966328137174101967f380190022047402d801b00ca3f740f4812516ae2e5409a820717060bbc5d64125826e082c62d406587fa3f9c00c8011023a016c02887d70f4604ac09481250eea1ea43d7810303e607c41a88b57017e019470b477f83f6017402d801900221e0c3e1861b0f1e0dec1bc8b6b0f561dfc7f3849f023a1e4c3c247ab80ba1e3c1bd805b06f22dac1b98bbf00be2e8400e801100361eac7ee81e9068a2e5423d820716ae2eb409a82ef17051eae02d878f06f2017c1bd8ba10032004468187a308561f940fa834f0f56127c08e87930f511e3e030805f00b6004400d878f17362f0c62185850ae608345c781e91fba1f92621c05b00c201745b2801900221dfc7f3849f023a1e140818b528f1f018402e838500d21e3c65d47838f061f0e16e861a8f071e9c78584a500ba016c6218601015e02ac02f801100361e0c3e18ca119462d6c27b822b044a134c64c8c89051e07a43e2c5b90c451f0e3cd805d00b6004400d878303ea1f147ee87c303d2072c64a821916b13c2e621805f00ba0064008849f0c361ee416e879b023a040c7858c2e9887017c02d8019002204ac3dd849f0c361ee43c182dd0f3604740818f0b18ca2d3c115813b18ba0bbc6214f0b8f361e0c02d8011003607d43e28fdd0f8607a40e58b4d0432316a71dc10308d91e8e3cb81f50f4537f67858f14851338ec1444df18526072c2828f151bdf18447094d038f5a07d43ee4ceb8f5a1f740fa87888faf1f5c3d581f50f0d1df66d3877c98c72d9c09a8b54986316c41de4bab828604dc6564b7980ba016c5b48bcd1756084c7f347d39be21dfa3e6c05f00ba016c00c8011173e328409f81371a5e318c16e811c83d707ac31147b7840e2eb20f5c011003616dc2dd81ea8f171aa4151477b8276050461a41fb8c36018402e81fb05ba1dec3c187b70f161f3424f8fe719721f3e1be8cc08f9b1dfc030801900221e1408e810318ee0df463d478b8f06018402f805d00b600740088bc117962d9c5ce83751fce150c5dd849f0f163f741a247b783f61ed605780ab08811e4e0818b568f1f0b7400c8011027604dc7f3849f023a0bac627477b8c3607ec16e80af01561104030805f00b6004400d8d0303d23f743bd8bc117962e742a187c50b0a1f923bdc05f00ba01a43d387c503ea34f464f822b0276348c1778cea8a03084c5c441fb8c36128c0fd83930f1e0b74280472596ee084c5bc4723843208ac673450189420b1c17485010e460064008811d00ba016c3ea87cd0f5a1e84081812b18622d1c1158c368e471c8c00c8011023a1dec39281030f251dee0e1805f00b637bc105820d16ad1c8e39187258f2e1e7c3ce879902560a5c30984471bfa0b02391c7230e4a1e946f887b68e4b065c00c8011023a0a5471386a70d5e1a7c37f82e5029a1c940c184d70206162c6f987d28e4b06742c5877a8e471f243d487b50c2604ac14b8e270d4e1acc160450189420064008811d058e3fd47f987230f3a1f343c98e270d5e1c9428047938386071c0e587931fc21f3a7fac2eb1ec937be6328c51043e3172391c72302061e82391c5010e461c1c08187971bde1e7a7f9c7b502061e627f8c4d70c453d9602f805b1ec93fbe0818e2d1fdb1abc37f8f129fd731a45a8821918b937967ad8e2c83f71284030805b03f60e62675c05f00b62dfc675821919f907ee18881fb0f0e1e143c08fe70c26111c2438de508cd07ee02f805d00b600640088feb03f62f2c69e8cc10422356c16e82ef023a33f409a8c7a83f73f74030805f00ba016c0fd8bc116ce2e742a187d702561eba0fdc05f045608640fd8d229fd7340c008801b05ba07a2681c05f00b6))) (q (q (ReplayFast.packedGroup 6 0x2a9c4988f011191232e0e388ca9f4b11247d24f839f0617a27d2c3171f4a3e0e7c18730a0b3112482bc447158937ee26e8dfa8db31c7c36c5055820611a2829c2c905413c1e18c8f069fb303447ec5051825e126a7adcf771eb611b27aecf5d08d9413e39e86d8a0070b1c8018700a06340c43984ef583ea341a19dc53b0a6a0cec77a504d81561ee2825c293054141267bd82a8a08f3d742c550458e0219ac0a5504382561c043358144a083071c472503f858e186a81ec04501453ef61858fbca0770b247fb503983de156a81bc1cb10e140d62228468a067011404e50318dfe11b2817c30d0a3940b60e58f14a057103c1de502986323752813c305082e0ef2812c3c3081e0fda779c4d906723bca811c7430e4e17a2361c6c305cd408680f862d0c522aba80fcaad0c562afa80ec021002e047280dc01703d1406621b80b0a02f37d474550158dfe1cc2809c32d1f3940463b0900f8d521be415185ef08d1403606b84409ff718447fd500b8a0e3c2a804c45d0bfd401e50d8fd3142d3ba677490059bea389a2ccc72d0e861662801c6b11eed400619d8fff83be14e27fec861020a2afa7fdc72d0e853fe614682729fef340c2364ff58c5a262a7f4c1b704913f9e2b08dfc9fa302fc7e84f3f80c63cfa7e5c0cf00ed1c8e3918fca9cef031473b412d832a04b2763c40b1d8d37261098dc88eb710043ad4c77884631da3abc0330ead3f9610a8fe488770df421d4f9f89aa3e7a7d5c6051f553cd62b18f349d1302ec744468781861a1a7f0c1b904051ed61fd87b48cdb00c4336478589ba1e127e9c5611e291d2e05a874a9df316c477c4ddd8b4237727e1c3bf077a114c17f847e9edb151c0024f33883a124476b4f2b8ab2155c20e84911dae381429b4f0b83963db2780c5671ea53b3e395868a9cd7007c00981e89c5f0eec7474e178a1a16c429a4d7b9e5616a2050c0cd014135e620d85a30bad001600180049aab13c47884d478092047a69acd731af216446a34c7986323cc2618c577186116062bb856b0b022c2263bc37b050d31d663a85690b0622da63ac8bd0ada299a621cc3114c6160c45a4c318b0a160447a4c2595720c645474c058ac215dc2ba8a6694bf298c7998a5e970303d47e14b35818e3b3a407c1b103cd200e22984ca8fa317fc18087cf8a2e00923e6c2fd1d0d1ed617b83c707451df601c837f0a4a0c7a3bac5b30a320ecc2d346818d021dd43fe81cb10051dd60e381c9101d1a063f587f5039e1fb21a8c07700ea02b400b8366869b151c7e940ab80ba016c0558b3506e20d343da8350869b0dc43da834c87e713740c4435186a22d9a0e8c64f0d0207421a6c05d06f61f3a0bdc6050c0212aa055c17b026e02aa0fbc4d908fd02ae0558b3506e2016c3da87cc824f112423340ab81561dd459a817b024e04dc1b8805b03ee31e41758b7e83ef0dc4621813703ee07ee23b862283ef310c00e8011068a0d046028fdd00be016c0fb81fb0a861ed45ce41fb8fa203fc3be41f780b62e02093c13502f502ae0bd8135166a0de41bd8371024e07ec62180ab00b6007400881a303ee0d041a184770c4616e404f8b4483ef310c02d84dd0c460fac5a24127966a05ec3ba803107e607dc23b837118860074008801b069a0bbc3118c2506860f142dd8e6b01760de41bd805f00b601445d08bad024e2e52612c0bb06f20dec02f805b00a214c45d08bc7175a2e541e48126869b0dec0fd41f786e207dc59a83f308ee34d20fbc0af003a00441ec8c310685049e0d38277040e1d5c1a6864f024e07da1f9c37118860dec602801d01060fcc0088341181b0f5c31143f386e200740088341084602ac1f984dd034607ea1f9c01d00220d0460283f2975712b427b4b79898a05625b4c3771b091dd60bd805b166a0dc402e877516c20dec3da8baa8eeb016c0bd813706e21ed43ba8bb2966b0dc40bd8b350f6a04dc030805d19720e1465d4287850e0e041c18d8a96930fa41f58622966b016c030805d16ca05ec5d882eb026a2df2336c169016e022201bc0370cd91f9629987d38bf211fa0bdcb4902f51e8e25584a90c631364228847e82f718c40bd806100b61f343d18bb68f9b10ec5df837317951e8e5e0837f178510ee1bc8b3482f710ec1c1838102f61f4a3abc253011510ee0bd863100c22d24143cc0d1af505ee21d837d06f60ddc318837100ba1d5c63a817b03d704ec65b417b984a1ed41438cf51a2a05ec15881ea8eaf01843d1443b86fa0dec1bb863106e202bc055843b1b0918c61b880af015600740088b690c620d0423d875706f60df421d8c7a8eaf016c1b8801d00220d0423d80af01561d5c21d8b548c630dc43f2863116d20dc43e6805b0f6a2d52318cb6900b60dec1bc8b56886318c42184b6980c2016c6aa8b7916d231da5bcc37116f13586030805d0bf2126a5bcc47b16f135561b880af015610ec1f08c791a6b310c3114d038e021ac4154417b815605ec0d14cc9890a1f52650c1ab03d932667bd852c8d0709ec3414c79815e02ac1f1843c869b09dc0d38253089e022c1a6864f0d0a07e2621c01d0022181430183448fcb11ec3f2847b1809309600c80110c0e181408e4b43978a0f2c5a14c0d870a35f2602c01d00220d142db834096f300740088b789737180c2db8da697031ed45e54b79868a0d042db87e496db) (ReplayFast.packedGroup 6 0x1f6c095805f00ba016c16f879116c2326c10c8cae8f531e243ed862d0fd11e960e590f68f2f02ac3cb87a70f4a1ec42518fef0f511ec63c4862b0f6133260e58fe698570cc42dc8f9c96db1b3c18f401180320044251811c8fc7168c1de47e1829e387a3eec19d18551f6e31587888fab1164278849a8f8304dc3d0c135170518ce319806a8f131e843c447ad8256328a3d0c7e10f821f543d087ad0fc2018402f805d0022006c0328fdd09c2156c3ed81e91ac215e40e58c95199234623eacb6d0f861f8a3e0c6290fc51eb63e082cf0f591f065b687e30fc21f742b6805f00ba02ac3e087ad19d61284651812b0fa946be1988f9c9cef09e473b51478132451a86ac4d521a940062dd90009dff16dc77f475781721d5a7cfc5b31f3d44fe26b913e869316e41a443f181ca04c20e9c22303a50fbe1f8862107dd46b601f8df6a3570a3405851a98096374c08c51a78a2a0d9a8d2c03d00e5468e0828e2ca343012c1a0519f81ae388a0b5c16b1bc238b28cec3ad099119d622480ff08d219d40b5519b882a189a8ccc24904e1465e0478ff8a32b16a46d2855ea3273c3c75783eca32310142578782a31f031c04f518d8a1e0ca4299516da2da14ea8abc33d22ad462e229845702bd46260c4818501ce08f28c3c04b023945ae0f0916aa30b08dc12a51838092078a7d8cfb10b291da635887690c31460619b83f6a2ff0ca422a847ea27f055489f517d88b217fa8bdc23705c545e60208074a2bb143429a917522b93a2601a8e88a17f17ec0d990bea2ef0b3c16a89629dbb007c76e5175809a14ca8b9c2ff004945c646481f5155145be20f849aa2db0d04287853486170c2c1dd514588921d4a857c41d06d1371626b846102aa371485784ce9b8b135c8a284cb077a05546e250579b42415c552516b9b52456408482b4a2d31cfc2ca4fe585fa45625d4cba917163f94680422f838e08ba8b3c1c71c4d459607885fe97630de41c28bb0a2c7122c6e14f8d9f1a14d28b0c5350bf6143c28882b722bf0424012515d8a1a16b471a8534a2b70a543a9515985320a6c01251578652455a8a9c45922892ea68a98ba8a2af044c8aacf9b056e0a640125153843a081c5cc4387884a0e1a8a8c1130571453e5da8d53042234c27bfc0991efd2ea66908fe51751089e113822d0452085c5cb514d81d203ac2ff514b8b6a188a8a4d13d1a4208645d4514789ba3b228a2c4d70991450e14a8293135d450647681f515fd44fe23084caa27b084c1158b98a27725f42128978a27310ac83c8a2ca26f180c7f85135811e0a34137513387aa188a898cc990541447e88f8728a25f073c0e58878a25b0bf41b5512b8a0e164a894c5651621449e2bd857d0aea22ea892c7610c31448e22484471585448614990e090d7072c435511f889618d288ec955039e26b2837d06f024d446e2bf88e0a233384c7e9511786320c5c5164da18892112c54d47138e26368216bc2d705a6257288ac62d161943de87b82a0a0fb18b458943bf877e41f2889c2d511d944462ff87cf8a2a1f3a887c6f708d14436169889aa2170c9423f5109809a0d0c01181e6a20f0a141195105907a10b2881c4f50c4d408e81190e4a203158c2be88e6a1d31cac37c8f7121d211a287fc319062e28d287ec4470a0e1d4a87dc2930596411a63cd01518f143e639886ff024d43de7bd8f30a1eb07d4651506fa02a3cc2775ceeb079d18fe31f8728890f0a8c8378486a1e7082c0a350f181521c742734fa782063e9a877c6350e523dc2876c2930596040c151472d8526184c39650eb829a060a7d0c5791f4143a607c90e783860ada872c5070b29438e73782a8a1c3073c7c850df859e255a86ec1f51a79436e0678188a1b31aa433350d78a1218442e0854983ea152286ac4f3075a1332869c015003e047280cc41b1f7a0f0a21ac4352031434623590150bd142d614982cb1ec1426685a9098a19f0e7c1e750cd839e412a865c1c9218d432618083428e0f112c27187071c3d431e18c8127202a14b27c1c3191f053d7e14984491ebd4316149810306263d72861c427079d43060818f5ca17f14cc02681e2a17b111c3a94f2b8a163caa85dc5bf09c2189a836c0f1026136668368d98877f10641df50b988b617fa85bc10f03c20ada85ac7110df6049a829c293038e414a859d097008e061a854c44b09c6376225bc39f1b4212dc2f584e12152164a19ac3350a6d411e0819046a163040c15450af88320ef2842d085134542b63159082a157142c84e50a98b7e189a852d0a5214f2b943168af0a14b18ac851c62915c542860818df2a0c34184150509f8a1614da84ec3610aad426e23386e90df9003e338800ea133112425a50978306061c064809ea12b00540118340a127180c28585fea1230a1412a508f95ca1124557479b81561e6a846c429085625b2845c3bf21131064843c41b0c4d421631689aca10718a44d05081866212a283fc0ad051d41f66e59050a04b40941fa507b87ea03342205079885210945285077838e0a8283ac55b0ab241ce20f8366a02716dc80950719b86078a837c6a90e091c1e38887071bb141b63838710a06f073c81b506b8042005c08b50698a2e17fa833c0cb01354196034814a85af0b3416b889ca0c70c4423f5061838e23b282fc4d308a64176026804908fd3b3e767822ea0b7)) (q (ReplayFast.packedGroup 6 0x6ac125824117b53a460538be70dbe2f8c03084171d2247940584e91860a105c2ed8dab07860f142c7842f1d221c7c37951e597ce1b7c5f191e517a606440c98bd117d2126409951e5898a2fa40ca818f17a22f5407681a102ad453e3128be89cef2fac36fc6df1cee084c10f8bd91c0a2f5a36fc53f04f217741fe869d0dbe172a8a4cecd17a6062c822c2eb17a93fae5f5820d1b9e2f5a3a7c5d90bb62f9c3a78bdc9dfb3bf47154e79811e06225fbc04902312c8622891e0963f12342ff47998a0a1e6258ccb21163e0f3458c4903920609441268bf692072fc41278c8c8fff240c3ff81030ff9240e07e80ff1205341e05f8e790f0d30966128b08982718ac4724b8b809a0d1a5c2c043023d2d16025811e8f0f0f1c3c34b3da3ca22ba116c22d1a2634c41058bb4845b08b410c820d171508b66808225173108861108d07045a2e12110c22104462e8259cc30b077620ee90285fe902320ec08188108e4b1c945a28b3d04262ce25a2c2190456304a392cc1b208a2d12113c2272292453a391c7230e4a2e0a62ec7e90a012e5e5bb8b7599be08645ba4b77844a08345bb4b8981fa1ede7f587b716ae084463247b798ba084c5a745018f6e2e5c5c48500a34b034c8d24b978f6e087c112820d172d482e1bd8373177d48260688076a2d30054011834487130e242994f89810a04140b74f75889203fc2344e6f852a3d826d3c5d70c4d317610c822b18b933fe128824f18a933162dd8da6988308042ac4697a30a08dc8b48696850f0df41434c3f9eea30e2604cc09198a059c6204b89843208ac1128cfe9677100c7c44793a2ce39bc8c242c18f2630fa091c12305812cde59d8b89166e093459e4b89849e09445c44ba397ae14945f045018a022e125c3c6d506a92cee59d8b8704a62e8a8e8c51323a1481e22c84d0867716dc19d4b47968e0a92902c02300420a72901c5b70a651cb6225839f0e5a1d0c2c947d389b20cdc3e98efe9db3008422f81571db13ffe2dc833d1ffd09c61389201819602728ffc51103ae3bfa8fec6030f8947ee2788626a3f3373c17851f78c56256a8b7c4f522de189a8fac4c509ed4106444899b039224124a2d037208225128f9c5ed054147c631e873aa3df14148f6ce130a4d47ae51d81051055290e5208629148547a636886caa3cf21540828aae902f21040818816a3cb21fc08287eea3c715e455f51e1893612747e651df846e0b9a8eec4d909c915263088548a3b738c411747358e6a1a9a8ecc51323af173c2d44eb58c0a3ad28eac1cb05920a4c7c8448b8abe122c7e051d389a23b2c24d51d18b9e155a741c0151d05473e02180a2a39b0a6415951cb8b72077459951c98b7214d28e3c0cf03453cae7958626a38b108479d51c38b9e189a8e0c5cf0ab146fe22c830a9a4b07d414b82be8f6f34943db8b949a4b3494108820b1a1d3496683821d1a49067e27d819ea37b014c05e8275015146ee30284d30c4546e672f8626a31f1884137403b8076463a31fc4490a0e0c64293839f0c7d3da62258f68a36f16dc29d4f6d81ce03ac2654d5389b611fa685c40b1ed9331e05a806a843710441b6420f8436331c1078d53040e34c2663ccc7043e08346904cc79a16084c680421b843608a4111821719fd086e1078209043634925d4c2271751083e6878d07041e344a605c3150a4d300e601816702c6302a601cc0302d2331a61fcc3f17c546d600b8072987f312c0b28c3ea36724348d988f511fe158447c49a791ea22440e7887892bb071c0e489a6921b46d48db88f30ad223ba480c90112ba071c48649018396072448051b78ac615d447b51b58ae215f42c18b06a36746c4586856d161146c62b38579162107462bf8b0c806700cc12981d10ead41161088c169fe73b7408b4fed8052021a72ed14d022d054e6e18e5c81c7038c0a94fe39e9209027eec13b186d3d962568158887b188c1f180d908791f361c487cc9d770bec20183549cb301a45ab4caf802632ba70fc021002616cc2d883429ac30a5c1724ceb94ea04ac4e14caf80420d0a5b0c02300420a74180413d826a04f45ef480380fe09d41268e0a8fd3034c75d47db807e07a40f185b90a651f6640e87f303ea21423e5c1b704011f2601e811c8f77105c182836e83a7150c0e983548f733b8c1aa87b3801600340f6479f844a2d3a00ec5b100391e7602a805705851e662b1854a8f17040c3c54797820a3dda3c8c4d31aa90a2605e828900d51e1e1fd842e8efb3b3424d477789ae39fa3b9d04508d9196631384f109fb10641dd44e58b6639fa266c3b909910be60269172837f13c48a941ad818a3962080c0530cb103ee6ff8202815f0f1c3be405f88060bec1a94051848a09040df85a6803b14342d4401189a6200a007cfe30f12003c008862b0fb10046007879f01561eec3c480650022128c3e481030c360bac27e8f650f0d003e3cb86130f12014402f806509ca138c095801d0ee61e6c251879d088e1e643c882970d6a1d5435e86f91e26375408080ff01f60be417282e302a606b4007401d82560194270878909c6184c055829305821ad435486bd0df2162c00e87b90f7a134c22984cb029a38ac3d9401d8022128c3e58f7700ca138431387771fe6135c057801d1c5605340c384cd1cfe0f7c2cd83bc8f633fb47bb47918f320a5c160405f8f2e) (ReplayFast.packedGroup 6 0x145e8819104f601f402a865f0db61974708924117b2151c0fe81ff1cf200340d38bdd06aa2f5c1b880691b662cc2096c2c517c600145e880dd003202cc91280b117ce104c2078be9025a2f9224bc3f908160ff45f68be7233e4864058440785da2f521d4c0f301ea154a162c013058a2cc41c88074874f0ba406d42c5800a03c65e8813f027641145ef400581da2f4c010801924822f6400280b101660e9c5f683a917ca03c45f1849717aa035c74d8bdd058a064c5f4849906ce0dc47488bea858b006400280b1092e2f5416283a717da3a6c5ee85dd08021a24059924117b203b45e9807d080e382224bc3a917ca0e9c5f69241092e491474385cb8a26470224bc0ed17a6062c20383a717da1a2400c8005016202cc9208bd900ae01f413d801f0b95101e1d38bed24823c8c5ec40f187522f941d38bed0d12006400280b1016649045ec805701da2f4c03e80f104f600842a3840b092e2f540c5865d1cfa1c7c925858f0b990ea61d38bed0d12006400280b1016649045ec805701da2f4c03e827b003e101c1d48be30a8e125c5ea818b0b971974650871f17b6413c2e64497816602bc162920d1a162cc21d4c3a717da101c344800524822f6407880ef04f6008458b83a906de14f42ff851317d61d3c2e587490d0a37240fc43a9874e2fb42038019000a02c4059924117b2015c0768bd300fa03bc13d8481092e2fa40c984af247602a21d3c6890032001405880b324822f6402b80ed17a601f407880ef04f6008400f8b170c4a17fc5f48193074e2f9420284af0152197c38e86e509da12041d4824917b6328429e85d68753163c28983a924420bec5f14689800a49045ec85c7a49a2faa1d3c59f249500169208bd9000a39e45ee8feb166208549084005a4822f6446e800517b603b45e980f10b8e2f8c20e8417083e2fa42688be517da064c2578591074e237a2e3ce9517ce49045ec88dd000a2f6c1fc805701da2f4c03e827b0b8e2fb4210841b17d22f940c984af01521c7472745c783560fe40768bd304f6004c1a685470d12328436d81930b8e2fa417d841917c93a5646e800517b60fe4056924117b203b45e9827b08223a542098be317da2fa42a3819319412376056924117b203b40789225248e2f9c209840f09a23a845e9922517ce103c5f2841317d212bc2088bed0aba2f649128be708222f8c2a388dc9d4348a47508b30800b0fe49208bd901da2f4c13d8ec70326062c5f48bd50842107420980af17da2f8c5f38b310a8e4834002821522922f7a763c3f924822f6402b80ed17a601f413d865d0cbe1c7c372924317da493c20b840f17c62f9c928858f1d8e2faa928c01f0491171e1fc80ad06aa1d342e3524f81da2f4c03e827b07f249045ec80570cbe1b94921801f074e09222e3cb3106e201ca1d3cbe517da0fe403e827b00ae197c3728e210daa197438f858f1df20e9c2578be9083a104c5f18be70a8e0bec2e38355084e0e921d3c3f90042004c1d483a705f60bdc1e28be317c20e2c1a1524387f2007c20f842108362f8c5f48be5095e0bec921524d842608645ee86cd1661492e1e183bd09aa132a924c59f0bfd491e00c80b3244a02c420a8be6a48b03bc076840d0816101c5f48be317ca125c3dd4e8781de03b4010801907f21034200840b077a2fa45f38be3086a125c7435243a09e0ea290cc0d324322f5213dc27b2483007c100523f86f6088c598427f8aa217fa13dcbd904ee2f7413f8019016209ec5ed801f051a090213fcbd904fe2fb413d8bdb003e174c124523d8b4217fa91dc71d09d948e61748bdc9b5b063c6d652158d9a48540585237857648428f2cbe323ca14fc5f551e597c60bd41fe837106aa1b5437791e50d0d48d620c84230d9a0e62919d20f17d548c620f86cca45f034c03b522d84f248ae3668bdca44b02fc0619224a45308645f54e9986e63a62730c371072a2fac7308be0a44f3d2412440c1818202f4912cbd5015e2cc2911c48506ad485e12d828e9b7b02fc080401b836e2f6c2408023003609f45f692171b7a2fa42428be30aaa488620f836ea42f09d490b8bdc9d37035474d521f87f60bdc1d2521d883e175a8f2c5d917d502be5f580cf0fd201dc6dd8be707222f5c5f180af23c9486e242914ea2cb04c40779164a43304ec598521781a2485659880d502762f52909c19503262f447668bd29b5b0ffc6d6521185d22f7a2a9c5530bfd413e2c782489e4715045f546cd80b6034405846c786023c8a111c37317c2010436341d38a862faa0dccb17002a008c0dd81b907222c7c1b380ad00e502be17a920d0446074c5ee80c50bc6413c20d8be50f0e1b34057504f819e3f6602d80b09b6f02fc03541d39b6e2f8417a920d07fa373c5eb8ba300720bbc5ef81d31fb22f62111cdb717c20bd45f686df0bb22f746e78bd7209e088c1778bdea41f03142f18432a41b0dec1b98b3123cb36dc5f0504f8a7e2f845d183751e3e413c2c44ca180fe328273cc21317d51b1e1b880748d07031413f821106f6342a004c0c1031e002225ec4bd17b61a0c34486c70b8e163c2c88be5098a372a25ec41d00b62c5c05880cf17022f540c68bd11c1a3b2c25e8e791fc537260d281ab04922f6a004c5db0a82084c13b8e0900fe00245ed8dc903f2092c34482450d8e163c2e34e0984ee015c0f68e09034a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc400280f080f313ec2754005800a04ba02bc02f070236da020c02f0702341a00dc37b1b6d00260c5853d003600240608bdc8013015c00d818b0a7a01e45f1800917da2fac02d83fd06f202c420d81fd17ca1bbc17d8b868037062c0048bed034e2f642a88beb01a22f740698be700f22f8c1bc83fd0a7a2c5c00d8bd104f6483c37786d506ae12048b2401b834e2f645f580d117ba034c5f3807917c60de41fe80b3031614f402c80af17aa016c002818d036e483c37786eb0daa0d540ff835700160bec5f0865517ca010400d9172836f00245f680d317ce02bc5ea84fb229d069e03c8be317d6034c5f3837907fa03445ee80b3015a062c29e80af17aa493413b81a7092d062e03c8be317d602bc5ea820517b2150c0c580ad01660344069924d17ba2f9c24b827707fa0de40d3c27b0f561ee20c5c07917c62fac1028bd90a8600245f680af17aa016c0c581a717ba00641628be701622f941fe837908420bec5f483551b5e1a1a0d3cbd900f200245f68beb00b6084c058841503a62f9a0c5c07917c62fac1028bd90a8603045ee85e300ad030603c8be300122fb45f580af17aa016c00c82c517ce02c45f2922507fa0de421082fb17d20d5427d86d50dde10b479780a7808236e203cc18b014e01e45ec40a797d600245f6923117ba029c0698be70bc609dc10980c10de61a8c14540c183162fac0048bed24622f7405380d317ce178c060841f036e0e441b4418b97d600245f6923117ba029c0698be70bc6030402d80050a7a15545ec82770426062c35086a50d0a1bd40fc81a5034e2f5c01f8025036f0bf41828be117ca0dfc3c3418b80122fb49188bdd17d615545ec821304ee029c0698be70bc60a2a053c00917da107c7ec400997d6002429f8be30a822f6429e80798372080a004c00900af1fa45f3400980122f8c5f586df17ba48240048be317d61b7c5ee83790bb248940578bd5072a2f840ff91e50daa2fa437792350f0e2f92004cbeb001202b4208841717ce2f9402b8bdd014e0d7c6d9807917c20fbc797909f17460dfc51840a780122fac2088be70bb202bc5ea841d17d213ec57e40578012105c5f28081015e2f5420e8be9031e10445f384fb17d6176491283f9015a09e402b88f70f1a0d7c21880791e5d015e140841117ce02b45f58213043e2f645eb81b706be196a004cbeb00b6001458b800900ae2f74109821f04522f645eb8bdf007e06bc01282fd060e0c243ed82ab0bfd015e00480d11c963fac5ec400980122f640dc82008013015c5f4840d17d602bc5ea80092455015e5f5922d015e2f5402b80a703162f4c3a784bc80af2fac91686cd17ba03042ed828b00ae016c00286a10d3a1a1477081f91faa2f940d28bd7060a00fc012428b81820a2a24bc27707fa0de42a1920f0dde1b543428e92858b106c366427b815e2f5400284fb1c722fa2111c03f00e907fe1fe83731cb507f60578bd507fa10845f4822309f648ca0e9cbe317b209dc91283f91cee2fb42108be9247e484c0e987b8836f2f742f180c1083e105c5f68be5040606bc0db8bd717b6087c34941ed8a1a14e20c8c5b504e504f61be8f1e825b063c7a0401981b2388a002cb1700420b145f1812d17a603cc07a800507f2102c204840317da2fa45f284c524920f0a002c13d17d206441628be3000a2f449208bd9027a2fa400c81ed031a2f54057862516622fb43328be70d060bb45ee41ed83da126424b8bec83db00145e8924117b207f415d8bdf058a2f8c0e981ed1cf248e20f6d24117b200145e8805504f6007c65081ed17b6069c1208bd71e72092c7058bdc83fb0b145f1924117b204f45f481ff17da126421081d304f649045ec85c703f907fe9208bd9027a2fa41628be3000a2f4402a827b0032151c24b8e2103fa1b543428e7903fe2f7400681a71cbe0d545eb8be706f6373c5984497858a2f8c9208bd90a8e16fc09e8be9025a2f4c010807f01021f7c5ed8be5083213141e185a50abd101e20c91f48323006405992250162104c5f3413d803e04f41008bd8827b06445ee840703222f740028bd105d204f20c8c00517a206541628be300aa09ec00980c1092e2cc40c88bed0932197c36d8e6100e9126600f807f01022f6c1a68be4832303040028bd1032a0b145f1848504f6151c73c8190892f03040028bd1032a0b145f1848504f608440e98190869b168c12441919dc61ecc1ac412d869a04b45f6800517a200649239215025a2fb40028bd1032201f41628be300aa09ec1fc841b0842105432f8be517d22f9c36d8498869b04b45f6800517a2064403e82c517c6015413d8bdd0182125c32f86db069a106c210841517ca2fa45f3849985f6121491f8352869b2f74060800517a2064413d807d00aa125c32f872124822f641a682bb17be04b45f6862517d20b145f1800517a212140968bed0322008458b84ed09d612b42578be507860eec2cd82eb17aa188c27d83d317cd125e0968bed058a2f8c204914e869b0b145f1800517a2006424b8bdd018204b45f6800517a2064403e82c517c609ec06e921b0cc504b61628be324822f642a3800517a20d34060812d246e2f721a6c2c517c6102c9208bd90a8e00145e8819100fa015413d865d0cbe384436d84990aa62f7473c834d001a04ac1ac4553800a2f449208bd9246e12661628be30816) (ReplayFast.packedGroup 6 0x412631488eaa08b18a4820c62b11d540c62fd85fd1f82156a760c04d1d813fb67f185ac9c1318b44304c7798ee38245e14feb8c5a289a7f4c297052a256a7f2c5cf1e551f962db833709b21f927efcdf30386340a7ecc32d2405310e0d78202987f1d7416141af8a2206bc29a4c3187921d2a004c00904d530264a29040980330fc604816902c6300234dc69b230907460e89127188629842c388f283a330c453581d111fd30c66188c430af222f27eac3cd006a0dcc17a81ff23d20c7a7d1c4c108320c2a096c4fb02593dfe3158af6881733bc60d816519a50d5e20583569edf231454a8579151520f61fd83c9085a20f40454ea19ee21cbc3b28cc39f5e186265ecd9b08fd2ffe2ff845f88c2117c0124037996e33045ff8c7d186e330c01b8cbe97f717e475047a597f21e945fd83cd1979351e20085dd08652d166a38b450a713da618a90c29caf0e2c78747e388361f8a723cdbf1cae3afa3b1c07d0ec504b61fd80c3025a391a71bce370c313d060788f3f90e218ac43c4f39810a2ffa67fccff000936ee6dd8f2f856a0a6c0974dbb857236ec7974f358a262c7a6ddcdbb08413cbe6378cad026a33c2710c1810312135c0af407f80fe09d47104f2381b21102729c4031ca6017a718ce3104653aa62dc8ea906923e52784c3192062171a605c5fb0ab1164e225814f0b251f7e0e585790fbd15962b2850518153bde20d83bc9ddf08fc0e04de59bca186a771c19d05aa3b8a775c19d0ce93b8e07e8e2d21b24192770c2fd1cf20da276cc5cf1da13b1e20d83ba9d533aa4299411f8042005c08f4ea99de2077c29d4de5858e26366f28df2902f205c07f80fd13193a8607b87ce9d3b286c2b48a168f83313c3e08c8689db0a542764e959d2a3a4a74cc309105d3a567d984c89d2711646aa8ec50bfd3a467d184931d963c42743c45909e247ec3c88da51d96126c7d185cf204d396e2fb8e5a9cf313d47944e778c5618a45654e6181de04c272dc5fd244d393e2e78d7a9c97055c26740f381e60572711c62d15290fe6271842907f13846215842714ed2e7e2898b9e9c1710249114e0986f2482a6fec3b11db11e6630487989bef01fc8de4d078afa46c20d6c4010359341600f8d068f070844682440388061e0a650c38f194137261e3921e981f0e146074dc581b22f526dfc3fd1d3136ce2dd81f08aab155490e4daf89b2442a663c029198d36962698eee8b0305e42c04d25872e469268ec17102b1342e2d88e9c80b7016c8d64d098aee446a683c0131b8934161408f3e845308a489e4cb385fa0c1c23f4ca18822399a61ac0491bed30661278fec9823011c17f83db0685303e01682251b6d30162628dbe97db168c6e8467b89d21c5c33d49ab8a0a40a42b090150b8d267e4cf862d13552fae0d082f097d318446924be79fb638145994be58d320962148c2910ea92f8e14b8dec97c316ec75a4bdf81f243aa5eec50b1dfd2f6e2dd86228a9314142a44bd988a6417c7404bd78a523dec5ba4bd5882a11025e9c0b117a313cc7514ba3838e07244d24b9f8b9e3b442d785b51b49240e077829c8f1b11ec3c647878f0e240c5fa4925924a18b44934b9383ea2e4609582c2970f04ac0a24b778ada435a5bac295054d2cee8248fd29663072c8248f0a962f33a464d813b17311c4e31689248b270e7c389859283db16c40f645518aa216a252fc2970ea9261e27884591ded23de1fe842e91df073c39586a923e614a210bc05500a60522104c2170411237e2498f1a91bb43fc520831514dd204618c87df852a44c23edc5d50c4d1ee619691b68ac7158c6fe47b380c23f923d5cbbb07922ee23d2cbf919651e36025901d06891e1e04189031916094c652474f9d620d9a3a4c015003e046238fc97512da0c644b746e5856208f236fc81101fe03f44c34691820a3fda202c4050d2104a600d83fd02511b6e0c2804303051a960408b3a8d4734948f885488d4316547aa82e28d3b16d473f46979de207740fe415981ce05622c0c0c9013b010c04e414581fa0b2c0a290d91eed15ee042823703ea3042145c621051608b678482b6844344e483c8a78842b08542b0856b1169085e11682170441085645b857711dd02be0578581042a15ec2b78b06842b160434b8b0c841308b4110821504122e5234bc51f0b0244a2349c02304811a2600f801303cd1a1677885368cc7198c3428b750d1213ec5c846899a0a08645c9468596ee08941068b9f09f62e72331c66319ca347427d8d1a8cc7198c342820b19da13ec6a04685970613ec5e646639fbe34f232ec3190f49196e8ac82b68bb73dbc29b45c78632149a2d2c33903ed0cd628583348aa7144c00a82010abd154611a82e289db072c7c844eb86c23f6a25ec5bb04e5126607f81031019125e24b80ff0206205224bc83f01fa262a126c419016103c60788c1b181e093460c447d90c203f44d64421884230d4656814316cd10862108b55027e31ba210c139026e2eca206c51921710fe61cf8eeb1ed10d5606c8db4861304146f2846c85170ca419e847d22a909ee14d81091e0507f62dc853883f30e4c6a941d38026042484b41b983b6045415b41b7804a366c1928d52834f16ec7bf418b8b82142434b40f181e235141288d0e81e3094c1278d088183030c75440af94be3cd46028a6a801306447f440058012)) (q (ReplayFast.packedGroup 6 0x139431682dd058e295438f89870cf122c653482370c360b1c16e88bb12f22e8c7f78ee9148e05346aa471f85ba1c7a3f7c5050c1e4462350c50721dd13f611b86a08613425c028830909e21292184ca5300a2129445788b1061230bc3168a348613294c30d8a53094a13f42728051058e0b7445783088e3f1c7c4dc430986320c243f78e9912f11fbe18c87df10550c2643f83090fdd22c622c86270c023a52457c4590c4e135c89f81bf1cfe04bc2cd9027093518fe3168a448b9b3c1c89244e5863627ea25ac5bb1cfd0a9e2848f80837b144c8ca4051a12e294c02881bc84ab137427241bd94a227ec3e185cd12f1014625a805114a609541d0863f037a25c449182950206073c15386ad0e5e1a647e98a4d1162402c7859091149e140c11a88ad8b66475a0deca53037a186a415c62d12e519d608182cb131906f60288a53096a09541d0863f058e0794415811b089e19d40a7862d12e640dc24c871f167630e40de8a5690570b1c26e84e50cea18b438fc9731166296434dc57923a919e64b98fef148919d673789568c7f25d452545a7829e3dd477d8d608b2b18b44dc425593ea244c3e189650b4e27e42d985a713f2040c30d81cf058e16541548b3b1146140c35689f7050a1a642e78255046a16a22d3c5070206186c2cac2c71662228a25aca5300a20c6c1d08a490c023314316897323d63792227c62d10550e863e18a52863718b44f9419b83363dc211cc6071989066e34d87328333003c8dc405180a228d43168a2e82db112407f90d10636053c2838df30cea1bf437b87010336066439787451bd21a7c33c8529097212d40b681c90742138422782390b29151600780b123562faa13ec0f9221d014675d84fd00a2425c1cf83190892049c37e86f70e8a37a489590bb0965014602880f594d218b452c40af873e0c6431f90bb1e19014602880af037a03d45168a29146228cc22488ac81eb09f402880af037a299c75d84fd0632014405781bd1c1a053422481270dee37a425a84e10c4e174c0af802101ea0da424d84a489fb29843168a5484fb014405781bd124227b20dec6012386144c5c08f250bfd02be02880af0b9e144c3138b8102be3c9401085ff09fa18742d340af94c6290c05781bd04fa0c645288a650a4f43e40f9427d8e3e0c6429390f91471014602885f90a8a09f42e78b9f0ab109f6028827d088a22bc5188a33115b22b430d82dd136a37c44b648af80a209f422288b7147a28fc457861b05ba26dc6f8896e916f014413e8921088a27f418c88b714ca119c37e872f03e6159c45d48b786322484233861b0dfa0b1c16e872f0a4e22dc3ef8976924327d44f889ee84fb09f436cd1d10b9636ac5cf427d94c609f4521454586163e8c751427d80a202bc36c8445037a0c6413e8a6b14ca182428291ed052e26f2028c0510c42294c2a285131db236ac490454594a6151451689ed1452186c16e85cd12d91516529854513de299e5208a3d147e22bc30d82c705ba26dc4b78297199115165338319163615145284b1b9492299c18c8d8093e30c644f889fb13ee43e42934a6794a627d44fec9fd1495294e13e82e198ee29aa13ec62d0c522972028c05105c209f2490c6010b9e3f042af454594ca049c37e872f03e6159c72342e1a1120eec18686010f862ce213eca6300a236ac8e880511b56294c521827d015e0cfc224854513f629ac5328a6111ba18242828cdb1a920b848f64545889209f4057833f037a0c6466d8d7d1a921b6417085450e3f18a45334545965614148f685450c46166c6c4427d8b3a290c057833f037a0c6458d405180a20e7413e869d165a28b44f68a35145224845188a330ac214146c087c30e3e073c0818bd6965b1a745968ebb94a229263168a48965b0e745968ebb212f29043168a3a9d770c646c089271d7629926f7c5c7052e37ba75dc1270dfa1cbc78088ba9b03049c37e872f0a4e2cbe3168a56965b27d451e89fd8f8625d64ba85cd8206379213ec05114c60e7419f827d14a50e7628985cf0b5d09f605781bd1486163c22483191a9217cc66d8d81073a1b6417086250b5e3624281851904fa47b48578d7d0a8a173475d46d993fa18ac4f945cd8db2173258dcb2b0c450146028861d0b6a3f8a531ca370c5228d2529ca51147318a452945f39b0e36042578cda837b298c3148a6080a30cfc2f9824100a206f431285cf247a180451c45f38d3a0cfc31185f30b4e18942e78a39815e2cb458d8b2f165612bc5259117147141360518f93008611fa266c00f08be13340124e73801e39ca7c6c4d51ce1391e10a88ba8b2b189c2df82e30bda1652617c4d5145d309e2428e46967f003c087915e8f571eac59f47c7859e2fa23dec1dd0b723e323d4c3c7079a309a3d3cde90fc11e6e2238a5e8f13425c15b448782261f9c2fe8d5284b3084465140ab81fe30ba007c00f207e1ea2032c505217901860428258801f003c3d4405d82560a4c243400f8c361e2416e80ab00c20174032800f09c2128424d904d0f4e1e6c22c90b50f791e2625180ab0f1218b43e34df18ace37c286bc1131aa53c162698f04972f2e5c6728b83041633b2861c4ad0775387670e82c2a12f17f423f50798b723ad225ec0990979413e0898d530bfa0ad2293c5050ac2149a6cfc4531b3d31de3158a5a96d331dc5e58b691b15) (ReplayFast.packedGroup 6 0x92515c5d5016126d60e18e2692db18a47bf492988b628ba415c235038617468028e8a882f17447e484171da10c261848ed08d870a5c11b805c8b33138c6f343a19e92091a18dc2370b3101761cf844b029e1b0c25c40518b2a0144529805d063620bc52d83a112f2113c24f8a46889f06745c3431b80a2294c24f83a10b2a113c18d82cb10550c6e18d862d12e629147bc875d17c5113e02e844e924b053c38345958b2a26f245cc1f519a23b2c65148b58e521cfc87248b388a228ba451c2ab0d8d1aee23f878908ae11540ed81d50049166e2788e90827304fc09c8b56880f06241aac0471e31023e27a80b080bb023c02884db00ba12d4302849f0b36044c088847b08e639ec4928a59116606140a688a3080e0fbc1aa8fc118ba1aea451c051011e127c52c84db116606142cd811300ba18140888473021609544948a4b02be02b41d88a63004a1f3c6ff8a4e8d7722d443f88a3112a073c16586ba916701440478a5909b6017425a80911f0e22e4028808f1f6a0174048859b09b612d43028111022611cc73d892504aa014430280b10c4a3f0420e855d116522e6028859b08e6136c02e8605011e3ed40488113096a044473d892504aa189c05885d501f6186c459c2c705d2140445a887f1176228c10a88b9052a43823d5c41507dd166e02e805109b618143118a5907e6060c04b83eb07be003c23f801f074f2e045254187895e394a0a9cc6d18e230ec63584af090a394a02ec051011e061c02e81110216136c24f86050c4611cc0a98185074e0bc40af859b080e189427985450b7a3f8c73985ae8b37189c4948a4b051a166c2de43a780a2136c02e8153030a10e40c3847302163ea41d3815f09e60ba406d80b0874f0e9c494415380a2061c239805d0222136c30286231f6a3c641788fc102a61404038c8bb0c5a22ca02eca6709c210e40478051093e061c1f880710b02068408980f908f60bac058908909e61e945158a2d136a25b42258613059601723d2c7a50f5604fc1e5c3cb16820f241e38c1c9683358c1e68c1e94cf023c02884db030e16040d0811102261814311862705da11cc53385bd1663174c0584a6780a2181434e922704d6370c0f447ab8f562d0c1e383cd16810f2e6108d71079635920c3c08f00a2136c0c3845308ae29640af818294b3023c3c8c2eb0c35061e26d86050c46354c0c38189008e0d0c78c830105e20b7490241879aa632bc26d860503421e440c3892902be13cc05849298c0a189c05890890ba617545258ddf1bd51e460d08623008e1db41a1830105d60ae4902408f80a2023c598847317ae014426d8791030a023c59881130216044430286230b662f6c73d84a902be13c40df91fb09de091452c83d5016200946ff81d114ce0b14078892894cf036c174820916351e46028808f16623b0c25487910c0a136c0d08bd70c4616cc23d8a6709ea39d472083ee925324a4314892697af01440478b3108e602440ba84a914ce13d44914a679c66299a598c4db0c0a188c2d98b311aa612a41f583d9030e06240df81a102be3c942ff8ddf17a702c45e8c4f50fb52cc626d86050c46114c22b8b2d07d61e8a596c15f030d023e02884db0c0a188c04785bd165a042c2548b3104ce057c0c281a1167702c459cc4f51d452cc622881110226042c3028175013e39cc3c880ad0bfe3f8c71992051af6393c31291e0965b12a426d86050c4611446a98e1f216609a60af8267837e166c8fd408f80a209a413384db0c0a188c2da808f08a612a427881bf23f6296477b408f80a209a4239808e96570b7c178408f84d2023c25480510216136c595815f03092cae0d08e3314ce13d4175854494cf126c73c80b0811f09a404784a91c6645bc0584a4b9b4a057a134c05109b6181431185b504d2014426d8a4b14ce11fa525c05109b6292c0c38caf02bd292e13380510c0a0254530426780a2136c30286230b6a099c089826989b612a40df91fb08363f0a133c0510226136c133818702be3c945258f9a84cf014408984db0c0a188c7da809504d2099c15b84870bfa1ecc81880fb0a022c6e45d86291179299e22884a894c7189c7728da494c32d841a14a598c0a481475884a91c66126a52ac2ab1d81293e2ad9075149b48143a74a4b8226136c3028cc503b60754864800e948707d46324a3f888e1fba3a4c749056d003e0078cbc947b003c5ff445f801e117a51cc00f17f528d60078c349467003c7544a31801e2f4a342c00f0d09196e007865a8d2f003c34b424d801e09323e7c00f0f9d28be00791108517003c1454a29801e386a363c00f0d8d0be600782f88033003c00c41b7801e06da4fec00f1de127e600791aa93ef003c8cf49f5801e47124f8c00f22c127be007917293db003c8b549b9801e45624dbc00f22ad25d60079154886b003c21a47d1801e1f4219dc00f067525c60078f9492cb003c79d4957801e3b7a491c00f1db5199600786649243003c72f4913801e36a2058c00f016100960078024916f003c6cd48b1801e3672457c7410e6d1c7e796846a8cf316ec7a644438ace3e0a1dac4f1115d0c266e0855e80a3425c028830909aa294c27284b50cf2298449388b1076a261c2d98bd11db2291c0f8844314ca111c4bc83110a0a183c8ad467994a619e430d44438b660ed426a907b088519e652980510612))) (q (q (ReplayFast.packedGroup 6 0x4ac4e54fb9918a0e7c4714f958ad623e27c0cf8f01fe410a7bcc62d15993d3e09589e09e93109454a4f239e46403417842a7852e0a9a79dc5c10d453cb63e18f2796263c963168b029acb371c8064cb19aea2ecc1c18d64995332c465685dd19513c4607f85618ac23c262828f0888af3c443e943a788ae0e9a788c33709b216dc8bf9025008a003c8ff809b015a03341e1862e9e1b2fac7824899838e2262781c5eb08d508b66f9812701f20c4411642918c321d84283829121d139ee28484491cf53bfe2dc91369df70b442e64ef79e262b1a4bad17f0f120cf44ba465b83aa196a778c50723d93bb619b8f048677358c489833a9dd316e47a64ee583ba09ec78185fb053225c40fe4ee18b4a0ad234bc1dd06621a5a5b0cb6105693b7e0e5904a9db7142c7d54329a09e0ca44f64ed180ee3ed47d490da97270a5c5c94ec38222042c4fe49ef8f0a27bc0d3438780d20e1a760c377176927c62dc85350bf627c275dc0ff0206202a4f8d0b713e128ce13d8a3298eb3bfc63a87d28d2f3e6c34b81fd0bf606e26a3ce791e4d16962fe85a4818b03146a34c199dc244b24dbc0b5183101e61ff8078833f030c0cf433b9ac60cea23ac9b70ef903ae23a80ea9d570b2c7bc4d05804234126b1c50f1ac536be22a8dae8d471844351463380a618ca352c0590d492f663028bd882530dec09440c1831e030203cc18f00f1067e0c7819e9b1f16c48ae49ed93da043a13fc4d504fe12aa6c3cd871b1e0ddc5e64a678bfa0ab45334c1d97fe0ef40908c1c868f012c1a34e1b8c0e06e486447d186660c847cd86071cbe25d423a87d09b47111c7c1404f812e013a5f5c32b09511f3e3e78bea98ef145485c4c2b83860ac4831852c97eb02441f94b618bfa299e6d785a4949f112c52f479785a63a822d2c299145a16944dc427f86c2116413f4617a1522a622c3d0350bfd15f61a59038814318a405044eb852e477a050c0a10af9047e31589de81430284275858706621df426d862b0c2e26848fe811f16c2427a3bec113090e354c0f08e1a89d713ac2be471f85a61df2275c5870c2a18ac30b8ebb2042277c38f89a10526411c0818f5d1cee0c442758e05213d1c7e30a85871d76404c3158a8316024084285860323960cd44a4835b143617fc11b8445060e336c855845d08b216fc4898ae3213e0adc6d1831101f21c7a183c023060e22c2050c5870142181c2be862b0f2e0cc463b81e103b222dc08f850b06b617fa3cbca450c56047c2be862b0142181c2c386150a16404c8e58335014640844a48a8301fe02146a480048efb0b6c44f4389825e00841de435b8c0e0d6a19ac1e106690d6e818835b137102863148eab0b0e02842be83890efa0cc424e84d9202616dc533862e8efb1df475d411f823e2bf23bec5870afa0e241988c2b213e070c3158617148a277c5808a831292412c04286ad0d32095c11b8a1a87133aac1c4857d0c061854285862b0c2e408452289df020a1e5c14986af1eba1bfc1888f131be63e7473b8ae30c423a4a13fc4f10efa3c4208fc57111d502862c38435215a18a4522827f0142047c2c3862b150625244ef8b01010a091450d8237093a39dc09580fd17ea0fc40024a458c52291208fc587086a18a413f80a10c2a18ac30b90211292277c4d08a8310a602143cb81050d5e001433b86ff023e3bb46f984691e2640ac0a68ae3088a3d3c73b427f8b0e293c2dc834904fe0e2275dca590ae24102755c62b134115f67bf857d208115a61b085688b07104c8cd45698efa481a1c4c5690b0615c452c427f8c06142c1c485570bee3f6c458827e9d530a4c720460b8c1618344e94ea386923a6610084ea9d2f0a4c4d84a6787ee1eec5334c0b8bfa3f0460545f78bee40c274ac12b15913a4607e816a91830e2c24d47f78fee21d404288c09cf70e7c18d49d18c12274273acec502420ad2737c113209e0ad472fc333064226e2729c459227e4142087c2b30572043c4dc4b3f967e26e415a4e4f809200925fbc2b3056a1a245fb474985321d22725c62b1039391e1af84f686370a5c18d49d18c1618344e84afb8c562bea428c62b10a130ee61d826c9c8304147ae4e1f819209ba70dc1d9116d37c62dd8eb69bd7142c52d48b386520a64516443b8c0a22ca143c28708762edc1bf8bc097632ec45d9837d1ad536a62db81f09b3b11744894b618386277c4a48b011436412c11b901686832d841a04d9b82360012635c6030a5e31aa6c0d2211d56189a6b1c3272405355600e8e8f0ba60eea6a4d14d0231340e02280490311336e30a84a6997b142c7ed82fd20e9296e19b92028b0f18a43158a5b0b0e23aa2c5cd030b15239e11e91870a6d03ae07591868ad341042b4862b11cd31de29b85db18eb143c2888a2c8adf15bc30a8c75117615c453247159e8a1c5421f47f38c561fca636ce970a6931ae23885fe8adf18ac2b74c3ba06609ba61cc33d13f930be2fd8c2e986b088c8bc853a985f42fc29a456f8b0e15bc4734acf8046005c0f34ab1959e3c4c5584c1f88a2126a60ec01108322ffe22984d317f7392c07384ce97d722dc2ff4bd7a2a63b2c9034b878c5630225c0c1a103052d0e30284530bfd2d067dc839894cf38541cc4a2d822a28b2531c55d0ab210748d34a598c562bf2527c96d0aeb15f42ba9040948b18ac4294a2d821a) (ReplayFast.packedGroup 6 0x50c15c82b50536101c0fd8269051a076c4dc8363016107ee004814305720ad414d8407027e181c517823904ca07ea0a1c00919620454086814313fa0aec15788b30bb50aee13b82b2828700247dd8439196207440a18299055e0144516820907b20bf48758baf1a7a2f2c6c2849521b20aec44b4143827e045408681390012181c159814304d207547588fce84d341fc5678368828713d45174139801232c40a182b9056a0a6c2fb8407056a10e40e88051036e2ebc24a81390355050e6588115021a050c157843a8287002465882b305320f0451640db8ade036a09fc4ab00123f6c21c8009196204fc15c82b5053209a40ee81d103b601446de83c11e8e089c8758dbb1796050c63d426980120ad414d82b9207a09a42038acf06d208e2203c913231a18848bf426980120ad414d82b9196210e42fb8365036e244c78281d100a2381424a8dab175e089c0d587a521d642f209fc269055e0a640868439001232c451683c1040608241ec82fd0bb607440288baf21d62f2c24a813f03550f66086847b0bb628ba1e0c3650bed09a60048607056609a40ee81d5145a11ec7588a2e84d30024159810d1962114430390428473442451741b7a06a1eca051ce331e5d002600480a31736028c00484dd05ba32c430383c1095638fc36384511de608e434481b722c609a41f583d90f0109a605187d70013028c004840704d211d42988eb48d4b07744f8440785ba028c004877d0955002600482ef0146181c1e090e9067e188c089840680131e840048cb10d4a002405182dd08ea12aa3d0c0a300121df4134c2dd0955002605182dd0c0e0f046578e83087209a409788a300111e066d28b2c8013014419f8113056e43fc7f080090bee02543d9426984d2028c1e0833f0b7a3ad2134c0a307820cfc13487238b6a3ad2134c0a3078243a419f8caf1962044c88490b3056e09a45968267237509a62fd833f08a232bc3038c1104d23fb21e0c0a305ba32c4255845121ad0efe1df802107811b1e71f84ab14ce0ada145c28b095513d623d91a8858313d416040a385d2028a352c2ab0a5e09da0dacfb911f9028e051897505620b7465881b50f1e12aa351c4af178d19e667e837b19f513d60f387c085832dac3d08b5683cf05047ee41b592ea028c15882ab05ba32c430387a3095611dc02684510cf206d40f342778c0e17fc85c8d9c835743645b540db9f2a23fa05bc5131251028e16e84ab05d625d43638cb10556114430390e512ea1b1c0ee81e1014610e406d8e1b19620aac76d8f4708a20ac416e82c71e0a11fc310918d0a66244c1e085031ba203746a380b102b60a1c27a8b1b0c4e1c9439185bf016e06ac05087810f6e1c943918169106215cc42e41ab83562c6c3db87250e4605a441688190d46208a0d5cd870582300c3db87250e4600c40c78141175a2f0c5d38ba1178e09dc0d586a498071fcc3c046c792ea0aac3038c03195e3a0c3634c0392ea0aac6588f411f5522f677080508f0322f43fd82c185821e041bb8c03000a312c0b28c3c9c370b7470d84aa9253402449480249c3725d41558cb10c0e114470d850d0bfd312e62483771895386e4ba8cb1055611441588e6720ce076c70d8e731e0a28bc24a815b01ed419e8848f419a8e28ba733ccb112ea0aac22886070bfd28be21c906692eb0b744ba8a2f18ea12aa517ca2f056e0b744ba8a6709552c7e1f68f0f050d0d160108344945f28bc16e8e3e945f0b74255897509b204547cd8cb108a20ab416e860703a23adc517867901f6014458f85b3048a14040e08e671dc3351c1434e6787ce3d0258fc60708a204547cd82ad145e03ec2808a2d1dc20f9c758828692eb0b7458f82b705360a64255828b00a225d46e3812f1cce080487fc1d10a0243e68758bcb18f604dc660497585ba2c7c25590f905170a2c4ba50f9963e0adc14c82010a020b7458f82b700a20a6c097843903a243ac877cbcb19fa04ec66050eba1d6109421588c2a1d723ac21388be963f0b742558f9b196238fc15686070bb610e402882871a8e2c7a0f5ccf703d62efa770c2dd04823d0252ec1131dc128de5358a3708522972874c4db09ba0cfa7e9cfd31141321e0958786986f30dc5b58ca30282084464382ef1955439629785fea1b70ce421c45db8bb6045434250d999820e0465b4897913a0c5444b50d1a06a0bfc6de50c993c242fe31689eaa0f741ec5cc50bd857634f2131c2631c491e963d28896a16f16f47a650af9286244448f894b127a249440350ab85e2160472d826aa12f18a438f4fdb9b8e0bc26dec9b91fb51f3e08682af0f9d2fce26c83f4820336f408080b5184109466448c9704a22fca6b7d0970a82150c6b750979a5214fc6995091882a157283dcd2906f634b2833c28700a1418e0258d48a0a3012c1a243b7876e1342821c0491b8617fc51a850f03cd4106314862b1601161e30380f9055a161a81cc8ff206f18b44764b6992aa18b44a54287850e2da281ac04b009a0ae2658c7c309512ed62de906707dd2ebe6588bb5070a0dfc5d74bb5976a0e046b3503388f63b861928ee0a0633ea411182b8a0570cdc21c50258b6e3ada805c3e31d6d3e1e0568dc71f0d3eee702820105663eec15c4bb197622ed46ba837b1ad940162fd85150a2e3f6e51682b49fa704ac46b4fc995a604ac4f24fc39536)) (q (ReplayFast.packedGroup 6 0xb1c5da41d583aa081c6518c171a6e34ec6138d40976b46cc5da4c6385de081428045618392343a1f6c1c907da20c221dc91112a2247c52f873716ed101e2b0843b20b211a437e872f0fde3e2c1f6cf0118490a2e15a91cf048e46cc16380f902b20fb466187610df2318c314828b080e07246f9893498c718a42038df311991fbe42c8ae914423f243f74c539fa6231443c8f390ff5091e12384a6989718b457f4247856a0ac40048f9b022a409419889fd03da091c7968b430d87206436185090b8230b657a862d10aa2b3450e859315c9091e8e782b107e20b1c8228bf3183a008c101824704a318a43158e771292277c57e812b03ea09424d5c8cf11fe231447c88f51356235a60dc62b11ca22fc46491010b992ffe2828598856b0ad415b8bff094d062e316818b1295304651b862d08b5301e4e880a10c321d8437c9021148a3e3c73b4c0383b2181c2868a3c97ff0024782833117b12fee4308bef8c5a215257ace2315092b16587856711f90ad615a84a692eb342c0504801944e2bc4430845b0fdf053c63e459f9412272c55c8a9b0fde2ad21f6c9d10c3218a41f6876112ea167c37c840701fe053c5378801126902ae55288e313b62bb4562884d03ea04ac055440795862a8c7c7884a878329f45638af515be28545f7884e856b0ad415b81c3058e101c8d983c0880f04cc15b815b03b2078445b80f7080d249647188d711421fec49288aa831723b457f8a1d050a062a5f9c9d1014218643b0870f0c5218ac52290411cee2a0c5718a1b17df053c7ab43c187822ed64e886290c321d84315872b11d62bdc57e8f0112912d860ec81e12102003a5afcaaf06322a1259bcabf03f60a5c30990fc96373c143e884a894bb181c2298f0d20d228b251fc9e302562b4251bcf4f159928d657f8a3f159928be42e8ad715da1f8457f46c39446217456b8aed13ce2a3c361895083f707ec54a47ef852e1fba27ac4f5161527c679b85ac93df30747de8bfe92eb212c41f8833218e215a459d0271ca5117622e8de2912f0c643088505228920c62958f310a0a2c3a411c505088e3e123bdc77b18c520665898a9513d62b744aa886115e21b0c5134801810a301a3fbcaf916062abc8478f828f8316740e04561925a254449b8561129d1ece57c8ae915a61c1c4f247a586663c12016c92d100e25447888936803700b400d47a3827630b23d0ccff18a51e5e25d862687670ecc5164789951a2b548148ab68f0f13dc6d344639ce61e1c2ff802308c51e1e73980251f7a09042d6478188920c648f7477588a6134c0898bfa8b37134c24e859a8d8f16cc75b469388922d7a2edce5f0f1116be3c38137166d167e41280ff140d164626c8e708a333b3473e801089eb288411b894e8577146434982ba84e309c4136445f9b2e28da22dc9eb02562b7219dc9b90d260cea21dc841141224dc5388aa51f8602140a78bee87db18a41f68ab7153227245598a071546141478a8297223d0fb689184690dfa1bfc397876719860fb416989e287db14b478a831915190eae058858307560fba1dbc0b11cea13cc1db43d98c52410431589df0f2e2bda1e0c0db06cb18b45668a1d13c22be45728aff052e0d921d9c3b917fd0d9622587ee86c7181c27891fb08be481c1dc859f137217fa19dc5fb057626e2192cabf15e241bc586430f9b5e397c7a2839885770ecc752428b956637cc5734269952a2c345888f09157d07ee18c8abe82a3218455f8af1144e3bac582410f8c5a2b9206dc86115ba27ac5138b05124a2bc2051c5fb0ba6189c20c85ae804f10643134009821e00241118fa900ee181c7da80d1056e17f401b82dd0516009a01bc26b04e616d4913402785ba00241118fa900a2074403b82b71f6a034406780750026388476285fb0bfa04bc00a8201004e005c06980ad22f232c412080f1006e0da4255849b14ce3c143128d7b0786036c09c80a303f6102c6698d45183635640a88d5e806f07442ac85cb0c4a492c01b8f3f027207540fdc1fb040e339409a8c5a83f733b409a8c6483ab102c6778d5d09f6200209ccd5b1a7a081c68d410fa0620022051ccb706e632ea004c00903f61ef4004861b001204e40fd810f04d2028c15d410f821e07540ed8b3e8147002409c80a300a207ec65880230042005c1878f9713de27dc3ba8248861f116c0e88607087212ac08982b5078203ec11390f885770024178426983f604e400484ab22a2099475a41fb8272002413482b5022607ea134c00903f60a6414d8139001232c426d8113209e434452e90b3037e057a11ccaa7062629f20fdc61b095506de18a831714d9050e2da90aa8273002430d8138827f13645ed4139895604e40048cb1027e050c787823903f60ad40db863083f732c40a18f0f022a043419d81fb06d23f3c0ea8f8683f713641928acf06c607ec7648093088108e626c8cb105720acc63a8115036e16941b18f2303f70fb41f785bb0b662ed4712414386ca40142d28faa827f04e40048b610272043419d8009027204fc02882af021a32c43038143025e40cc22890430bfe28d460f85bb061a36d40498bf2828740cc143413f9962114400482b9056631d47cd8051022a17ec14c802520660a1c18783ab1e4504e6004861b0271036e21c90eb01b630a46a88d911b2a16443fb4139895604fc0048cb10272) (ReplayFast.packedGroup 6 0x7547d689d1061e25b48228205026618ac1d5862915f90eae05082d10c321d9439c87610a0a07d452f87991946120c73b430f82660814050830e86cb229c31688a8861f18ac41c830f114d0ae647c88d7119e208c462427d8c56271a079c8a71df627fa032c36505720704016827d01e606e48648db3052e40841b783ab16222b740fd8064875718b457a8aff10462b321b7d11515f10d961d982b99f5a0eac19d89d1005a03cc13e81b9236640846d986190ec21be4314896d1e0e1e2453985050f3509f6079802d03720dbc12883b30816415c21b82c717f643240e0829706ca2c1457f8a350a0a070c31a827d057110de5fd84370d6a1cdc86481c12366429c21d836586ca18b456e43658382429c0a784e31bce4264282852306ca2c4221dc29711da2bfc56681f50a0a152c16184851bcd10de0e0870f145e141452f89d513b61f844f0440b8382415c55c8aaf1082272c54d8bff15490ece7f58a1c86df00b407981b923660cec4b6909706dd0eae168904486df274430c876120420dbc42885050756297c72543ab8892111c421436f93a218643b0870f0c52448c1b78a5f13be27643f089d286df141452c433b8c5218ac50d428b8c3218a43b08a071e0e28020dcc1dd1c2d03ce01685b50c0e07540dc85fd01f646ec8d9828b03720a6c01681310c0e17f407d81d50b6a46ec8d980f30c56412441c90a3061e0cec0a787d90f5a211219dccd118fa07d474a430f942e282c16dc1f50f5906e601685b5237600b40ea81b9040a46cc145c0db048e18b414542b58e1242a2145cae511da21544f08aff146e053c45c42478c5a28720dcc02d03aa181c2da82470c4646cc7d68df10c56428c13189d1037218643b0875f0e561af4359828b052e0ad43ec8b9110890ad60a7862905ce2bf411a8f15038609c2145d007038611e415b4247805a25b40eac697196107060e089d50c1e279a0e0c6110c262b5a051ca2303ea26ca016c1c1005a028c25385a514ce37f412340a38c0e1644253402d805a129a04dc937125a24444a8893d12a60c64308856700b7111c778402d805a0cec04d836e805b075436181d50012026c30381c10bfa03ec14c82410146016c4d5802d05b5016e0e082990482028c04d81d50012181c2fe80fb051602c438a805b055e0ad481c428b8382075406d809b04a2002472f82990482028c8d985fb0bfa181c15682ab08fe188420390af1fda0a140e487bb0776343c14780d1061d075604d81d506760dbc84b80a113a2306c30c87610ebe1cac37c86b30516102c3158aa701fe213a1b7c5bd23750cee004809b0382129c159c29917b2134c1d985da83ab0acc0ea82479f0e1e1a0eac2b30142026c4e882c703aa18643b0875f0e1e1acc14582468567070414c82410146026c00486070bfa03ec82282b305b71c54058805b055e0ad610480d1041d0ace04d8bb482bb24444a88611087502ae2b380ae805b46cc14d815d055a0aac09880ab0fde20048d982b3056a072401642b59b42167c64a90c719d50ace46288f9119e3c443fd405b853617f430382b914aa2b3c02d8eb28137070414d8299001225c415981e112260ad46d4833b0f0e02b404d83aa856b0b6c15a82b303820abc14d8009053225c42538f050d850b6e0e0800905360a644b882b3055e0ad416d9097180d0b6e782859c856b070414d8009053225c468542b383820a6c004829912e217ec29b42a79dda115a131c2db221907060e0836f17ee098c1b782b503820acc0e180f91b5210dc15390211e4e41640c5846915e22c145138add10c21e9c37b42a793a218ac314904120423eb43d98a1b15fa448c15344379b520acc02486070a1a4534231426386de07045fb836f03820ad415982630092070c70284370f821ea46e8903915ea3c9c0c58955144e2c444f5857b10c11f0626f8f4d0b621b0e40c86c31e4910de1b782b503820acc02480f9086e1ea44e89097014218643b086f90f6739dc78990208f53300c159443786de137c7a685b10b390dbe0e082b300120ad47c387b30f8240941958acf0f520dbc21b83988f830ad40e082b30f663e1c00487150f822b3c1b78b408f83070415a82b3021a012430381d9116e410a3d9c6b923f11ea67c380b08b3b411416d8bf28ac316c462144638b6e181c23144f596122b4c4f284f503ea04ac64b440b956218ac77b905a85170a2c31583c1928e24e44858b9312310a2e05086190ec21cac0e48f011ee22bea128c7b315d228840a78858848f18ac1e041d5814218643b087411e7e304c31588e9117e229c7b188d88383129c14582b5048e0ac40ea8dfd0c0e3e3409090d506de07c48d9820500120fc4163832b0eea28b41ea83df0732262412280f10382140c79f825112aa3cb448889511e76247a0eac4a702b246cc102800905620fc430381150b220cac17481d5215e20043f78407050a1582203c92511d907560ac91b307b241144b6850118ba04e40e48e150d7236e41c880ad09ee0752145c247056a0ac4102828b094e3e6c08a8775237616f41d98e730f810a2e15a91cf048e46cc1f880f902b2102c14589ab080e09a2205c2b502b2091c15891cf23660fc423d84791e9a16f45da8c53100242bc1428c170d72262469280f11ab6355c205859d0f5220d260bd1b318a6318c3f781c919ca325409d8b94976b))))) (q (q (q (ReplayFast.packedGroup 6 0x235c1fc88fc82a311d4194877d055631aa0a1cb051606252c1d888ec805b00b4004818b06c2050c809849d04fe05b48e880a1071205420b6c02d0012062c0a1849d04fe098c0a8901304a209a45e883c508b63cb40ec829103aa0ec449b89430f2a05b2148c7fb0762201a0eac1d5119d098e7d68143005a00240c5849d04fe183431586292042291413186190c760a6a128c02d0012062c0a1849d04fe0cec123815083b316ec058828d1e42024c71e82488373247448b891b122a1124148418b805a050c0a48009093a07648d987b90372070c0ee80a102a2062c79641d9805a00240a1849d029209440168205028605240ad8009093a07621a3c29717f905264c3814883b318a40ec42bb8a0e1a4a0ecc2bb06c60d1c5f781d503b207d41ad8cd0868f21044e588cf01b62a9215dca23115626cc4138a1d141207d40ce80ff059e34c46328ced05621ae4631425182a21c7c66187610df20944522829b8c563dd457142518c562ab20f0c449052e39520ecc3b713c107564768eeb11c506e60048143065a00b428681b903da0aec0f089b904ed050e004802d028607540ec8251068e054414d838987b209a42bc903684d309a442c434797a20d8422c84f1238615a41c4849a853700b40ad82510286076400481d506c2091c30391d10bee3cb463b829b068e2e2c15b429b85362134420848310b10a6e303862d0535116e00483610c0e144c2e7848b23850a6e1348aaf150a2b945af87f7029e03fc28985cf0aa6352461e426995f22ba47758ab484a3002401681d506c209448e880a084a3050c0ec86291f5e14520ecc115005907560a191b303b209440ea8abf10c203fc13441d5805a050c128820503b246cc81b83b3053613c48fd81490b7e0754625845b1042270c4f28f111395116e0fa861108b2126c1a5854d0e7618f43e3429b82b60d8c14d882113c2272c1dbceeb13b50d8e5768ab910ba3bac57f429b852e18440fa8cd106b6213442088590f0220d2128c1d9028646cc016860708a2166c07d815b04a22c4457889eb144e218447f80db83ea036a128c02d0b36056c0ec860708a203ec0a191b304a20ecc14d8c4b236607d46688bef06b7053c087425182b622ac3fd88c511da238c0ce8429029e332c1818cdc83b3050c01681150c523eb48d9860d0a290756765812f003e004c1b14143801200b40ea8e99040604540a181490492137c0ad8ee903b206d41288b1116262bc44aa89eb144e21840fa814f19990946128829b8c5a2782128c1b5042318b45818aff150a2b940edc39f087506d647c88a1115623f446788e3036a21e4308850908920c6a0ecc02d0012075474c81150286052426f8ee9023f18a408f860d0c564104810894915fa286c5718e7b150507560ec81150e91052622c84f123f6175c73c841b23a5050e00486070b6214347a684df08b217fc14c829b1d8a0d8c4b881e103d9045624e800881b7053c668402d876e050c06d8115005a181c8e58db308c640e40a48f2703aa2c344f58b3715b90756793836f0af2408431689e1159a2d7c14b861300b505265078a0914420f645128da31405050e1db811503aa00b420380db09a6181c00481431e9a2f6c0e1826503b640e4796851906de141c1d9825113d6218456e8b0508b60a5c30982cf033a08441ad89ef1e0a0c4429587290e621acc33482c304320522108c2cf1ee21ca439886b30cd20b0c0a48211195509460e185791ee218b439489e1159a1acc1678be281b700b408a83b701b60ecc82b91cb04a20c24793850709c22bc44f5886115ba2c14309859889c3415c1848f270a0e043c316885513c22b340a782970c2617c43628d6081b70edc0168115080e075428b82511be23cb406d810f17de141c3168c2d13c22b342df86130896189c2708de68a2f0edc1d94483815e20d21ecc8ab144e15e451043b7805a04548e5848307b236cc1db80a10c52182c28ac62b208a3eb48108af71df62a0a241c607005a04541ec84638b6a173c76c87970c450f66016811523960edc1ec86291efe182c7d680a1208a410481082d122460a421ecc115005a0c2628985b50b9e16a43e583090abe0d7c27b8626876f045401681d5080e118c0a18407038602841ec4143a376114c6f88607163627bc60e82ad02860a341db4463880e115e050896d0c52182c221862b20823eb473b876114362b8c2838a4e880f144c2da85cf0b521f2c2e54335866a0d6a15fc5fb1471045608a84a68567173c2898462822b0afc159802d0012115c08a825101b6101c8578f2d076315e40e482850336091a15fc02d0566002422b8115076216fc31384f71f0e0d7c1638fad0c1a0ec42df896d0142110c3b0875f0e561acc19d8297057e07bc2af85030bf6145c28a8529145a439a1d8cfad0c1a25b405084430ec21d0419d862b0c5241047b58948822b2f648dd8b1b0eea16f408a83b11372297222bc607066a0cc48d7909f0c422d840ec87ce856700b428985cf08ae002431382b309ee118e1af8419173e157a159c2b31685115e2d88ef9037a46bc6e04443a12e186221dcf99115e2dda016c02d094d0eae2848a5f0ec2330a032ca23141e28945108a091406111c221402d80ca00b40ea91b3040a04cc81c90c9075610de57f840b8c5a2c421d5c1f51822328a187c2031e8e4732032c02d00ca) (q (ReplayFast.packedGroup 6 0x1ca434f80a303f6159c51189e709d62542051c311023e028c084891113d208dc0cd90231aa22e9c3418d4a82130a5c0fa895123be2c3a04fc10701e602ac016804509ae3d340048267094e135c04f91b302263c1472f83950fce3d1c08f90c9021207d4205411f824a328a084caff146e43d2083c0f3015600b402284d700122284455887911f223d414b8611020e019c47e82b9046e044c78283112166397c0a687e705ce070c35f87271061041e05588c511da03cc016804509ae3d340048267236623fc04f89ab1fa610a4089845303f23302079c02d008a135c7a681d901bb16c403384a6815702ac016804509ae3d3400491b30b7a099c4e880dd0c52145206ec9d109ae027c08984531cde3c1472f84430fce1d847a3872b185641143148b0713c628fc87a40ab805a076402284d71e9a16c4033833b0c521c7c31589d101422b2c4ef8aad15fa2c0422383aa80cf06fc27888b2808b03cc0168607008a13745cd8cc51ce2019c08f80ab20ae04241ec836f020e05b428390390af22c144f580dd15b9042682b836f07663c9c283903902123dcc1d881430e522bc44f58add0e0642a2084c9111296250c49e80dd852e02ba055cbd10162376c0d0809102be04241f9406781e600b43038045198a13747388b9b23660a2c1b783b300ce3c9c28390390156255457889eb1622074c7b940ab8a0e0ec44a1844902b9019e4678937157e0ec455e4045805a0114079818b0d4a019c13d80ab01ba0dbc0b681b5118a15e454a41b5820e112418c839f036a2c1423386fd0dee1ba46f483cf09f212ca0dac3190af223b484d874682db23f42bc8b12820f2bc42bc88e281bb233c8f18ab481571a9481080ab15e902be30982b481570dbc85380af20fa1fda033c02d01e601140c586a500ce46cc0da80ab01ba2a3c4e18a7b152a29c45498a870b82078206ec36f0156073406e80af1e4d03764e58abf1572076c55e4067849600240b08607053e119408984db093a3ad473786bb058e46cc1888e5f06660c840b687e70cb60dbc0e18f4704ca1dac01283950a5a1edc39280dd0e6600c434781070cc2193c0438067017208ca0c5c009038a00b402285b51d6a062c07991b3036a0ecc0dc8a8f138629ec5388a8b0a0a0a5c3088449059e17c431e8be8837303cc0168045031646cc85381b906de0c642938436837303cc01680450b6a3ad4557862d157d06d645088ab118a233c47188f503aa23e20c5d1cb0ac20772022c0f3005a01140dc818b036a21e449689371286254c4a784491f0615e44aa41b5831606e4016804501e606d20fdcac51615074e30882970892384a0e6cae913b62bb455282cf1e0e1ad45f441b5a07206d45898b0d03f6072419241b586de18b40a1418b81e62da4016800901e601140dc818b0c0e142c19a85ff060e27b411685bf036a2c4c55f8a95144e2bc411b839f0b2e1d0c25386fb0b0e07320dac00901e600b402281b90316142c1168607066a40640da85d5048a40dc14282470c5a2a145728b03073e08dc6a185df1e8a35320dac24516d2074c5898a95144e06d457841d38766429c3168a85160606d61cf82371a9d062e86481b516d20ecc853821116262afc588818b152906e6016804501e600240e981c50371074e0048d0b1c2e0c8c79b8d54839b09dc15b41b9837243220e2c45b04d106e681c91b303720a5c853836f038a24b449b889712a107160e49021218e2bd20dcca031412284c51090cb123d027e78d81d30261011608984db03b2098c596804502be2e02022c09f1e960112079d09701e63eb208fc11f005903ce1288607005a03cc26e8e71173633141e28009023e41140dc90410a0e0a5c30680a106e2330c75087610ebe07240e681c50e561d0452f86b30bd23b9c3ce844d0c5624fa0dcd0450c1a410405081b903923a82145c7d70c0e33145cd84dd0012044c24e8daf0656098c59683e71c2a0e646e692210c4d094601680f3173625b208fc7d70c0e33145cd84dd0012044c737832b04c611fc59683df074e0bac0c140f3a12e18ac7d68251023e00b413d828b08b625b430680a1198603cc3b0829720423c1c53b82bb15010a2e08f8251001209a422b427b8012181c089849d09b63ad473782690b7a1aec3e8876b05d60622134d1c3056613da128c251023e411484b8fad0c1a2434221875f0d6625b41348be90c562aa42e68a7e84d31834486828a81e718340798a0484a3047c128802c808b011424342638d123e6a128c0091cde0b1c75a849d04a216d422b4251921a274431484430ec21d7c39586b30e06411412883c1121e2504854893a84a318ac4b68f5315f9047e004802d0c0e047c8e5850b02a21b6419a80a10bfe0c1c4f682c7045a16fc3148cc30ec21d7c37c87410e060944118862b20822a0c7b38ae284a3284450389b11436161c85482b704ee2832116c627213a391c2ab411f801200b4519822d005a076408f422da08a0cec1288629045908c63158948845b29643158ae313be07d416882970ae218242d88cc30ec21d943af86f90d1a1acc1168df30586070c09b823084a300b40ec902083bb143400487bd04f6077477281ed055a3bbc4b841d98012044c23a84db093a2d820eac505089237ba055ca03144628245098a21015628920c5c50908920e7c308831a82db23fc46288ed11c6) (ReplayFast.packedGroup 6 0x34a42048d2e856f0adc47f42e78b7207b48cc42d99bea2dd2156c2ed05b1066e0cd82ac85b3387c61d42d389aa12d2168c60119890ab615688ec857f30e40e6417f8b6e05fa15dd03f005905be6f0816e8573053471542b785aa26b2156c2d5134508c6156823110ed0ab60e481cf111d09fe0858188800b001467f825318cd085e316849683ef41ac65941db829e26620ecc5b503b22dd40e1827304da020c11a816f0ce63a2a0ecc6a70d5e1a7c33b8e8b02de08d40418770838b04443d241bd88be2c147a48a6a834f1aa435e82ac82a7173c8e184910379049630a802d001d019626b913f0999003e2ba81b5001d016e279919c801f016c03284dd024a18145ed800e81c313740e28182801f016c0ec81a1024a181403286c70a3e02c4007808f1cf2069c60f400f80b607640d0812500ca02c430a8133001e28ac2c180390c4e10740708beb07dd038602d809702f205cc15f8556801f016c0ec8065024a1854254843506560684058803907de076402d8173001d00e61269086801f016c09280650d8e07640d080b113a2137466187670cd204cc17581971d6a11941e28615012e05e41f583df08fe003c22284a9034a0dc40708625083e054c82082170071054e0a98c3281c3016c0ec812500ca3ad41ef86c7048a0bac69a90408073330c3b087410e56141c75085e91dce1d5401c80e1063a0bdc17a8d6883b3019402d81250d8e185428f82df05e20a3c04883f302162e1c15b41c5a31607da092c05b00ca185428f81c5024a076c17681d883b73e5c13e84bc83b313742dd80991e2e061407381d8838b185402d81c505be147c0f281a119b602c45e881da834f04bc07781a6838b18540e28b2a84c713cc3ed41c580b6019426e82e9038a2ca431141c580b6019430a851f0c3a16cc14780911bb603641f980e702be04748c3801507de336c13f902f0389069e5e8845c824b12ac09289f9086a0ebc0d341258b76026426e8f97097a08fc0f4832f024907668c4811d002a4662032c05b0a3e076413181c31cd6019430284db1d6a1dac2da82b789b6330c7508761133e1cac3d7852d01f20c447828b2c80cb18540ec81c3215a18a431580652042204450d42b58046406a156ce2d17be38aa155c76b231109f60d8824884c707940ec405b82da06d42ba805a845b173c289822c80b71854016805b04fa181426c8bdb04c642b4314862b1f5a44844a4427d84c642b413e82ab0c5647540fc88c8855747543f9427da15a392c0fc827c853f3e7c0498a3084c7098c82086c700b5098e8568615148a07e4810405b8a3e1854016805a80cb18ac032405b80b606d414581c3215a18ac31481e51f5a098c822429b852a3a5a0c5c18b23310a4618c846a8517425c0ec427b8ace152213bd0411e4d09a630090b884cf0b2476f4265818636b2123c2df0a8907f601682de83b303dc02d81d883b7411410281fd1c02083a02dc615014246cc02d85cf0a261f2c08485a90c3a3f020ecd04503b2091c0ed81cb0c5218ac7d682639dbe475450d914316021a9c2b185b50d3e2bf42e785130aa107660ed90450c5218ac7d681d91291094614982951125091e07b896c84730c4c1c342318396241a108cf7b0efd07f61028208836f06dc11c41fba40a3ef20e9c0bb1079062e021818a839b17e47618d5282ff45345a2417783a63c120aecc5b18d208745ab40f781ee05b40ae82d923ed057616980f79f5a41140e680f703b6057483c81fa824742ec75640f78c52073470b82110b72180c0ed824702ba183430c875f0d661d8437c82930c46094418881fd0bf217ec288919902ee05fc118812301ed094630a862b2042049c571424784223bfc0e642318b7214444fe8095233108460ed815d03f70764314823083f304142f390110c3107360b6815d0c5618a47d68a45134203f40e641e181a209ca0eecbe50d59076630681d883b718ac0b6908283b31da482941d5884e42344b941d3a0d630720e6c293059a0a8c6fc8cc2838b0a748be41c189a63a1a0dccb311df106d6315819b8c523eb416689a083170924138416d8c2a00b20aece170141054675c8143850e0e640284125886a0fda08fc513115a144c08485fe8227181c7404109a3863e8c1ce41078b9e0072079ce151b9e09ba055c9490c562552051cf0f1f9a16aa04fc08512a9026e3fd88c5010a21e2032c6291505016e2e5890c808b22d47b8402d808a016c03284ef130e13c40168e530012189c1b085d680cf0c9c8db4065805a011402d80650226129a032cf0d094d016e022802d00b60194033805b00ca00b402284d71a0a002425381130d760ccc190865b0049019601680450c0e16d47f8405b808a00b402d806509e2470c0334065808a00b4032809b09ae42da04dc05b0b9e144c2ac85cf0c4e181c5cf8fa31f8101960168151094d016e0168045001202ac0798107013e3414033812f0146019402d81fb013627942b389e68137070414b809b1612309456b90fd1571026e167856703ea142408f405b80b6270c4e589e513d2368c4ea405b83820a5c04d8b0f1612309456b805b1571026e1678297038207d40848509023e026c16783ed0e521acc5f4411f956a2b4c7e484471c3904265498b0b15b6208c55e40a389ae044c2298f05216607e41888e5f072a0e2c0a687e703863d1c6e884f51062))) (q (q (ReplayFast.packedGroup 6 0x34ac0658d21018e2e6421880d31a5a015c00d825f03623e4c6e8880f1a62089c6c785e311760c8c59f401b97322ea400d8d0080af0bec0698d2d07fe10c40568b250c821b4472183530a7a120424285d7193616848b2400b819233a40c780cb1a4201640698d2d07fe10c4059800b0c82192432286d10dea01fc02b842d018a347c17983c50fc634ca005c0cb1a42034c69683ff0862002c26640578862034c69680cb1a42031469983ff016610b41e28fb3019233a40c780c7173202b4592874d0a7a35e468f8df70e3a13a4256830b0bfd002e0648ce9018e01640698d2d07fe10c405986ef0dd61b5402b80c10ec6002c58b8ccf06a6120478d4057819634840568b2504f209d46998d1f0b46015c7de83bc80af032c69082751a3e09e469980c71732034c02b8d2c80d7034c6968d2f07fe01ac17e8d2b060a120c60a80c701962e64690827904ea01546998d1f0dde1f8c322805781260f6c5f68d271752015a241cd2f01a634b41ff84830ca61bd402a8d2101aa034467484e11731120e697806b05fa34ac1828483173203440678d2119d209e413a8d331a3e1f8c2d183c51b961d5c33684d51a02317c7b681b11c9d120e17e8d2b01a634b41ff84831a42035467484e1871a050462f4483860a10c413c827500aa34cc68f86ef0fc619141e28cc705061d2a1c6c06307190bf60698d2d07fe120c37786ed0c8a1b8432682fd1a42032c06a80d1182a33a41e4866d18be0e3658b849507e10bf621880d31a5a2c9413c82751a66347c2708c1507921d5c68081b1071a349c02684ef1732033c17e847519d10e363da8e89095a12bc0b0815b199d0bf605682fd071a00941b4854f229913be3c18cc689c3347c0698d2d018e2e646988c0f1a02097c79b44838862034c69680b3085a0f2460a80cb099a3482035c0d31a5a34bc1ff84310002305406380cb019234842668b9900a6034c69683ff01661bac3b18b171e3a333a02ac43101a61334696400181a634b469783ff086202cc056807b0002326c02a81950caa197c3758721085a0f141e683c91a4e34ac6d584ad09ce120476b400181a634b469783ff086202cc056800119d2033c74d8b991a4200a4241806b0c921bd4266d20f1a61120e2418b9883a72e640148d2101a634b41ff84310792074c7e8824b049e2ea4003cf371a3d000603d80d31a5a34bc1ff8431099a120427086c90182014c00080071732034469084ef1a560f240e983a50496094c127858f1a02374468f44ef80a62e641c88dc089c310c40698d2d016602b4375842d079a3b5c69344cd9a5e063c03d80d31a5a0ffc21880b3099a195487886eb095a10b41e283c909dd1336218805317320e443df44bd98be12f4695443186e2034c69680ad164a1334698838506fe2e6469380d1018e033c17e8ed71e66348460a8ce906d2120424a848d1a5e178c27d818f1936015421882791a66138475c443181a634b41ff807b016610c487883c5079212b4277cdab1a55138613a8d1f0b9e396a266c37101a634b483d8d2906e645e469344bd82c2059466780e716f112ce5f68d1e81a7034c06b844289372c5c0a08493090d122e044816102ad121e1f88c5e89071e0c69044758cda317a221cce917322c5c0a08e3318bd06be0d7820085af3dec713400f801e0b5a0e4c28503920b3c0fa8ecf1e010f962dc86030c46358c23381df06920f94285853307d231045f3841f20e624a472d89f9231d0f9607c87e508ca125c40985b90c06188c18e8d63186a0d2436f85c108ea120c22183e5050e3f345e78d8907023652241c46501f21f942dc86030c460d241f4844288eb15b42b58b3c8887125c124918f05d2186c221446b8fe203f44414467a36e16e470b83490c06188c1f491988417316c5ab820b18c9119626e860317b505be07e8eab033a05ba0eec28520a6071c0ee445f85be2c721b5c52b0dfe3c0a155c2ab03c90c7618e880b01fe25ba18ecebb01fa20a210dc47b230d06ae095837108be0c74896836b0436008409881aa88bf04cc65d40058b5e00143d0445d802a3a9a1d8c3b108ba0df41bc8b7e88bb33e41c28b7c88b717141d244578bb210ba226c9fd2405110e3148816886b079459183fb934e0fec4ae912f1211102e14a829710f50fee47a895d129d0f3e00483cf21be21fa1e7c2d505962252170c3cf05c10fe680b8e2c87db0a4c0fa8c3f20a50f7e2858e0520e90f3e4fd88bb001225e414a80510c360b1c4de83df0d4e1acc1e78a41093e37b41ec43cf80a200244bc861b137a22ec1ef86af0dfe1a9c35982c7052a11940818f61094a415471d8a510bd60c448fd8d0b0b7e29a41e7892717d216e47ce8a6487bf0b2c8768a4122ce38b449380fd20f220ba1ecc63f148d0f4e2b6828503ea476c82943cf846e3ec471643b7850a0eda1e0c5ed1e150ede0e38792876319e45c143af8366240a1d5c00905bd0e760c4818501ce1f221c4c133094201d4009812e870f24cc465898486570cac1ba838316f90db619881ec86c729341b3436196ee1cd47bb435b879a36c40ff40b9817201fa134d14d047a244c1578268868b0fec1e38758866b0dcc47b432f87a644ca195ccf306fa2dea194c01306890c9e70a81e100ed0c966268b7f026e3212190c60711450c761b6836b015a46d218dcdc503310c1e06c8dfa85ef) (ReplayFast.packedGroup 6 0x34aa049c0b301a634b421880071a5e0ffc0328c1500d633a40678b9901aa348405c807f1a4e002c27384810126030205cc0290e361c6438e86450c9a1bc46638087050a10ca049c0071a5e02b424084851dae34a203fc3cd220a3a22035c0071a5e034c696819f000e34bc0c780d31a5a13ec1ff867a80cb002c03280ef025d019606480c7162d001e03f809300d633a400580c7182a032c0038d2701a634b40638c15079a0344690843100c9024e0038d270862034c696816100fe03440638d21182a0f34032ce890ca61bd40d68092800f002c003806b19d203140698d2d016602e45cc80d1018e348460a807b1e6634a402c83fd01da046462f803100ca021c325865504f2024a08cc3951f5103b60058161019705947628cce818b0634060ce61193502e6031807e81271894699407f80d6001c00585fb164a459458b406b800e002c2fd8b25019e2e640358d2722ca326c09b8c5f08f6186c253406b815a255c60a80cf17322594690800b005e034c69683cd00d50196005802f8bfa2c94125824f0125001e003802f092234a2017c0651a4e031c60a803501a634b41e684811b7e1b4c370864d00fd001e249848100ca349c0698d2d173212446948dbf0da6193401782f5025202b458b895712ca30545d483cd000d024e7f18d1e80cb124c64d8e0f00162e64032813718be03a4025847b03420462040cb250c4501fe0638c15019e33a43368c5f01660224049816102ca12b4020c159199d002e00580d31a5a02cc0208d290102305403f80d11a4202e469383cd1a62178c19a86ef0daa07fc3128d6e8173383c03fc081182a034c69680411a520ff400580ad173202e467489651a42030403f4007815a2594690874b0496093c00340c1815a002c04080b919d225946908b99182a10c403c800b01a634b405680b919d2259469086ef018210a4113861b0c5623fa060c0d31a5a010469483fd0862133205cc19700c9024e059866d0112100c25e40818016031c064806599d2126c5cc4041801610c40698d2d1e6612446938d3100ca305406380cb1732089c6908ed30bc6191c020873d1a561eec29e85890aea1632032c00b1a623ccc693843101a634b405983cd00ca348406a80d11732020405c80931a6502e6200845681271894005408199d21bb4326838d08e901960058f331a4e034c69683cd164a02b469884910502178c3a783911732089c03f84f7008210046958d330f76130475c400b81a634b40568d2f07fe002c27d8ce9019e255c06a8b99182a3484032807f8862034c69680b31a6213bc2f1876e80cb002c02a8d29015a034c6968d2f09f633a44ab8c15164a0f141e483cd1a56349c8138ed71e6a395a02ac0ad01a634b469784fb19d2255c60a80cf173200a406a8d21086201546958081078a10a41e6807f1a4e34cc17f8fc704f20ef403287830511019669683cd1a4e3484129824f010a340468f804d0362019411387f88103015469580ad01a634b427d8ce912ae30540678b9901aa34841ff80810496094c1278d011a3e2fb46e88d330b1e09e42ee875b0b921bca040c0ad01a634b427d8ce912ae30540678b9901aa3484035c4310e9601e4327405581a634b427d8ce901aa34840568957182a033c5cc83ff08620bec1e480551862193c32586d50d92017c27183a280ab034c69683c9086202cc1258253049e340468f8dd10b1e0e9437186c90c8a1bac6638285085d002e697806b1a52002c60a805519d2033c06a801b03a634aa00dc0cf173200a406a8d210036034c69683ff086202cc03f842d1fa21bb45d4864d0e96092c12784b280ff035469080cf173201ec02c80d31a5a0ffc21880b3015a0f141e680571a4e347c17f8275077a163c03f8e190d2a195c7df819319363b34667407f849e09d402c823b0352069468082f900f202e40c98195199e03b464d40798c8a13ba02ac07b00b2034c696843100aa09940228b9901a201fc69040558036034c69683ff086201145cc80d11a4209d468f80550dde1bb436a86e10c9a01e469582fb0792017c20283a3090a333c2568e0d193501e60698d2d00ae1d5c68081b10699015e1e283cd0fc60bfc693404580c6065c221401b80b2034c69683ff086202cc699801b1a4203540688ce91732011469582fb079210b409686ef0dda015c370845a808b34cc00d8d2101a22e6406a8ce900b210c40698d2d008a020434386eb0e2e01e458b81410902121a040c01b1a420354674818f01a22e640698d2d07fe10c405980ad0b860d6c69380570dde1c6c21684e9078a12b47e3405788621b541ab8e0b0902326c0a08486808b33a4699807b01a634b421882650bb234c200dc07b00b2034c69683ff086202cc0568b25050209e42ee80c504ca1bbc37686eb19d2191432686550ec6033c00d8195199e2e640e98c9b005234ac076848b078a0f3478d8d27237e370c17c400b80d634a402c8d2f0862034c69680cb01923484674800b1a5602040228d3304f2177413240459a560bec0648ce9019634840638b9900b2034c6968d2f07fe10c405985bf008a349c02b83c501220fa421686ed0dc2464475e8cce808b0ffc0178345078e3f4437786ed025a08a410e86cf0dc209d418f80451b91015e6958081019233a40658d2100b2034c696843100ae347c13a826500ff178c6984057808e)) (q (ReplayFast.packedGroup 6 0x15c0a684c3098e189c2df8055008e02c45158415040a0fbc7eb80971479011e0d0809107e60fbc07c80d905e20b1c02340579bb643540584053911218b4447404584a20a8a020c7c3005900d67db84c707dd00ce2d985bb0c3a2e6c26e8033034202446ed83f3029a03e47e08041006a01143e18b9b0b7616cc30e80331bb605340d0809107e603e426e8fc1008200d412280530992189c1cd85bf00aa015c43a887310ce44ac7aa8e2a80af0d9471586bf0d821aac3a28b75039e311447840559116267c431887d0a0e102c27e405387e603e40a684f1098a3c6c1f7892105e20b1c023888510f6321c431404784a20a8c35386b30d3e0b944498ded11490116016904510f223f445583fb1122228416c84ea808307946818112806b137402d80350d9a0ba410440358066376c0aa81a101220fcc26e82f10a023b440fe87c309461f22019c4dd00b602c2018c5bb228e1e148cb8a2880572e6c0f280990b76451c14f83ad13f209f41374029811e189a00dcd3d1b2a151c6c540119a7e150c6c6400b8c0214bc1344007895a0f0a001c1cf10d500060038ce90002068c0058d2d000630540088b99005202d400081610036110421c8411081e10541e28d291a5634cc04482fb0c9e1b5409e8d308037002c69683931a4e0e3c69482f51a620dc40b0800719d2000c60a80111732006c27782ed1a41006e0018c1500222e6401480b5001634b400086410c861b443268f1f011234cc1e28415087d0046005801a8007002c696800307ce001c674803102fa0202001c00b1a5a10e40038ce905da002c696800719d200c40bc8c5f00222e646508d290726349c17a8d3106e204dc64d8e7d05ee05cc667802b00fa037c6908227017a18cc00189f71add00460058d2d072e3ed2005c031002234a41fe80590016001c674817902e605f462f8ccf00662e6409b8c9b008200d469382f500560bb40998481044e04a2020c1931cfa34ba01acb99017e2c94311804700021db41f58d011e963c641308d211752200c68f40339c2a002a008c00b1c2a002c0038ce90066317c2c08e070b762e64008842300022c9401a83dd0c4500d670385810ea239a2019c03317310046005800719d22c940088c5f006704dc64d8495026500465a48580801b0f240c3400b801a00040058d27014e2e6400883851a6100460188161182a00040058d27014e2e640148d21002234045d48e651c5236da008c03102c23054000800b1a4e029c5cc80291a4202ec02680111a560bfc27786430c9a26dc0438d1f049600ca008c00719d23054000800b1a4e029c5cc83c9044e0042019c1b1167e38d2018c00719d200040d14011805236dc321864d017639b4044400b8002002c1b8838100ee2e62005c00b001b001c1768ce88017002c5cc8d21182a01e41e6864f0dc61bbc3a58757035a092c1278d011a66347c0d88bed048634ac2c7921e801730541e680350022004c01f8d011a62149400580311a42083c3ab80330c9e00345b6403180620e446944031879a00d40038ce906960bd47ea831f1ade1b2c4fa86d11a5e36fc24284810262326a017c6670295001e00080451732001c64d81350c72317a008c0011b71001e6988007008a2e64008801b8fd234b2008c0c31e36120478e8e0f11be34a46938d2f05ee0dd46df84fb0daa1bbc9078687085a34842ec83c71a660b146954007808a2e6400080071d3e383c6938ccf18be38e4697800b072e0e446968d290262058c2408dbf0dae19f40cf400b800201da003c045173201bc000c00b0002305406384428003001c697800b19d2034c69684fb07fe10c40598011085a1bc433e819f0036317c0058ce9000205840b280408023034c69683cd0022349a00dc0d31a5a001c697800b19d213ec1ff8431016600c40b4807f1a4e00448828088802300040698d2d015a0f141e48fc71a55002e00580ad12ae035460a8d21005e004432780ad12ae30540678b99005200040698d2d01663afc618808b1a4e34ac1e28fc68023004462f80ad12ae30540678b99000e34bc00584310daa04dc64d80ef026202942408d2900aa017c00d4011819e035400080071a5e34746678193044e002c00881b3015a255c60a807b019e2e6401480d51a42034c69680071a5e0ffc2188cc70202190c13c82750c9a34cc68f8e5b0482168c1258c311a5500460568957182a01ec0678b990052035469080d31a5a001c69783ff086202cc5d48d01198e0404129864304f209d43268d331a3e30c404580571a550006003800b0bfa034c69684ad0002014c66784cb0c4213540328c1502ca059c6748c5f019e035469080110092012c5d48d0104e6349c12983cd10d1004600584ad0002014c6678065182a059c62f8007002205842fd8b251a910196003800b0bfa12b402984cb09aa188400884d1199e00040b080c919d2058c62f80e90086473c5c282af13720a641dc818a80a700040b08ec5001500060698d2d000e34bc1ff800b086202cc0328c1500d633a406780d51732348400080551a52024c0528c9b00a6038c05c8cce80a700a4029807b0cde19c432286510152331c14180868173033c5cc800b1d8a05c409b8c5e814b03bc7e24093800e01546948d2f032606546678f1d193500060358ce901aa033c0328c15000e34bc04980a50002074c694801b8036) (ReplayFast.packedGroup 6 0x22c01889f314360344453800b12320a1403482330d161aa400490b112cd002e50d88a701a2022c01880c513e616e40618b331f3a472c4b38c3500d2040c5ab800b0949030e0048967142e030c50d40d193e6161445340cb8012259c0e180c51436032c50b850b114e071c8e48918819700244b380c3914e030c062408b811602fa063c00912cd022e45389f314361614062849f141601a4045850b14b626bc4ff84390256109c5e583891981022e4f9849f0115031605f80c50012259c50a89f3143615dc05e80c71232073c477868b114e01a488340c792ce031c0e588a6818f259c2bb8601018e1cc437f813f00620c5c71d40c79ee214b450c831723ba00c2062c8a70012259c4d789f3142a27fc18a857f0396326413340bf817e286a061c0bf018626bc16481f50c2214f48a18a0b02560b0c35a878b0062128c04589f2818726bc164856d03ea450c25089f300d2127c0188103168e070c7ae82c9062207b41b08a188117030c50b89af0116282a061ca1714363a742b58a1d094627ca060c4a10946282c8238030817f18a450e40bd859626ba037cba9013601ba05dccfb19ee0ddc5c1405580da10dc4b18891040a0b7c02a40b5816a128c05d862d15e2128c05e8b6908a612743168add005a02a430288ff056e071c05f81c50a3227ac16f812b0c26323c1f681e3086e06cc83440bf894602a4316849d15ba218422789ea817b134c251862d005a02a43028bdb0f8a452c5868b1311fe0adc0e580bd1e0a03e415486ad0e5e3dc4683826302ee00b412340bd96260c4487b8295144d02ee25188ed094602a44f082930596127456680bb01721a9a05dc0a9059602ec50e40b5893a128c05980b513c102ee05482951c4e38b483b81cb01fa2da457c907910a902d624e84a301662b3405482cb052602e435380b51d56215205ac4a3093a02cc566844b01520b2c14980b90d4e184c26d8eb5016a2da42dd91fd0b6a2bd457c8b030a0e0e7c091872c81731acc6f640b585260b2c2519060816702a401686050c5a2b740598a9513d6029c85482cb089e0e7c382886104ee1aa426d8eb52096452c2d8911d161902ce3168add0152181426c8bdb16d227ac85482cb089e1c1443086a91736433458640a9805a4212053cd992151029607e885481330cc44ba4097883a3ca2049c7cb1c0a09b2048c13516c9022e1a781aa8113217c426839f1069021e0248ff2810345d429a407f9c0638d4717407d920221ec43281cf113901b6016806c80f70aec81f806c80f3296c19b81cc80df205c6cd406d836a45dc0da889105962282035c0ff01fa256201dc03b0739019664a821d1955017e4b081f5111d015e02180e702ea045a02ac1f5000100d628585331dae2f9a019c04d0686128c5c540319192271c019898305920a4c01a8aa900622a9c6648aac8067271c464803522e2408416e830f006500c681080310f86260a018c031126216e44e388c9006a45c4554902100aa2aac02b8a97094228ec2b980690692080c5d0805b84460c9a02bc0351552142446489c705920a4c3089171204204ac16186b50d521d54755844b106e1ddc54e40559192271c1648293006a2aa43089171204201542508e17152e070c0958a0505861d7471340559192271c01a91710ac22aa451d857300d22e848bc822303d900d68108601119200c449887c3130600d402a8aab0a261a742da805704aa20dc02d8aa71f3a2ccc5f390011ac60f5c1ef848d00ea35242d68fc104b62e2202dd021006224c43e1898300aa2aac2da85131192271c14982670d4e173c34f85511409015e018893100aa2aac2da803514762ab446490210f86260c5368439084e0164553833f036e072c68a822300d22eea02ac035006224c402a8057154e16e402ccf9d16662f9c0268e8480af40843e18983155a00d451d88c90b0a47544e340558b1e2ab446480351476161481087c31306271c01889310b7647545538f9d1666408401889310b7628ec46484a500d20f9461a800b16ad00d655689c720421f0c4c18293006224c446484a1152e184c01a901305a62a9c54e822d0af2072c22586a1155500d6810803112620154555869d045a135c01a4055955a40844e388c90f86260c018893100aa16e434d8aa680ab2ab453680350b1e40844e384a1152e04ac30088c91fe22a741cf8133211632fc2bc8aa71f3a011e1c58be6806b40844e384a1152e04ac30988c90f86260c1648293106e046c0a280fd1d561a9c35786b30cd20b0c0a381330432079a018c9c7006a40840188aad0c360b1c16e88c913060f4c2bc8aa91fca2a9a01ac9c700622ab401a898311920a14164905307a61ab4554868d0b9e144c11781ef0ab100d63e1902080670b3c0004031a042271c3e1898315562ab446482c9076e2812015c4dd006617d402d804f006607c426e802b006239fc5958307051d00ce019804108c2114c02a8263006a080400a804f008e0244058404f834202c2023c11d1c4100d602a826309ba00cc2dd85b30c3a01040238b9b03ca09142fe85f91fae156451e8057009e140400c80351245015e768806d0161015626e80330b7616cc30e8041008e2e6c0f282450bfa17e41028fd7147a025c02a86370db60bb428040558986131c31387ab1b4d011e2dd8b9b0b6600cc30e804103ca091422c85fd0bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c2d640739f6a07840394145828a20d20cfc2a101a106562788bd70fa9064e0af81bf02ad05f60be82f0831f30240ce8680831b08343cf418b969e08345a64187823608f46628edc82ff113c4384179889e43ec018417797c6069c35a4175842243320b9c62d11b1017e02f89a880d701ac40d8103101105c60e58319054a1ab4357872f06d505b63168af282d33b44310805a82cf39ac372416383ea0b24000415987c610e2030c28500c105560fb8366828b25fc53d8e91140504fe716800a815f1c1c05384b1015d04e66868d23041a04e209ec5e1005504b66518ced02762e82094c129025a339c10f8cec825b08341038cee8253338466f821319c9048e6418b7b026e312208cc06911b1045e31680d0822742241de41098c5a00c207fc46b01fe040c3f640ed8c5a00aa05dc32b017501161cf80a68057042401588eb01da18ac47f811b113e00ac08987f8805722a444f8109111e03b407c88eb0596011435386b30c5623fc5f188d5093e00aa089c49f0212223c475844f11a903b647581131186411447f80ed0232238425182e1084a10e47828e0f093e235444f8519022e04ac656877b05d6321208cc11911d603b482288ff1152127c46a8109111e0a5444f811da1521c2c31e8dec8233042444782cb113d044e454889f208a23fc08b811301da1f4c47984d9113e045c24f88d50212223c30288eb089e1fe45ed8eb510ee030c47d411782120b2c4474113838603b4084904511fe227c447860520961a9c381811306720cdc0f484711b85044e076849f11aa23ac78290a911c103b6076904511fd03b607688cd02261fe4015c89f119a042444790fb00562352089c11309422352089c109111e041478987010d623aac44f40ed894a23ac076819d023103b607688cd0212223c08182e111d6044c08b8dc7201a047447084f105d631c427c8c6e823b042444790b5113d044e076811302331fe408bc89f00570424447829301da233408190b51eba2384188802b076903b6076889e8227042444788cd0206227c62782931d563d7435783830e1904260b687c311fd041e16483d2820342b44d640ed85961f0c44740e387be358c70185b9231a016206fd14113c1036e0fc803081a32684065c0350196267c2da80d10d82036c4ce85130b9e002c7f4855081b7034435b895b11121f1c00540d181a2032c4cf803501be095440682d3132a256c071899b1fca22244ce85610016056c2b680da81c700d44ad80cb133e037c8ee803105a626542248255101a1a7439c872f01c603b418b8973111204044ce85050016184413d90bb1bcd0406250830881db00d42da852d03e6070c4ce83090b9e3b6401483dd1ff1037e01a80cb133e1ba439785b512f603b44cd80df12e63da42b2839b1db2267206fc0ed1336038c4bd872f12b6037c2e384a3006103b6065899f1fca22244ce856d01da12844c88133040a0b6c4ad40ed8196267c4448fe5133a15b44bd81d50872256c2b090dc81bf140c2f285eb0bda14144ce861b0942128c1638991006204ac78386b50e0a0b0c2be84888197032c068c6291345032e01a80cb133616e406880df111203b4023cf9d008e0162076c99d0196266c068803501be0d244bd803112b610ec0fa856d04060e7c4ca8eff0236126463240df81a200c401a82d3132a1124065899b111216e44ad80df1f3a14cc4ce85030b8218442b680ec81bf00d4065899b01a200c41698995089222244ad858f065a25cc2c280df133a14242e0861101db0d1c00540df865a1194301850b02fe383c1f28e5881a300d4065899b0b72034475b897a81a300d4065899b0b7246ec4ca84a312e6109c1cf80df0622034206fc0350196266c2dc895b1f3a267421d888881a300d42dc91bb132a433c3738de90e7e41e425b880d029e002a065c95b024a268c30080cb1322038c06880df12f604cc09584a303aa10e466040df827e00d2068c0e31322034406f897a81c715e444440df806200d4169899505a220342d3800a81a3368c01840cb824a268c28f80cb12e615dc068897b03aa10e418a849f01a70cfc6c240d192e615dc300803505a6265409f89731f4a00c2065c1250942268a01ac88901a225cc4d08035133a15b485689a3019624144ad81f50392266c25085611c2e264476e812b0262328a068c0cb01a2034c70b8c0881a300d47a38035019607942d8899d01a2256a069c9a1006a26742b6895b040a3bd2068c1f5018d00d606591c323a212444ad89910256222406589a1006a266c60481e50af204cc64a40358b62105c01a40cba15a268c065895b0c3622244d0858512e612844c8812b120a0a144cf8133048a0ba400582371949032e85689a3120a26844448285133e002c11b861b048a0ba46a240c786e215cc0348c35174103162868017067a3ffc6aa8f3703d9030e0e782370ba100b65b4862d13c202a416483d3086e0ecc1db8277005a470a060c605164202fe902840c805b2da405483b3052a00b4889862513c202fc35a8ded159a440c8fd80c10d4e1a7c8bd82e304ee08d428985510b6604246bd861d10750306054905311d902fe05483b3052a1aa435e90cd22f60b8c57c8277046a041a05eccab175a04dc634408b850a071c71890768017002c0208967135e450c50d88a7059218a40608a1c8017031c05e80bf0196) (ReplayFast.packedGroup 6 0x1e4416f40118c5a3022007c603001e3be43139089011a024a007c00f00220bb42e989571662068400d85b10c06188c2e9850d0b62180c0208035093e137c00e917d0146074c29c4035894a134c23780931fd9006e2d8860323fa09cc0ef801b1a15007626f81950949006e23b80348023003c21c850d0b62009c21b81bd1c2e14cc7a38c190022174c00d8f3d23f9006e28685b10102385c3018041185e01fc8be84a88023004400d400f804e010401c80cf034203540648055003a158411a8791086e01b416f800101be003c79b806e801f010401382df00da00040f383710b6247f4139809909a6003c059815a80ab00e406b80c901aa06842d8808f0ee209cc11a8d7923fa065c013804105d6186c03680550132134c19881c88133010401391fd09be205c0fb81e2811f00e405685b10c06023c311406f86da01ba047c50d0b62180c0208c2f1b1e17fc25f81a280732cc477c824d0c4d00d60208340804f00d403d8039051a026490b80270386023a04cc0f7034900e60d2803901ed023e050808e8073010430a80391655024e020813e8073069401a81d723fa0bac049817d034215148c7803903720922049c1a5006a16e404991fd01ba036c4ba80a10b9614bc2b781250132137a06dc1c3029100d602081a5006a2e6c0da80db054e021c07b40db8082028406d41b5834a385c01a81a50c0614342db89f1181a480a01ac0dd034a03dc79b80411c0635540e181b5006904967ec856e81bb049406e896c832b06fc7a881951d8a351c8be40a38c0601040fd841b077a3ecc3f185b10b9e45f405183af0fa9052602081ee81b73eb431590ad148a0b3406d4035814201047d7803481bb07c4301861502922e6c06e8ff0829303dc0f886030c2a129c25584f108b20524749862103e50526285814903ee47ec0208fb31ea23b740c941f788b213c48fd86030b7219fc75181f30a1a3ecc2eb835d032907ce30180410a6617fc1d788c083e303dc229905f09a647f430181da83df06d4047c041011e330a048c09100e1005e00b8e03231a358c8b640118022150429f8d3883cf258c0fa889083c70fe44d98a0f0f6228220f0c0b90ded05fe564862d15a902e603d80b88123009416083b1070a0de40488b52800b001443188650fd605fc43641db808241c201ac0351c6e0cea0eac5b72301074e6e99095053907261e58144838b359c7608d6c8383423489d41b784ba05f20d9c00b0c560eca0d4c319039601ec0b885ed0bde14ac80a8290823f476430e811e80c3071c0304199803206620b9cae313b2022c5738041132e056c1b888e100d205cc5618133094a04ac227884b09b62e6c768843904422d9a0b9c08b15ce2384020899713b20a4c24f8aa31422010403d899702b63b8c860884b06262e6c53c408b8116056c0208173132e2a8c4ec802b03960b247d3417382e6022c0208117021201ec0ad81cb1f4d022e0d4808b035b010408b408b811605cc0d4408b82b606a42bb81cb0a3e01040ad806900f618041b881ad02b610ac70889d709b20a4c5ed808b127d06b60d6822303ca2f2c6f88438835b346c9178b948353056c684849f15862764095813315c6056c1b881a90872088466041a98082265c571844f10960a4c03d8be11282438412a8aee82b7056c0d48af105c201044cb84a309422a8c561807b1fde28420d5cc792051023e31587610d52023a0d4c62b15c5068e2868d0b1fb23f1a0adc15b0c52043a0adc041022e056c524807b0c5a00c42508ac1033f3fbc005415b894629220a8c5850115031e0fa8c43018d04fe0fd83ba818b040c80740c18c0a180425340bf833a311a013c5b5051a02c459880270b55023e0689143033d02362d88ef90976188a044c43713ca22844b189b303960b5c02540358c5600d2039c2df02c5012e2b3902c80870fac7ac818901ce086a01ec11712c100a609f80d0804b1dec192400d801e1c8c006400f801a127c2da8041093a1b1c8dd8b3b051a003c04680c504e60144026803f05be01b41788303175d003e302800d00462ce424e85b523761b1c1dd8ed906d2010459d828d001e10e41378d55166a014453082868047010405f400f801a18142da8b3b0d8e46ec0118b39093a11441dd80251db20da4007804108a21814312923d01de0302007c5b5051a010477c805114c206b401b8073019a0a1a006c49f093a37c402181c108a200f46f88043077e01040da828b014212742408605001e16e40ef807505be056c91382ad08720bc4146920113f200a4047841f1aee35b46ba8d731762308c0068cd6801f00f40208df1051618142288dc303d21274028803d1be20a2c020804d007e003c16f81a8808700f483c81a4807b00f426d8041093a18148fe8bdb087206f40e8806d05be35d201ec49d1be210e42288df1093a07041df81a3002a0104009829d02be181401e806d05be06f466a8d7118de06dc044403d8bfe489c00b801500960124021803d05ce09ac28e828d02a200a20d1c49d075637c4020849d08a2181491381c102b60efc21c81ab1ca2068c8e380c9055a463c2dc8a6108fe22f472e41ab837a10e4178806d240233546b881b3035630820dbc0fd03b625aa0d9c439037a33c20d2c12512d9008e01185b50a3608fc0d241ad808207a20d5c165011106a621c8bae834f10e414341a58b52)) (q (ReplayFast.packedGroup 6 0x8e4015424b88262eaa02ac20302d6015201cc3730071091e1bc803884870ddc01c424186f600e211fc381007108f61c2803884770df401c406980d200e211cc573007108ce2bf8038845f0dfc01c422d86ea00e2114c3830071089e21580388443161401c421f8aee00e210ec4ad09bd057e256815e80ab132c02a4211899e0152107c4d100a9082626b8054840f134c02a420388b201520b8c07b02e1059e1588166816b02d425341ff80f613b20fec07b076d07ee03d87de83f301ec11941d589b207520fbc07b22cd07ce58f8a5283e30b547d041ef80f60d820f4c2d50cb9079e03d8cc881bf037c18441e382ea05f20efc315007102ee05d803883172e5c160818b028204d45ac820d16b5062e0c582250f4505de5a6821918a1044e432886310da05dc433410f8082043c0894151814a05420edc29522f505ce14a829302e505ae278805482c7071c0b1816a83af109401c4027804e479a0e9c02706dd02d601380b48037009c00d41c9804e0ada016c027005902a601380a8838b009c21b409b804e026a0dfc02716d106f60138ffc8373009c5af41b7804e06f20dac02708f906c60138adc835f009c56641a7804e2a520d2c0271509068e01388548343009c4304197804e23b20cac0271295061e0138b0482fb009c4f0417b804e289a0b9c027136505ae013891082b7009c4f5415388a601520a8d05d03d10526782805481bb137406e408d811a01520a3c4c900a905160d38038827f01347418caf064207a209ec313007102d605a84a8820b041477e41379ab6346c1298c28825b073c15441258f6e08ac10f8e05169904665b784af1771045e3108272807f00fc0ed410f807e07ea07ec03f14c103ee01f818681ef00fc8b24023807e008a07ac03f055503ce01f832e81db00fc1b140e3807e489a06fc03f08c500de01f803681bb00fc73840b7807e02da06dc03f1815035e01f83a081ab00fc5ed40cf807e0ea2065c03f0879032601f8cc4818f00fc07d40c1807e453205ec03f1bfd02ce01f8fc0816300fc18040a5807e370a051c03f0c45028601f85fe813f184c5c8409d807e452a007c4a3093a009c007400380060e1a04cc0390a662ebc0e2850f0a163aba046c03f1fe1022e26a805480df16cc0a940598b6206ba02ac07b01320f148528055007201bc24f808b084a10e402c851f062a342406940598132015401c808d06260164004809f110e0274437409f80aa002404f80a1132d027e04c8055007202341898059011638ec04e86fd12821b742c28238811b0164852806f093e01540048039138a26044978aa30526027c4634059a14a01bc24f809900aa00e402c83110626271454f85b91f3a231c0638aa080b3022c04685b901da015404c83c5214a01bc24f8059007202844ec80c715d50286316808a811b02641e28055087200e40458425214a01bc24f833f15ce236c2c28d8481174294037849f01320154004803913ae0344862803080df015400490a5011605cc04680cb00de2b7a046c08d214901be4eb829300de015425284db00722b8c8fe893f11b2027e0348150813b040c8608ff70526226204cc06f013a2e6c04c8adf0c5a2b9a04eca790c5a29da04cc08b2149024e2b580388113109c01c4071862e00e2037c07100de043c314807180de009c578406f811a022c038849f00aa00e402080d11092275c0188adf020a0a4c03d80c52182199c0b988d906220c4c2c2806914ee052c2db81971f3a01bc570407180aa00e4020808900e2023631681728113015401c8041131e273456088431d56067407e807b0d5e19a483288d080e3034442489d701fa01ec755812b0d5e19a408c814680ab0dc40ad403f80aa180c30e860700e200fc0f28ed5036203ca038c17b004e0154044861f0c06180430e8607072e0e5470a827307ee01c41fd8b190119023e018810301a1015602a86010c0e0b7a02ac055162a2ca40448b27045604f2044c0890181023630186011edd022602a8089011a0a345e9408d8c06180430381e5011a0fec22f408d8c060692044c6030c0246cc02a82e9165101c630186010c0e10d202ac60100d90146081903a8073015402883d9008200e40388eb5094901460288041007201fe0718b3280e301fc4bb89bb14ae113c416405585c201fc5978a5300a200e47ce8be71e563f9430d8e0f0aaa01045298051093e01c401c860100b23e742858b9b20c60c7402a40818f220b0203fc53d14a60144102879105c201c42b680390b2a07d40378c3519da05045d0406f8a7a08140fa8a431f5238cc096405585d21eda01cc03900a216c407a403985c21394004862100a247f408b8071079e0edc38940358382034200ec7b7026e096405e400185d6186c00085cf05d60bb48e18665004e00e40d080a9008201ec0cb8035003a05148fd8a74806b01040cb803508fa27ac5828861144e05bc0ec809e806b010403d819700aa47ec0998f79195200d47a7405580f618b442a801b15ca05ac0054039a3862cec05882b3095100d685f844f1c1100764e18a85089e20d200dc0a501a1003e05a84a68003009c020800f0f22006c8d9801d0f2201b40078791003646cc1768205004e10dc0208b29011200048a581f503ce00ac47a82511fce070c0c88e49036e032404e87fb01fa31ca00ec1e507f601ec689401b8082) (ReplayFast.packedGroup 6 0x17e42ab40298002128c00380370012055473f84391aca16dc06a80f3017607940c7805d0496054c0a4821101ce00a202ec001094600dc6b28007026600240aa8ebd005a017412785f30486346202ec259045208b45c7405981da010e021805d00b2361202ec057045208b45e04043808608f41178247176d010e0218bbf00722f0a02ccd8b04862f2a02bcbbb196a04ec67a40378002015402782c7006e136c2518009000e3ad402b8059033210e406e80c907aa0f9c070824503ca061413f8473149602cc3128c5d14c600ac089821501e1016600080570946136c76880370012001c0a1809701d9015e75a803709b616e45cd85b1039a14dc0878d03007e11cc1d3818280ab0bac027401b8036015402b80590452036c5b840599afe12bc66c4057847a08bc08c405580aa08f41178bbc80ab2f241148d828037093c2f9823f0035010e11f82411af900de75a800108f611c426d84a30012001c02a80370b72142c5cd8cbd02da42cc05080bd019e0a7201bc0010946136c0278009006e0bac02140378002015423884a3001232bc74180370a260a7405040378002128c00484db08e2054402b85bd01fa025401b40558002128c0ac805480af0004027847b09b6128c004804b85de012a02ac001009e11c40638007094644b426d8ed1026611ec00482e905d6010c04885010a6204fa027c61b0001012e0c4804306a901261e081f0805f040c062802e804f01a40fc4001804e0002014c207005100b60a9814680030004054400f838e438c0304001a042003c0d9810300da000471686a70d3e094c016810300da2632016c08b00470ae402a400f80da40847f781b28003008c3168041039201040138001036604047f7901e800306cc020800f005a04040d88049000216d459d828d05e20b1c0259197105644d2025c00f0092000401681b116760a3417882c7013a009c80f80410202069c0d98023034206f410e91a303b20414101816b0d5a13fc0b2814d0dd2012c1e84049805a01040e4804880970e6c107404984ee06cc020802d02020a54013901f0362069c0078023005607a40e985b902063d84101808d01c6068408d82ad05be02fa016c62d0045003e05481b3052a008c31681bf001e09dc01581f70d4e1a7c8bd400f84be003a014c1570421009e00380b48047061c016804b23fa06cc02080d1052a008c13b81a5005207142e08509009e00c4013839f0892096c0be40278b7201040688277011a009c024817c809f001c83c8207035e164c0d14029834a00b402591fd0b7206cc02080d1052a008c13b850b033600a40039079040e3ffc0d781a3073e112c0a7805d097208d438882710d5626d2014c041005a012c0d281b301a20a5401880410336040c8238029035e1abc75186ff04a1012e0d9804101a2008c13b81d3032e15e40ff402d804609dc0d9804101a206540fe8196804700b42da804b0b9e3b6406f80230cb1012e02080d10096065c0e2804101a205f402c8072809706cc0e9802d0096001c0dc81fb032d012e14a80df038a079c0cb404983de065a006c0ad009e2fd2003c49f000e12740e8849f000e074c24e80490846045400681b700ae019c26c81cf00da05cc7c8804b04ee0c442d983f71f6a01bc0f9404b80ce015c0258175044e056a033c0ab044e065202bc0d1044e0402024c04900ae127421c4057893e001c0e98eb70b760f8c2d9863104ee06fc05480f900da141c096404b81a2078c0ca4049893e015a00dccdd1b2612bc6c84007893e12741d5849f00da1274003878f036e10e46ba801b08422ecc11d84951ad5006e24e8fcb093a3ed424f806d000e1e3c0db84391b7631bc6788135195a3b340c0801a800f127c0368479093a012c2db83371bd6358c8c98007075635b46b38099007234946ba40078096358c2db833708f212746f59193000e012422680e5183e043424f81c51a16019c049809b02b6061c0d0810103aa020c0b7406780f2012e24f8007093a012c0858067057e047c12681c480cf127c24e81b70872015e036817b1ae9012e003800d093a002404340079c6611e424e804b18ea16dc19b8bdd00ce07b48c98c1f0136075431780570832001c042409b893a0cdc2db84791b6a104c06683f5000e3014042404b893a044424f806d08f2114421c81b702f634440749093038a003405480c7209a058c04d804a81d31274004811108ba03a414e41118216044423d868482f7127424f83aa823f114476d80c1014a0abc14e40db978a12bc5e44089844e022453e401b803618b40da4085840e0152025c1b708723082007c0ab0056003c0e9817b052a07dc35686a70e5e1a7c02581c50b9e0b8c11a80db023d003e0bd80ab038e061c0d381f70d5a1abc34c86e90cee09740d0808504ae08d4747839b07a2075c27f8f89001e407a12ec2950b623ad412e80a284bf01040e4425d84123d8480f425b8a123fec7cc40178c42137426d801718d900b6016819684b3338c5c6813b1921094e0d7862d036104b60e78f7d0259094609e846c80ff00242dc807e849f2f343518b7282db142c2fb8471014102c6127839304a202c424f87cc8163094c0b6900b068617dc05842538666436a128c393049e07420a3c207028d05b60b6824f072609340158233160d093e198902a82db0e4c049821f08720cdc0b6424d8126))) (q (q (ReplayFast.packedGroup 6 0x342c70b8395072600fc0758024805b0104068862d00020034099801f0f2200b401080370082267c002890712c204ac01c8969021e091414b82370172320465386f7073e3c4c104814100762d72016c001005a01044cf802101a200343c88133035a25844d2812b0b7200e4022808c8073010406880050236125c3ee8814806f010406880051fe900b6016803580020014020851f0042004c068800d0f22013c099898b12b210a4441812b0af233041cb819905822dac0b38064805b01044cf85070042111c0d583191b4640a437b86b3005a184c3a9829700820084095807b10fa083415e402d808225842bc887a803f003400284a50002007c064804104aa267c0068e45004206b44d28969120e08dc0998961025609140f2823119150086020800d035a264a00fc00d00820014068807b035a264c4c58815033a3e044b04013801a0014252400d8002010400284a101a201ec00682270026007c2d985b71316267c4d280710042125c40a846d033a1bf43b9872f047a17a2010c00109420104068800d044e004c00f85b7134a16ec4838621005601040348233174607947688b94803f000402084a1006a0032009c00109420104068800d044e00140e0802b131601a400989a5003e2e6c24b8df3011639fa00fc00100821284068800d03821c043358b9b0002128402080d1001a089c03d8005003d004e00084a1008203440068227005601a4002898b038201ec119807100261bf4380872f0cd617a44cf80dd003f125c40a8015833a052a009c041000a11b4093808d092d00360208053000200540068493092a123c2508481000a01a41c48ecd17862f2c5e68b73087210241e2812f1c66007c009802101de2d5c050803706522efc17a802d0a7a02dc1ac86d30dc246445e3840f1e8500b6000800d094201a400a8389179604bc21c8e3316ae123c07780a1006e377c06e802c806f00041c48041000a142c2db82051bae2e8436f81f500d500b6000861b094201a40208005023600e200ac001001a12542478041094200541198221005a26942fb9092802b00040068495091e1284020802d005617dc8498036801b00043c8800100aa00542508041000a01840068025008600b428580c111cd010e0008055002a0184006802500da080430d804101a21284002878d02ce010c02b84910cc6019a006c001094201bc21c800d1bb603cc073819280df0004250806f00e6080410281bb17aa155a039c00100de1284020802d21221102037c00109421044220405580021e44000801500c243bc2508055058201b4100806f06361402037c0010942010400280fb087101b6020800521a5018600084a11c2a3ea4768807503020824009815e80ab000400a84a10082015470a920904463b443f48117026e218a02ac01500c201540008041000a4074250806703d641445cd91a080cf0014020888300e204f44458b9b110101860408000807300245ab4015809e0bac000804101a200e4002811b0942005401282c100c201b40ce8067000e03fa036c7ed04422052033cb4b0452048a030c001094210e41f183e1014500560008041000a046c06884a11c2a482411187e900ea00541008061033a1ff43f681370272084c0038c6080c30104002811b025203fc626403980020104002811b094200e47e58d65035a125c015806916a901360348221179500e60008041000a046c2508039004a3854904822300ea06441358015049100e600084a1008210e43f485bb096a0b041f0802d1f3a00dc0158233134900de10f8221111500b612689a904422232014c06302ba04941128c54803b082c00dc18d02ed00460b080050236067428f8b570022313c73582ef025e381400e4011833a313c177815c8013000400282dd042e023a003c221092d001600080070946006c002807f002237c46578131001211dc2388151005a45e423d80b300aa0134014402d80020044251847700590016000801b0022128c027917908ee11ec23880370012001c09980b3007e01342ae855b0baa377400282ef019600a2002d179000e140401c809112ae0012026c011000e025c76b401b80020044251917908f600dc0038133003600e60588d650581006e0088471007200fc0638059003500fe026803e80b30ba4027403980020044238804f018e001c09984a3225a45e423b847b01aa47f421c8791027e02441748500805b056473f40298316024200dc001009e001c09984a3002244b48bc847b0a020bac0484011800200dc2518009000e006c7da8fa900ea1fa403b92091f960d441118149002a004c0568bab1eca0804014847f0bf222c429b80110d3a369a014c0010946006c03a8015040200dc7d4814900263d94111800706a23f2c90487e91f6a002431081170a760046016802b00223004014821f0fe900b6094818f180200a4110823310ad00a668b8d1b0072346200dc0010f22000401484d9094610e400084d9040e001c251802d00b2010c78d8e7d01ee006c18690c280b30004016800709460024076402d8002128c0038133012e010a014c0290b06000401b80291b8e0184251800700b211fc09080431b82107400d802c80b3000401b8007094611540a98d9f00b23a340a1902502890166844801a80530004030800709460024014879100b1018600383f120da11fa02ec2050166) (ReplayFast.packedGroup 6 0x4c38086b1001600141338ab2802700040118005001e002c027800d0082005c0098021156600c40e5803b09422a640958019008a011c0158033041202340998c91192a383c7318b59043608ac0258c8c80670034149804f058e0472015c001000a008c00b8013004200c40058ab300760064022804709422a64095800d0526003c02081e5056a39ac0198131196e159c55b8049080e00aa024c001001a003c0e5800b009e0b1c00282090d3a43dc55d40478002001400584a1153204ac559804106220f1c1e680a7041204cc023800d001e072c0058005192a2fc42b38e15156e0e645ac835f043208ac6448e4d1919006600080050046005c005801300422acc018803b09422a64095800d001e072c3f48393071e04cc024804d192a2d6410c822b1912323400c805c809b013c3f4812b001e00140b38e05186e3814002800b15660034149800f0082159c2908ab7015e157410489f701e901260078c9116c632dc70282191939011600080050046005c005801300422acc018803b09422a64095800d001e072c020804d056a00cc0248044809b04cc64940498002001401180170016004c0108ab3006200ec2508a990256003414980411cd604c46608521015e0824023c79101e901160208d15196a39ac098403b801e001421c81df0466075c06940218002003400b8293001e002c0818f1302e209442508ad0802f0004005800d000a27240818f1304a212844e940138046005c8fe85b9041200fc1028013004100ae005800d000a428455d80451531004e000803f001a0a4c007800b009e0b1c002867500262adc0fa8039094200ac54c870b0c7a027a01cc00f087201a40eb8c351739005e0008023000a002c0068021002e24d40818f1304a2009e250893a80430004005800d000a281c0818f130042094200bc001001e003482986a70e061a7c0058017094200ac04685b1004e040c78981db15b1009e00680050016009a015c00b009e0b1c00680050cea185c00940178002010401585b11a16143400b8e7e805700340028023001600ac081802680570034005800504a2009e0ed8aba80470004002800f0016013c163800d150629bc08180231be641547898e3b041202342228a73094210e403488dd1da22a248fe85b112562a440178a0101ae13fc11b8ba480470034005804f1382001453781032005003e015800b800a002c0844003801a0104002800280170004002862d0082008c047800d0016003c029804d052607c4427803902f21284563400f804e002c2dd800e804f002c002862d0082008c047811b001a07944a28c5b0bbe178462c8c5501b20a3a007c005009e18b4020808f058e003401380a301163d7c6f989dd0dfa1cbc024400b800a013c3168041011e0b1c006800f0b6e028c005808a804f00140278041011e0b1c006889b1ebe007e04580a2801f0004002804f0c5a010404782c7001a003c45f889b21f60a4c469801f1eb9003e0008005009e18b40208023011e046c163800d004e26fc40e800f121616e401d84a1033e273a013c005009e18b40208023011e046c163800d05263ddc7ae86af06221bfc2348445088e009c0238f9d0a16427c2dc80a11dba029414e4047800205fc00f8a7e804f14f42b680c71485008e00681030c5a009c06480470046014e02782c7001a239445f889b06323d6a011c62d004e011c064800d009a0a4c87d802303e22b1a026c00d13ba06a44df4047809e0b1c00691fd0412002e4c6800a804f18b40218047009e0b1c0068041000a009c02682931ebe43ec7ae820911a60c440ee810703e2020c0bf8ac7213e0bac8c4404d809e0b1c006889b139e071c2c54027800218b40218047009e0b1c00680c50d161284011889b038e0a1411080268047013c163800d1ebe3ddc10480230d4d011e02782c7001a242c7af8f7721f60824353893900471a7c011800a8087040c006403f800a011a01dc05b007500f638086b1009e0b1c00682a50cd61bdc359803c807310e40448038807b04ac879809e807708840348b56807308840268fa918f500de0068293017100d60ce802e805b003450f802315a100964e081a913c500862508a0c803f128409e4013801a0104002808f131a00c2006c041003e0034068862d12f900360068133005a01040098d0b004200940d6803706322692012c041000a00d44c24021808200f2009c001002600b4006802501be1e4402080d1072a0e4c010896110f6257c214856d21dd0086000801307260e2c1ca8311001a00b401280df040a1e44010804101a204ac01b8429193e43bc5b38cb90a860864446403780420104002898b12d2375414b81e0804b000401680210082004c068800d0f2204cc01b8447035a2584095802500720c441c58dd523a21bdc102805f0e0631fc27d8dd8807300ac4838d0b03ca26945d183191921009600981ad005601040168025071e0e4c0cc91d11a1608140f28c5c804b00040098041003e1e440068133035a00844b0812b007200b40688005004a38541ca803b17f2029c1044025800201043c8800d0266009401f806d2306385a01fc001007e00340998791008200140a18025203a01b46c082010b9500fe000800d002604cc00f8791008200141ca83931cc6086c01240378002004c00681330f2200b402080d1000a00d44c589850852)) (q (ReplayFast.packedGroup 5 0x2c02782c7001a00d44234007800e0164008804300820014009811b001e3814014815d024a2d42003c059000d00460008003000a00c425080130016003441f89c9089e2a62004c00100061284009800b001a00144298acb02f2277a003c005009e0104009811b001e00243db4003800e000c009800b009e0b1c0068041000a125c00891fd002e119c7ef808a802f013c00880030b7230d400b8041000a004c00584970236003c163800d007e081400e81c30d2204f44e08a8d049a290a008c0170016013c163800d002200641498e41027a01c4544401980820014009800b092e003c012800c80230004006801700820014009800b009e125c001800f058e16ec25a805b01163d7c4ef89e30466004200bc0130016003c006881f002e215c0e5807100a1005e000800f0016004c0348041000a125c001811b001a16e48fe8c3516ae08e442d803f0116379441240038026003c005800d0006001c00b8805103e071c0284017801e002c02782c7001a39043488293038e243a003c041000a004c005804f092e003c163800d107e272475580690d5e19a400b40038016004c0208005009e125c00782c7001a001c15486af0cd2000c41f8069002f052c0ce80308007003c0348041000a004c005804f0006125c00682c7000e0aa435786ff1be604f43348041000a004c005804f092e0b1c00b8a830296067441940178b6e007a003c3110006003c005800d000a070c0e391b7126a04f449540038026003c02782c7001a0104003800300d2063c0174007802e01040f280050026046c0078019000e08bc1148b4d0fd2316200cc04103ca0014009811b0016125c62d40178082013c0f280050026046c163800d002e006470791690036316c035877902ea1ffa00dc041000a004c08d800f000e080400d401980820014009811b001e315c0038d16802f004c02782c7001a010403e80031d521a02009c0010016013c163800d000a004c5cd82550192005c5598a071576030c49a40178002013c009800b04aa0324006829b058e411c0818f6105463d7435386af0d3e1bfc82a85eb003201c400b80268033004c00584dd173600b200bc001001a002c027829b001e0b1c0968233094228348bd8ad880270014005804f058e003400987010d62005c4e481031c5a26c200bc0130e021ac40028017003200c200bc001001e003400987010d62414c37b87030046002c0028017003224d48fe85b9041200fc8548205156e2a640fa84a100710066876800c802f0004007800d00261c0435890530526008c0058005002e040c0b8803d15a225342508169087201a409e81d7067e2eea00bc00f001a) (ReplayFast.packedGroup 1 0x4f000e018c009800b058e010400280110012125c0008f130dee1c0433580150026002c01b881e8003000400184a10026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28235 : (runProg 6 (evenMask 217) (s28235,get4 s28235 0) p28235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h69 h76 h84 h94 h95 h96 h108 h112 h116 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4930 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5539 u93 93) u120 120),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u7 Z1987 7),Z6918,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5077 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5734 u112 112),Z1182,Z1182⟩,⟨Z2189,Z7190,Z2189,Z2189⟩,Z3491⟩,⟨⟨(R u12 Z455 12),(R Z5193 u91 91),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u65 Z1694 65),(R (R Z5847 u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2476 u44 44) u46 46),Z7491,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3715⟩,⟨⟨(R Z699 u94 94),Z5374,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1831,Z6790,Z1831,Z1831⟩,⟨Z2683,(R Z7806 u116 116),Z2683,Z2683⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4964 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,(R Z5575 u93 93),Z984,Z984⟩,⟨(R u71 Z2023 71),Z6996,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z297 u69 69),(R (R Z5100 u84 84) u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5763,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2276 108),Z7224,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3547⟩,⟨⟨(R Z492 u76 76),Z5247,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1740,Z6382,Z1740,Z1740⟩,⟨Z2563,Z7578,Z2563,Z2563⟩,Z3757⟩,⟨⟨(R u96 Z798 96),(R (R Z5400 u112 112) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1885,(R Z6816 u116 116),Z1885,Z1885⟩,Z2758,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5019,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5669 u120 120),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7068,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3351⟩,⟨⟨(R u7 Z342 7),(R Z5144 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u31 31),(R Z5789 u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2332,(R Z7285 u116 116),Z2332,Z2332⟩,Z3594⟩,⟨⟨(R u12 Z557 12),(R Z5289 u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1760,Z6725,Z1760,Z1760⟩,⟨Z2620,(R Z7630 u116 116),Z2620,Z2620⟩,Z3803⟩,⟨⟨Z859,(R (R Z5461 u91 91) u120 120),Z859,Z859⟩,⟨(R Z1922 u69 69),Z6864,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2826,(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5054 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5695 u120 120),Z1112,Z1112⟩,⟨(R u121 Z2128 121),Z7102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3415⟩,⟨⟨(R u1 Z395 1),(R (R Z5169 u84 84) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1464,(R Z5818 u112 112),Z1464,Z1464⟩,⟨Z2401,Z7400,Z2401,Z2401⟩,Z3663⟩,⟨⟨Z652,(R (R Z5324 u91 91) u120 120),Z652,Z652⟩,⟨Z1799,Z6754,Z1799,Z1799⟩,⟨Z2667,Z7741,Z2667,Z2667⟩,Z3859⟩,⟨⟨Z910,(R (R Z5492 u91 91) u112 112),Z910,Z910⟩,⟨Z1961,Z6893,Z1961,Z1961⟩,(R u64 Z2896 64),(R (R Z4662 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4937 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z972,(R Z5549 u93 93),Z972,Z972⟩,⟨(R u7 Z1995 7),Z6932,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z269,(R (R Z5081 u84 84) u112 112),Z269,Z269⟩,⟨Z1205,(R Z5740 u120 120),Z1205,Z1205⟩,⟨(R Z2213 u44 44),Z7202,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3506⟩,⟨⟨Z472,Z5206,Z472,Z472⟩,⟨(R u65 Z1701 65),Z5855,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z7510 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨(R Z704 u94 94),Z5378,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1845,Z6795,Z1845,Z1845⟩,⟨Z2689,(R Z7817 u116 116),Z2689,Z2689⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4992,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,Z5653,Z988,Z988⟩,⟨Z2044,(R Z7029 u116 116),Z2044,Z2044⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5769 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z7238,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,Z3564⟩,⟨⟨(R u12 Z500 12),Z5256,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1746,(R Z6562 u116 116),Z1746,Z1746⟩,⟨(R (R Z2582 u54 54) u58 58),Z7590,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u1 Z817 1),(R Z5409 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z6829,Z1897,Z1897⟩,(R Z2767 u125 125),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5029 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5680 u112 112),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2089 57),Z7074,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨(R u71 Z362 71),(R (R Z5150 u84 84) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1396,(R Z5797 u112 112),Z1396,Z1396⟩,⟨(R Z2342 u125 125),Z7300,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3620⟩,⟨⟨(R (R u12 Z571 12) u44 44),(R (R Z5295 u112 112) u120 120),(R (R u12 Z571 12) u44 44),(R (R u12 Z571 12) u44 44)⟩,⟨Z1764,Z6732,Z1764,Z1764⟩,⟨Z2635,(R Z7665 u116 116),Z2635,Z2635⟩,Z3821⟩,⟨⟨Z877,(R (R Z5470 u91 91) u120 120),Z877,Z877⟩,⟨Z1928,Z6875,Z1928,Z1928⟩,(R Z2849 u63 63),Z4554⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5062 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1121,(R Z5702 u120 120),Z1121,Z1121⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7126 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3437⟩,⟨⟨(R u65 Z421 65),(R (R Z5174 u84 84) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5826,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2425 u63 63),Z7413,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3675⟩,⟨⟨Z663,(R (R Z5337 u93 93) u120 120),Z663,Z663⟩,⟨Z1814,Z6761,Z1814,Z1814⟩,⟨Z2671,Z7748,Z2671,Z2671⟩,Z3864⟩,⟨⟨(R Z914 u84 84),(R Z5504 u91 91),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1968,Z6898,Z1968,Z1968⟩,(R u57 Z2941 57),(R Z4722 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4947,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R (R Z5563 u93 93) u120 120),Z976,Z976⟩,⟨(R u71 Z2010 71),Z6959,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z288,(R Z5086 u84 84),Z288,Z288⟩,⟨Z1235,(R Z5747 u120 120),Z1235,Z1235⟩,⟨(R u108 Z2220 108),Z7207,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3517⟩,⟨⟨Z484,(R Z5220 u91 91),Z484,Z484⟩,⟨Z1712,(R Z5866 u120 120),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z7526,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R Z5383 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z1853 108),Z6801,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2735,(R Z7835 u116 116),Z2735,Z2735⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5000,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z994,Z5657,Z994,Z994⟩,⟨Z2054,Z7042,Z2054,Z2054⟩,Z3318⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R Z5130 u84 84),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨Z1328,Z5774,Z1328,Z1328⟩,⟨Z2313,Z7256,Z2313,Z2313⟩,Z3570⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5270 u112 112),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1752,Z6713,Z1752,Z1752⟩,⟨Z2605,(R Z7595 u116 116),Z2605,Z2605⟩,Z3782⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5428 u91 91) u93 93) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z6841,Z1902,Z1902⟩,(R u126 Z2803 126),(R Z4362 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z5037 u112 112),Z88,Z88⟩,⟨Z1082,(R Z5684 u120 120),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z7082,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3376⟩,⟨⟨(R u71 Z366 71),(R Z5157 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1403,(R Z5804 u120 120),Z1403,Z1403⟩,⟨(R Z2347 u125 125),(R Z7330 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩,⟨⟨Z615,Z5305,Z615,Z615⟩,⟨Z1779,Z6737,Z1779,Z1779⟩,⟨Z2652,(R Z7680 u116 116),Z2652,Z2652⟩,Z3830⟩,⟨⟨Z887,(R Z5476 u91 91),Z887,Z887⟩,⟨(R (R Z1948 u46 46) u54 54),Z6884,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2863,Z4570⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5066 u84 84) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1127 u94 94),Z5715,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2164 108),Z7134,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3446⟩,⟨⟨(R u65 Z428 65),(R Z5179 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5835 u120 120),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u127 Z2439 127),Z7448,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3692⟩,⟨⟨Z679,Z5355,Z679,Z679⟩,⟨Z1818,Z6774,Z1818,Z1818⟩,⟨Z2675,Z7754,Z2675,Z2675⟩,Z3881⟩,⟨⟨Z921,(R Z5524 u93 93),Z921,Z921⟩,⟨Z1973,Z6903,Z1973,Z1973⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4954 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5568 u93 93) u112 112),Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z6980 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨Z293,(R (R Z5094 u84 84) u91 91),Z293,Z293⟩,⟨(R u121 Z1270 121),(R Z5758 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z7216,Z2233,Z2233⟩,Z3531⟩,⟨⟨(R Z488 u76 76),(R (R Z5228 u93 93) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1729,Z6046,Z1729,Z1729⟩,⟨(R u121 Z2550 121),(R Z7550 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3752⟩,⟨⟨(R u12 Z759 12),Z5395,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1867 u116 116),Z6808,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z2744 u54 54) u61 61),(R Z4258 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5015,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5664,Z1038,Z1038⟩,⟨(R (R Z2077 u112 112) u120 120),Z7054,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3328⟩,⟨⟨(R u7 Z337 7),(R Z5134 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1340 u94 94),Z5781,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7273,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u12 Z549 12),(R Z5278 u112 112),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1756,Z6718,Z1756,Z1756⟩,⟨Z2611,Z7613,Z2611,Z2611⟩,Z3789⟩,⟨⟨(R u65 Z851 65),(R (R Z5447 u91 91) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z6857,Z1914,Z1914⟩,(R u126 Z2816 126),Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5689 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z7090,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3385⟩,⟨⟨(R u71 Z370 71),(R (R Z5165 u84 84) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u12 Z1410 12),(R Z5811 u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 Z2391 126),Z7372,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5317 u91 91),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1791,Z6750,Z1791,Z1791⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7721 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3840⟩,⟨⟨Z899,(R (R Z5485 u91 91) u120 120),Z899,Z899⟩,⟨Z1956,Z6888,Z1956,Z1956⟩,Z2884,Z4614⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5071 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5729 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2175 108),(R Z7156 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3458⟩,⟨⟨Z440,(R Z5185 u84 84),Z440,Z440⟩,⟨(R u1 Z1669 1),(R Z5841 u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u64 Z2462 64),Z7469,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3708⟩,⟨⟨Z689,(R Z5360 u120 120),Z689,Z689⟩,⟨Z1824,Z6782,Z1824,Z1824⟩,⟨Z2679,(R Z7768 u116 116),Z2679,Z2679⟩,Z4082⟩,⟨⟨Z940,(R Z5528 u93 93),Z940,Z940⟩,⟨Z1977,Z6909,Z1977,Z1977⟩,(R u121 Z2961 121),(R (R Z4918 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5540 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1990 7),Z6924,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z247,(R Z5078 u84 84),Z247,Z247⟩,⟨Z1183,(R (R Z5735 u112 112) u120 120),Z1183,Z1183⟩,⟨Z2204,Z7194,Z2204,Z2204⟩,Z3498⟩,⟨⟨(R u12 Z456 12),Z5198,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u65 Z1695 65),(R Z5848 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z7496,Z2507,Z2507⟩,Z3716⟩,⟨⟨(R Z701 u94 94),(R Z5375 u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1834,(R Z6791 u116 116),Z1834,Z1834⟩,⟨Z2684,Z7809,Z2684,Z2684⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4967 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,(R Z5579 u93 93),Z985,Z985⟩,⟨Z2030,(R Z6999 u116 116),Z2030,Z2030⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z298 u69 69),(R (R Z5103 u84 84) u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5765 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2282 108),(R Z7225 u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3550⟩,⟨⟨Z493,Z5250,Z493,Z493⟩,⟨Z1741,(R Z6394 u116 116),Z1741,Z1741⟩,⟨Z2570,Z7583,Z2570,Z2570⟩,Z3760⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z5401 u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1893,Z6818,Z1893,Z1893⟩,Z2761,Z4294⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5021,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5670,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7069,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3352⟩,⟨⟨(R u7 Z343 7),(R (R Z5145 u84 84) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1365,(R Z5793 u120 120),Z1365,Z1365⟩,⟨Z2334,(R Z7290 u116 116),Z2334,Z2334⟩,Z3595⟩,⟨⟨(R u12 Z560 12),Z5290,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1761,Z6726,Z1761,Z1761⟩,⟨Z2623,Z7637,Z2623,Z2623⟩,Z3805⟩,⟨⟨Z864,(R Z5462 u91 91),Z864,Z864⟩,⟨(R Z1923 u69 69),(R Z6867 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2832,Z4490⟩⟩,⟨⟨⟨Z141,(R Z5057 u84 84),Z141,Z141⟩,⟨Z1114,Z5696,Z1114,Z1114⟩,⟨Z2131,Z7104,Z2131,Z2131⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R Z5170 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5820 u112 112) u120 120),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2402,Z7403,Z2402,Z2402⟩,Z3665⟩,⟨⟨Z653,(R Z5325 u91 91),Z653,Z653⟩,⟨Z1802,Z6756,Z1802,Z1802⟩,⟨Z2668,Z7742,Z2668,Z2668⟩,Z3861⟩,⟨⟨(R Z911 u84 84),(R (R Z5496 u91 91) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1962,Z6894,Z1962,Z1962⟩,Z2897,(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4940,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R (R Z5552 u93 93) u112 112),Z973,Z973⟩,⟨(R u7 Z1996 7),Z6938,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z270,(R Z5082 u84 84),Z270,Z270⟩,⟨(R Z1207 u32 32),Z5741,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2216 108),Z7203,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3509⟩,⟨⟨Z473,(R (R Z5215 u91 91) u112 112),Z473,Z473⟩,⟨(R u65 Z1703 65),Z5858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z7512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3724⟩,⟨⟨(R u7 Z707 7),(R Z5379 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 Z1846 108),Z6796,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2690,(R Z7825 u116 116),Z2690,Z2690⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4995 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z5654,Z989,Z989⟩,⟨Z2047,Z7038,Z2047,Z2047⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z5113 u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1316,(R Z5770 u112 112),Z1316,Z1316⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R Z7246 u116 116),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,Z3566⟩,⟨⟨(R u12 Z503 12),(R Z5265 u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1749,(R Z6622 u116 116),Z1749,Z1749⟩,⟨(R (R Z2585 u54 54) u58 58),Z7591,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u1 Z823 1),(R Z5412 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z6836,Z1898,Z1898⟩,(R Z2769 u125 125),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5033 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5681,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z7075,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨(R u71 Z363 71),(R Z5151 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u12 Z1397 12),(R (R Z5799 u112 112) u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2344 u125 125),(R Z7305 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3632⟩,⟨⟨(R (R u12 Z572 12) u44 44),(R Z5296 u112 112),(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨Z1765,Z6733,Z1765,Z1765⟩,⟨Z2637,(R Z7671 u116 116),Z2637,Z2637⟩,Z3823⟩,⟨⟨Z879,(R Z5471 u91 91),Z879,Z879⟩,⟨Z1931,(R Z6876 u116 116),Z1931,Z1931⟩,(R Z2850 u63 63),Z4558⟩⟩,⟨⟨⟨Z164,(R Z5063 u84 84),Z164,Z164⟩,⟨(R Z1123 u94 94),(R Z5705 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7130,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3439⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5175 u84 84) u112 112) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5829 u120 120),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2426 u63 63),Z7418,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3689⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5338 u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1815,(R Z6762 u116 116),Z1815,Z1815⟩,⟨Z2672,Z7749,Z2672,Z2672⟩,Z3866⟩,⟨⟨Z915,(R (R Z5506 u91 91) u120 120),Z915,Z915⟩,⟨Z1969,(R Z6899 u116 116),Z1969,Z1969⟩,(R u57 Z2945 57),(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4948,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,(R Z5564 u93 93),Z977,Z977⟩,⟨(R u71 Z2012 71),Z6960,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z289,(R (R (R Z5088 u84 84) u91 91) u93 93),Z289,Z289⟩,⟨(R u57 Z1239 57),Z5748,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2222 108),Z7210,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3519⟩,⟨⟨Z485,(R Z5223 u93 93),Z485,Z485⟩,⟨Z1723,(R Z5869 u120 120),Z1723,Z1723⟩,⟨(R u121 Z2544 121),(R Z7529 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3738⟩,⟨⟨(R u7 Z720 7),(R Z5387 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 Z1855 108),Z6803,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7846 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5009 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,Z5658,Z996,Z996⟩,⟨Z2055,Z7043,Z2055,Z2055⟩,Z3319⟩,⟨⟨Z334,(R (R Z5131 u84 84) u112 112),Z334,Z334⟩,⟨(R Z1336 u94 94),(R Z5776 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7266,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3572⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z5271,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1753,Z6715,Z1753,Z1753⟩,⟨(R Z2607 u116 116),Z7596,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3783⟩,⟨⟨(R u65 Z845 65),(R (R Z5429 u91 91) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,Z6843,Z1903,Z1903⟩,(R u126 Z2806 126),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5039 u112 112) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5685,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z7083,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3380⟩,⟨⟨(R u71 Z367 71),(R (R Z5158 u84 84) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u12 Z1404 12),Z5805,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u126 Z2380 126),(R Z7351 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩,⟨⟨Z621,Z5308,Z621,Z621⟩,⟨Z1787,Z6741,Z1787,Z1787⟩,⟨Z2655,(R Z7695 u116 116),Z2655,Z2655⟩,Z3833⟩,⟨⟨Z888,(R (R Z5478 u91 91) u120 120),Z888,Z888⟩,⟨Z1952,Z6885,Z1952,Z1952⟩,(R u127 Z2865 127),Z4590⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5067 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1128 u94 94),(R Z5722 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 Z2166 108),(R Z7135 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3451⟩,⟨⟨(R u65 Z430 65),(R (R Z5180 u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R Z5838 u112 112),Z1659,Z1659⟩,⟨(R u127 Z2441 127),Z7461,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3694⟩,⟨⟨Z680,(R Z5356 u112 112),Z680,Z680⟩,⟨Z1819,(R Z6777 u116 116),Z1819,Z1819⟩,⟨Z2676,(R Z7757 u116 116),Z2676,Z2676⟩,Z3911⟩,⟨⟨Z924,(R (R Z5525 u93 93) u112 112),Z924,Z924⟩,⟨Z1974,Z6904,Z1974,Z1974⟩,(R u121 Z2951 121),(R (R Z4914 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4956 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,(R (R (R Z5569 u93 93) u112 112) u120 120),Z981,Z981⟩,⟨(R u71 Z2019 71),(R Z6990 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z294 u69 69),(R (R (R Z5095 u84 84) u91 91) u112 112),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1271 121),Z5759,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u123 123),Z7217,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3534⟩,⟨⟨(R Z489 u76 76),(R Z5229 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1732,(R Z6286 u116 116),Z1732,Z1732⟩,⟨(R u121 Z2551 121),(R Z7559 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3753⟩,⟨⟨(R u12 Z769 12),(R Z5397 u112 112),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,Z2748,Z4266⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5016,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5665 u112 112),Z1046,Z1046⟩,⟨(R Z2078 u112 112),Z7058,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3337⟩,⟨⟨(R u7 Z338 7),(R (R Z5135 u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1349,(R Z5783 u120 120),Z1349,Z1349⟩,⟨Z2323,(R Z7276 u116 116),Z2323,Z2323⟩,Z3589⟩,⟨⟨(R u12 Z551 12),(R Z5282 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1757,Z6719,Z1757,Z1757⟩,⟨(R Z2612 u116 116),(R Z7616 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3792⟩,⟨⟨(R u65 Z853 65),(R Z5449 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u69 69),Z6858,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2818 126),Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5048 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5690 u112 112) u120 120),Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z7093 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386⟩,⟨⟨Z386,(R Z5166 u84 84),Z386,Z386⟩,⟨(R u12 Z1414 12),Z5812,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u126 Z2393 126),(R Z7375 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3651⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5320 u91 91) u112 112),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1794,Z6751,Z1794,Z1794⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7725 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3841⟩,⟨⟨Z907,(R Z5486 u91 91),Z907,Z907⟩,⟨Z1957,Z6889,Z1957,Z1957⟩,Z2885,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5073 u84 84) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5730,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2177 108),(R Z7165 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3469⟩,⟨⟨(R u12 Z444 12),(R (R Z5187 u84 84) u120 120),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u1 Z1672 1),(R Z5843 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z7472 u116 116),Z2463,Z2463⟩,Z3710⟩,⟨⟨Z691,(R Z5366 u112 112),Z691,Z691⟩,⟨Z1825,Z6785,Z1825,Z1825⟩,⟨Z2680,Z7798,Z2680,Z2680⟩,Z4086⟩,⟨⟨Z941,(R (R Z5529 u93 93) u120 120),Z941,Z941⟩,⟨(R u7 Z1981 7),Z6911,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121),(R Z4919 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4934 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R Z5544 u93 93) u112 112),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u7 Z1992 7),Z6925,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z267,(R Z5079 u84 84),Z267,Z267⟩,⟨Z1195,(R Z5736 u112 112),Z1195,Z1195⟩,⟨Z2207,Z7197,Z2207,Z2207⟩,Z3501⟩,⟨⟨Z459,(R Z5201 u112 112),Z459,Z459⟩,⟨(R u65 Z1698 65),(R (R Z5850 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z7498,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩,⟨⟨(R Z702 u94 94),Z5376,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1837,Z6793,Z1837,Z1837⟩,⟨Z2685,(R Z7810 u116 116),Z2685,Z2685⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4976 u93 93) u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z986,(R Z5582 u93 93),Z986,Z986⟩,⟨Z2041,Z7011,Z2041,Z2041⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z5106 u84 84) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1312 u58 58),Z5766,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),Z7227,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,Z3551⟩,⟨⟨(R u12 Z497 12),(R Z5251 u112 112),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1743,Z6410,Z1743,Z1743⟩,⟨Z2576,(R Z7586 u116 116),Z2576,Z2576⟩,Z3762⟩,⟨⟨Z811,(R Z5405 u120 120),Z811,Z811⟩,⟨Z1894,Z6824,Z1894,Z1894⟩,Z2764,(R (R Z4314 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5022 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5673 u112 112),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2083,Z7071,Z2083,Z2083⟩,Z3353⟩,⟨⟨(R u7 Z344 7),(R Z5146 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1366 u31 31),Z5794,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2336,Z7293,Z2336,Z2336⟩,Z3596⟩,⟨⟨(R (R u12 Z569 12) u44 44),(R Z5292 u112 112),(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨Z1762,(R Z6729 u116 116),Z1762,Z1762⟩,⟨Z2630,(R Z7641 u116 116),Z2630,Z2630⟩,Z3806⟩,⟨⟨Z868,(R Z5465 u91 91),Z868,Z868⟩,⟨Z1924,Z6869,Z1924,Z1924⟩,Z2838,Z4494⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5058 u84 84) u91 91),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1115,(R Z5699 u120 120),Z1115,Z1115⟩,⟨Z2136,(R Z7105 u116 116),Z2136,Z2136⟩,Z3427⟩,⟨⟨(R u65 Z415 65),(R (R Z5172 u84 84) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5821 u112 112),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2408,(R Z7409 u116 116),Z2408,Z2408⟩,Z3670⟩,⟨⟨Z654,(R Z5328 u93 93),Z654,Z654⟩,⟨Z1805,Z6757,Z1805,Z1805⟩,⟨Z2669,Z7743,Z2669,Z2669⟩,Z3862⟩,⟨⟨(R Z912 u84 84),(R Z5497 u91 91),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1965,Z6895,Z1965,Z1965⟩,(R u57 Z2939 57),(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4945 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z974,(R (R Z5556 u93 93) u120 120),Z974,Z974⟩,⟨(R u7 Z1997 7),Z6939,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z285,(R Z5083 u84 84),Z285,Z285⟩,⟨(R u96 Z1222 96),(R Z5744 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u108 Z2217 108),Z7204,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3512⟩,⟨⟨Z476,(R Z5216 u91 91),Z476,Z476⟩,⟨(R u65 Z1704 65),(R Z5860 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z7517,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3733⟩,⟨⟨(R u7 Z710 7),Z5380,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1848,Z6798,Z1848,Z1848⟩,⟨Z2691,Z7826,Z2691,Z2691⟩,(R (R Z4177 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4997,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,Z5655,Z990,Z990⟩,⟨Z2052,Z7039,Z2052,Z2052⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z322 71),(R Z5127 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1317,(R (R Z5771 u112 112) u120 120),Z1317,Z1317⟩,⟨Z2295,Z7252,Z2295,Z2295⟩,Z3568⟩,⟨⟨Z519,Z5266,Z519,Z519⟩,⟨Z1750,(R Z6666 u116 116),Z1750,Z1750⟩,⟨(R (R Z2586 u54 54) u58 58),Z7592,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u1 Z830 1),(R Z5415 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1899,(R Z6837 u116 116),Z1899,Z1899⟩,(R Z2770 u125 125),(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5034,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5682,Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z7077,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3373⟩,⟨⟨(R u71 Z364 71),(R (R Z5154 u84 84) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1398,(R Z5800 u112 112),Z1398,Z1398⟩,⟨(R Z2345 u125 125),Z7320,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3633⟩,⟨⟨Z599,(R Z5300 u120 120),Z599,Z599⟩,⟨Z1771,Z6734,Z1771,Z1771⟩,⟨Z2638,Z7673,Z2638,Z2638⟩,Z3824⟩,⟨⟨Z880,(R Z5473 u91 91),Z880,Z880⟩,⟨Z1937,(R Z6881 u116 116),Z1937,Z1937⟩,(R Z2851 u63 63),(R Z4562 u112 112)⟩⟩,⟨⟨⟨Z180,(R Z5064 u84 84),Z180,Z180⟩,⟨(R Z1124 u94 94),(R Z5710 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7131,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3441⟩,⟨⟨(R u65 Z424 65),(R (R Z5176 u84 84) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5830,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2427 u63 63),(R Z7421 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3690⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5352,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1816,Z6764,Z1816,Z1816⟩,⟨Z2673,(R Z7752 u116 116),Z2673,Z2673⟩,Z3868⟩,⟨⟨(R Z916 u84 84),(R Z5521 u93 93),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1971,Z6900,Z1971,Z1971⟩,(R u57 Z2946 57),(R Z4905 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4949 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,(R (R Z5566 u93 93) u112 112),Z978,Z978⟩,⟨(R u71 Z2013 71),Z6961,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071⟩,⟨⟨Z290,(R (R Z5090 u84 84) u91 91),Z290,Z290⟩,⟨(R u57 Z1242 57),(R Z5750 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2224 108),(R Z7213 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3524⟩,⟨⟨Z486,(R Z5225 u93 93),Z486,Z486⟩,⟨Z1724,Z5990,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z7541,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨(R u7 Z723 7),(R Z5390 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1859 108),(R Z6804 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7848 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4245⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5010,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5660 u120 120),Z1023,Z1023⟩,⟨Z2057,Z7048,Z2057,Z2057⟩,Z3323⟩,⟨⟨(R u7 Z335 7),(R Z5132 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1337 u94 94),Z5777,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7267,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3574⟩,⟨⟨(R u12 Z547 12),(R Z5274 u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1754,Z6716,Z1754,Z1754⟩,⟨(R Z2608 u116 116),Z7607,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3784⟩,⟨⟨(R u65 Z847 65),(R Z5443 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R Z6846 u116 116),Z1905,Z1905⟩,(R u126 Z2807 126),(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5040 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5687 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z7084,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨(R u71 Z368 71),(R (R Z5162 u84 84) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u12 Z1408 12),(R Z5808 u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u126 Z2382 126),Z7357,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨Z632,(R Z5310 u120 120),Z632,Z632⟩,⟨Z1788,Z6743,Z1788,Z1788⟩,⟨Z2658,Z7707,Z2658,Z2658⟩,Z3835⟩,⟨⟨Z895,(R Z5479 u91 91),Z895,Z895⟩,⟨Z1953,Z6886,Z1953,Z1953⟩,(R u127 Z2868 127),(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5069 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5723,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z7150 u116 116),Z2171,Z2171⟩,Z3454⟩,⟨⟨(R u65 Z431 65),(R Z5181 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R Z5839 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),Z7463,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3696⟩,⟨⟨Z683,Z5357,Z683,Z683⟩,⟨Z1821,Z6779,Z1821,Z1821⟩,⟨Z2677,(R Z7761 u116 116),Z2677,Z2677⟩,(R Z3915 u91 91)⟩,⟨⟨Z926,(R Z5526 u93 93),Z926,Z926⟩,⟨Z1975,Z6905,Z1975,Z1975⟩,(R u121 Z2952 121),(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4959 u91 91) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R (R Z5570 u93 93) u112 112),Z982,Z982⟩,⟨(R u71 Z2021 71),Z6993,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z295 u69 69),(R (R Z5096 u84 84) u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5761 u112 112),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u108 Z2270 108),Z7219,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3545⟩,⟨⟨(R Z490 u76 76),(R Z5231 u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1734,Z6362,Z1734,Z1734⟩,⟨Z2556,(R Z7564 u116 116),Z2556,Z2556⟩,Z3754⟩,⟨⟨(R u12 Z771 12),(R Z5398 u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1873,Z6813,Z1873,Z1873⟩,Z2755,Z4274⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5017,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,Z5666,Z1049,Z1049⟩,⟨(R Z2079 u120 120),Z7060,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3339⟩,⟨⟨(R u7 Z340 7),(R Z5136 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1362 u31 31),Z5784,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2325,Z7278,Z2325,Z2325⟩,Z3591⟩,⟨⟨(R u12 Z552 12),Z5283,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1758,Z6720,Z1758,Z1758⟩,⟨Z2613,(R Z7625 u116 116),Z2613,Z2613⟩,Z3799⟩,⟨⟨(R u65 Z854 65),(R (R Z5451 u91 91) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u69 69),Z6860,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2821 u120 120),Z4482⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5691 u112 112),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z7096,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388⟩,⟨⟨Z387,(R Z5167 u84 84),Z387,Z387⟩,⟨(R u96 Z1433 96),(R Z5814 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2394 126),(R Z7390 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3656⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5321 u91 91),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1796,Z6752,Z1796,Z1796⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7730 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3854⟩,⟨⟨Z908,(R (R Z5488 u91 91) u112 112),Z908,Z908⟩,⟨Z1959,Z6890,Z1959,Z1959⟩,Z2888,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5074 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5732 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R Z7186 u116 116),Z2180,Z2180⟩,Z3472⟩,⟨⟨(R u12 Z452 12),(R Z5188 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u65 Z1689 65),(R (R Z5844 u112 112) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2464 64),(R Z7481 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3712⟩,⟨⟨Z693,(R Z5370 u120 120),Z693,Z693⟩,⟨Z1828,Z6786,Z1828,Z1828⟩,⟨Z2681,(R Z7801 u116 116),Z2681,Z2681⟩,Z4102⟩,⟨⟨Z942,(R Z5530 u93 93),Z942,Z942⟩,⟨(R u7 Z1984 7),Z6912,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121),Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4935,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,(R (R Z5548 u93 93) u120 120),Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z6930 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z268,(R Z5080 u84 84),Z268,Z268⟩,⟨(R Z1203 u32 32),Z5738,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u44 44),(R Z7200 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3505⟩,⟨⟨Z465,(R Z5205 u120 120),Z465,Z465⟩,⟨(R u65 Z1700 65),(R Z5854 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z7499 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩,⟨⟨(R Z703 u94 94),Z5377,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1844 u44 44),Z6794,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2686,(R Z7815 u116 116),Z2686,Z2686⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4977 u93 93),Z35,Z35⟩,⟨Z987,(R (R Z5584 u93 93) u120 120),Z987,Z987⟩,⟨Z2042,(R Z7025 u116 116),Z2042,Z2042⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5768 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z7232,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,Z3563⟩,⟨⟨(R u12 Z499 12),(R Z5255 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1744,Z6494,Z1744,Z1744⟩,⟨(R (R Z2581 u54 54) u58 58),Z7589,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u1 Z814 1),Z5406,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,(R Z6827 u116 116),Z1895,Z1895⟩,(R Z2766 u125 125),(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5026 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5677 u120 120),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u57 Z2086 57),Z7072,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨(R u71 Z361 71),(R Z5149 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1394,(R Z5796 u112 112),Z1394,Z1394⟩,⟨Z2339,Z7299,Z2339,Z2339⟩,Z3613⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R Z5293 u112 112),(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨Z1763,Z6731,Z1763,Z1763⟩,⟨Z2632,(R Z7650 u116 116),Z2632,Z2632⟩,Z3818⟩,⟨⟨Z875,(R (R Z5466 u91 91) u112 112),Z875,Z875⟩,⟨Z1925,(R Z6872 u116 116),Z1925,Z1925⟩,Z2848,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5059 u84 84) u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1118,Z5700,Z1118,Z1118⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7107,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3433⟩,⟨⟨(R u65 Z418 65),(R (R Z5173 u84 84) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5825 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,Z7412,Z2423,Z2423⟩,Z3671⟩,⟨⟨Z657,(R (R Z5333 u93 93) u112 112),Z657,Z657⟩,⟨Z1813,Z6759,Z1813,Z1813⟩,⟨Z2670,(R Z7746 u116 116),Z2670,Z2670⟩,Z3863⟩,⟨⟨(R Z913 u84 84),(R Z5501 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1966,Z6896,Z1966,Z1966⟩,(R u57 Z2940 57),(R Z4699 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4946,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z975,(R Z5557 u93 93),Z975,Z975⟩,⟨(R u71 Z2007 71),(R Z6957 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z287,(R (R Z5085 u84 84) u120 120),Z287,Z287⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5745,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u108 Z2219 108),Z7205,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3515⟩,⟨⟨Z483,(R (R Z5219 u91 91) u120 120),Z483,Z483⟩,⟨Z1706,Z5864,Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R Z7520 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨(R u7 Z714 7),Z5382,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 Z1849 108),Z6799,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2719,(R Z7830 u116 116),Z2719,Z2719⟩,(R (R Z4178 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4999 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R Z5656 u112 112),Z992,Z992⟩,⟨Z2053,Z7040,Z2053,Z2053⟩,Z3317⟩,⟨⟨(R u71 Z329 71),(R Z5128 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1322,(R Z5772 u112 112),Z1322,Z1322⟩,⟨Z2310,(R Z7255 u116 116),Z2310,Z2310⟩,Z3569⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z5269,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1751,(R Z6702 u116 116),Z1751,Z1751⟩,⟨Z2596,Z7594,Z2596,Z2596⟩,Z3780⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5424 u91 91) u93 93) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,Z6840,Z1900,Z1900⟩,(R Z2771 u125 125),(R Z4350 u91 91)⟩⟩,⟨⟨⟨Z87,(R Z5036 u112 112),Z87,Z87⟩,⟨Z1079,Z5683,Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R Z7080 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3375⟩,⟨⟨(R u71 Z365 71),(R Z5155 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u12 Z1402 12),Z5802,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2346 u125 125),Z7322,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3635⟩,⟨⟨Z609,Z5301,Z609,Z609⟩,⟨Z1773,Z6735,Z1773,Z1773⟩,⟨Z2651,(R Z7676 u116 116),Z2651,Z2651⟩,Z3825⟩,⟨⟨Z882,(R (R Z5474 u91 91) u112 112),Z882,Z882⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6883 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2862 127),Z4566⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5065 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R Z5714 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2163 108),Z7132,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3445⟩,⟨⟨(R u65 Z427 65),(R Z5178 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1649 96),(R Z5832 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2438,(R Z7442 u116 116),Z2438,Z2438⟩,Z3691⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5353,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1817,Z6771,Z1817,Z1817⟩,⟨Z2674,Z7753,Z2674,Z2674⟩,Z3875⟩,⟨⟨Z917,(R Z5522 u93 93),Z917,Z917⟩,⟨Z1972,Z6901,Z1972,Z1972⟩,(R u57 Z2947 57),(R Z4909 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4950,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,(R (R Z5567 u93 93) u112 112),Z979,Z979⟩,⟨(R u71 Z2016 71),(R Z6969 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 Z3089 64)⟩,⟨⟨Z291,(R (R Z5091 u84 84) u91 91),Z291,Z291⟩,⟨(R u57 Z1248 57),(R Z5754 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z7215,Z2226,Z2226⟩,Z3527⟩,⟨⟨(R Z487 u76 76),(R Z5227 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1726,Z6030,Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z7544 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩,⟨⟨Z758,(R Z5394 u120 120),Z758,Z758⟩,⟨(R u108 Z1862 108),Z6807,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z2743 u54 54) u61 61),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5014 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,Z5661,Z1032,Z1032⟩,⟨Z2069,(R Z7051 u116 116),Z2069,Z2069⟩,Z3326⟩,⟨⟨(R u7 Z336 7),(R Z5133 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1339 u94 94),(R Z5780 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7270 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3577⟩,⟨⟨(R u12 Z548 12),Z5275,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1755,Z6717,Z1755,Z1755⟩,⟨(R Z2610 u116 116),(R Z7610 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3786⟩,⟨⟨(R u65 Z849 65),(R Z5444 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,Z6856,Z1908,Z1908⟩,(R u126 Z2815 126),(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5044 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5688 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z7087,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨(R u71 Z369 71),(R Z5163 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1409,Z5809,Z1409,Z1409⟩,⟨(R u126 Z2384 126),(R Z7360 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3647⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5315 u91 91),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1790,(R Z6746 u116 116),Z1790,Z1790⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7710 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3837⟩,⟨⟨Z897,(R (R Z5481 u91 91) u112 112),Z897,Z897⟩,⟨Z1955,Z6887,Z1955,Z1955⟩,(R (R Z2874 u87 87) u120 120),Z4602⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5070 u84 84) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5725 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2173 108),Z7153,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3456⟩,⟨⟨Z436,(R (R Z5184 u84 84) u120 120),Z436,Z436⟩,⟨(R u1 Z1666 1),(R (R Z5840 u112 112) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7466 u116 116),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3707⟩,⟨⟨Z687,Z5358,Z687,Z687⟩,⟨Z1822,Z6780,Z1822,Z1822⟩,⟨Z2678,(R Z7766 u116 116),Z2678,Z2678⟩,Z4058⟩,⟨⟨Z938,(R Z5527 u93 93),Z938,Z938⟩,⟨Z1976,Z6906,Z1976,Z1976⟩,(R u121 Z2953 121),(R Z4917 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4963 u91 91) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R Z5574 u93 93) u120 120),Z983,Z983⟩,⟨(R u71 Z2022 71),Z6995,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z296 u69 69),(R (R (R Z5099 u84 84) u91 91) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1288,Z5762,Z1288,Z1288⟩,⟨(R u108 Z2271 108),Z7222,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3546⟩,⟨⟨Z491,(R Z5233 u93 93),Z491,Z491⟩,⟨Z1735,Z6370,Z1735,Z1735⟩,⟨Z2560,Z7568,Z2560,Z2560⟩,Z3756⟩,⟨⟨(R Z782 u32 32),(R Z5399 u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1879,Z6815,Z1879,Z1879⟩,Z2757,Z4278⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5018 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,Z5667,Z1056,Z1056⟩,⟨(R (R Z2080 u112 112) u120 120),Z7061,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3341⟩,⟨⟨(R u7 Z341 7),(R (R Z5141 u84 84) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u31 31),(R Z5786 u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2326,(R Z7281 u116 116),Z2326,Z2326⟩,Z3593⟩,⟨⟨(R u12 Z554 12),(R Z5285 u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1759,Z6723,Z1759,Z1759⟩,⟨Z2619,Z7626,Z2619,Z2619⟩,Z3801⟩,⟨⟨(R u65 Z856 65),(R (R Z5457 u91 91) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u69 69),(R Z6861 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2825,(R Z4485 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5693,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z7097,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R Z5168 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5817 u112 112),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R Z2396 u112 112),Z7398,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3661⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5322 u91 91),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1797,Z6753,Z1797,Z1797⟩,⟨(R Z2665 u123 123),(R Z7732 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3858⟩,⟨⟨Z909,(R (R (R Z5491 u91 91) u112 112) u120 120),Z909,Z909⟩,⟨Z1960,Z6891,Z1960,Z1960⟩,(R u64 Z2895 64),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5076 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5733 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z7189,Z2187,Z2187⟩,Z3489⟩,⟨⟨(R u12 Z453 12),(R (R Z5190 u84 84) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1692 65),(R Z5845 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2474 64),Z7490,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3713⟩,⟨⟨Z696,Z5371,Z696,Z696⟩,⟨Z1830,Z6788,Z1830,Z1830⟩,⟨Z2682,Z7803,Z2682,Z2682⟩,(R Z4126 u84 84)⟩,⟨⟨Z943,(R (R Z5535 u93 93) u112 112),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z6915 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28235 ok28235)
