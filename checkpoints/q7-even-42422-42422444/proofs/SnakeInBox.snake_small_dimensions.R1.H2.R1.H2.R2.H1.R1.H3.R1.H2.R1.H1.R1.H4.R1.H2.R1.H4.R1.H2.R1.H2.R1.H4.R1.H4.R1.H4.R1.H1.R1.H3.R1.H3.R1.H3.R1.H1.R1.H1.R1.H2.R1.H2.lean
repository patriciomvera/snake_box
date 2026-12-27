import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s12454 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 87965628399648) (lf 155659) (lf 155659)) (lf 136904298930389) (lf 3318163) (lf 125352782102592)) (node (node (lf 2617548835) (lf 855785088834060344) (lf 2617548835) (lf 2617548835)) (lf 61029942616103) (lf 1053928083168247836) (lf 138001057775636)) (node (lf 134153036562613) (lf 1859795) (lf 119861129461846) (lf 1130525564609478712)) (node (lf 15705145547) (lf 3293455) (lf 963870381587300406) (lf 118753161936908))) (node (node (node (lf 172051) (lf 855777391849848868) (lf 172051) (lf 172051)) (lf 14832853205) (lf 3219847) (lf 1117009264277127252)) (node (node (lf 90068884532267569981440010) (lf 972881979022819390) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 136905372803301) (lf 117659824472116) (lf 1130525562596212762)) (node (lf 16711622837) (lf 136905775456441) (lf 15301853284) (lf 134706147213382)) (node (lf 1835212) (lf 3490077) (lf 1008906380545622070) (lf 87965628104724))) (node (node (node (lf 50031738724379) (lf 127550328700964) (lf 50031738724379) (lf 50031738724379)) (lf 69825364418639) (lf 8633850931400998748188) (lf 1053965466563592288)) (node (node (lf 129754989985965) (lf 1044953867785797702) (lf 129754989985965) (lf 129754989985965)) (lf 15906480301) (lf 12214845494) (lf 138000118136868)) (node (lf 1564735) (lf 1941693) (lf 8043600170231632674868) (lf 118753161543692)) (node (lf 1098999269854716114) (lf 3244337) (lf 954865384040333370) (lf 720660605190799386))) (node (node (node (lf 120958896808090) (lf 972868784883286054) (lf 120958896808090) (lf 120958896808090)) (lf 6913040483) (lf 1008892084880932892) (lf 138000520839180)) (node (lf 16107577516) (lf 1085498367919587504) (lf 13690830920) (lf 1130500274902138922)) (node (lf 55531042054213) (lf 3187075) (lf 8855446060660679245876) (lf 972865486348091404)) (node (lf 135254830145746) (lf 3293511) (lf 112158642372672) (lf 765699900402073632)))) (node (node (node (node (lf 106507) (lf 972865486348402720) (lf 106507) (lf 106507)) (lf 1794139) (lf 3506533) (lf 131949851967552)) (node (node (lf 1324114368627269666) (lf 1044936275599589432) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 131407277777063) (lf 11543248940) (lf 134704670638100)) (node (lf 3825655847) (lf 2007253) (lf 128657222615126) (lf 1130514569895690302)) (node (lf 1679437) (lf 3227925) (lf 1035927976698970166) (lf 1071984262045827084))) (node (node (node (lf 1243022086335799314) (lf 96761587040292) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 15101305037) (lf 94568469331996) (lf 8486511197877514797142)) (node (node (lf 128655344107691) (lf 8191327250706466537534) (lf 128655344107691) (lf 128655344107691)) (lf 1630361895557480490) (lf 136351522422836) (lf 1130496975696117792)) (node (lf 1414164371814629402) (lf 1121531563521802424) (lf 16107159664) (lf 1103509466550960216)) (node (lf 5839167571) (lf 3244321) (lf 102259413745722) (lf 127550328438804))) (node (node (node (lf 120409073885339) (lf 828753595465138214) (lf 120409073885339) (lf 120409073885339)) (lf 15101321431) (lf 819740898383806492) (lf 1117024657439916144)) (node (node (lf 7449485359) (lf 1071984262045827142) (lf 7449485359) (lf 7449485359)) (lf 69826438324327) (lf 589888) (lf 16442228772)) (node (lf 69823216705591) (lf 69826438225983) (lf 98960878862388) (lf 84664811470860)) (node (lf 1761367) (lf 3473717) (lf 1026922978078392378) (lf 720660607472500762))) (node (node (node (lf 1826977) (lf 8560289140584953397286) (lf 1826977) (lf 1826977)) (lf 1876069) (lf 1116978477548503068) (lf 138002265882636)) (node (lf 3959873587) (lf 2023669) (lf 15435874376) (lf 1130525563669954602)) (node (lf 12027736546106405347394) (lf 3285391) (lf 1116991672091082804) (lf 4697915404)) (node (lf 66526426882133) (lf 3375445) (lf 981902372551442496) (lf 87965628137504)))) (node (node (node (node (lf 9887652997286160605194) (lf 8781695102167609573408) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 1558295504352788506) (lf 3285391) (lf 123153758814280)) (node (node (lf 1884327) (lf 1071957873766481976) (lf 1884327) (lf 1884327)) (lf 1108016365787996326) (lf 126455380754476) (lf 1130491477735243802)) (node (lf 1107986675685277862) (lf 8523800663) (lf 14630764634) (lf 16442245188)) (node (lf 15906480331) (lf 3277079) (lf 7896125297933001785398) (lf 84666958954516))) (node (node (node (lf 152837888065554) (lf 101159767834660) (lf 152837888065554) (lf 152837888065554)) (lf 14832738461) (lf 10469572636) (lf 8412724223781565628506)) (node (node (lf 26941055131661) (lf 118753161953348) (lf 26941055131661) (lf 26941055131661)) (lf 16175177963) (lf 12214403126) (lf 1130507970812559392)) (node (lf 9224218816401005428890) (lf 2056379) (lf 8043618180232095678508) (lf 87963077869580)) (node (lf 14698586323) (lf 3260711) (lf 1008908577555349562) (lf 104458168549396))) (node (node (node (lf 18143888236557) (lf 8191183122324250886182) (lf 18143888236557) (lf 18143888236557)) (lf 53332690018337) (lf 837755296893321244) (lf 137999044263948)) (node (node (lf 7449468967) (lf 8781695136252470034526) (lf 7449468967) (lf 7449468967)) (lf 16040935654) (lf 14630469696) (lf 1130507971215212582)) (node (lf 35738356228129) (lf 1040449) (lf 1053941275965259828) (lf 84666958954508)) (node (lf 5973401671) (lf 3506491) (lf 116553870278720) (lf 828746997589901338))) (node (node (node (lf 122058542678170) (lf 8781478938181588418608) (lf 122058542678170) (lf 122058542678170)) (lf 1603336999258325028) (lf 954848891365916700) (lf 138004682096652)) (node (lf 31339638464533) (lf 2007219) (lf 125358016593996) (lf 1130525564072607792)) (node (lf 57730333745223) (lf 3195149) (lf 7896044233139708969014) (lf 828753594659684364)) (node (lf 66526963769429) (lf 3539285) (lf 1008926169741606976) (lf 8560036935707285307424)))) (node (node (node (node (lf 1216014783430656010) (lf 855775192826560548) (lf 1216014783430656010) (lf 1216014783430656010)) (lf 9224371956933029675162) (lf 3506547) (lf 8486529206778466173004)) (node (node (lf 1400875) (lf 104458302816318) (lf 1400875) (lf 1400875)) (lf 62129454227529) (lf 12080119860) (lf 1130500273828397082)) (node (lf 66524279136309) (lf 16712130791) (lf 15033417824) (lf 134704670638150)) (node (lf 7449731147) (lf 3195163) (lf 8043744286519220420662) (lf 747685501624123412))) (node (node (node (lf 1777825) (lf 972881979022753828) (lf 1777825) (lf 1777825)) (lf 69825498701915) (lf 123155772080156) (lf 1026940570264436826)) (node (node (lf 1062952877965025450) (lf 1071984262045827140) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 16175177933) (lf 125356540198966) (lf 1103503965234642976)) (node (lf 12685107357) (lf 2007277) (lf 94566456229932) (lf 101158828015628)) (node (lf 1531272257522516036) (lf 3244331) (lf 1116994970222854202) (lf 118753161953300))) (node (node (node (lf 1279038238836817932) (lf 7969849215037097885734) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 15101321377) (lf 8633913981795782049820) (lf 16844619788)) (node (lf 11216124826914795126800) (lf 132507192074417) (lf 15704342592) (lf 1130525563401519142)) (node (lf 4765294659) (lf 925793) (lf 8486421107193269551156) (lf 828750296124751884)) (node (lf 122060287959250) (lf 3547567) (lf 8456306752) (lf 8560117997202043240474))) (node (node (node (lf 1297089471455658000) (lf 96761721421872) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 134156258156770) (lf 8486529180390187106332) (lf 137999446966292)) (node (lf 1387139475112755220) (lf 2023603) (lf 125358553464916) (lf 134702523007032)) (node (lf 58829979639883) (lf 3162383) (lf 8633913996089433210934) (lf 104458168549388)) (node (lf 14564384981) (lf 3473755) (lf 1080987063388209216) (lf 8560118000500578123808))))) (node (node (node (node (node (lf 548875) (lf 909815090625675296) (lf 548875) (lf 548875)) (lf 15101272277) (lf 3514795) (lf 126452293746752)) (node (node (lf 2886000675) (lf 855785088968278072) (lf 2886000675) (lf 2886000675)) (lf 57731273252903) (lf 1116978477951549468) (lf 138001460477972)) (node (lf 1499191) (lf 1728691) (lf 123159664394326) (lf 1103509464403476536)) (node (lf 128657491853515) (lf 3326223) (lf 981884780365217846) (lf 127550328700940))) (node (node (node (lf 1812111379) (lf 972870983906312228) (lf 1812111379) (lf 1812111379)) (lf 14832853197) (lf 3383707) (lf 8412697199984778100822)) (node (node (lf 129205167038635) (lf 999903577189695550) (lf 129205167038635) (lf 129205167038635)) (lf 131957033582820) (lf 119858847760436) (lf 1130534358689366042)) (node (lf 136351858475188) (lf 136904835801273) (lf 128658296356966) (lf 138004682096710)) (node (lf 1966284) (lf 3522845) (lf 1026920779055136822) (lf 972865486348091412))) (node (node (node (lf 10404224881745549475850) (lf 118753161953316) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 12913288357932668993614) (lf 810733699129049116) (lf 1080987064327864416)) (node (node (lf 3288719403) (lf 1071975465952673862) (lf 3288719403) (lf 3288719403)) (lf 8855504637150434525356) (lf 12482773050) (lf 134701985955876)) (node (lf 35738356244535) (lf 1810621) (lf 8264961099116549947444) (lf 122052099080204)) (node (lf 134154915848402) (lf 3309873) (lf 963872583295090746) (lf 6789122479731647971354))) (node (node (node (lf 120958896832669) (lf 999890383050162214) (lf 120958896832669) (lf 120958896832669)) (lf 7181475939) (lf 1116978477548437532) (lf 134702522892300)) (node (lf 1966257) (lf 811059) (lf 14227767368) (lf 1130507971483648042)) (node (lf 55531042086981) (lf 3195139) (lf 1008905281033994292) (lf 96760244764684)) (node (lf 1777753) (lf 3342663) (lf 1008922871206674496) (lf 792721498568949792)))) (node (node (node (node (lf 221195) (lf 999887084515278880) (lf 221195) (lf 221195)) (lf 52232909840411) (lf 3539301) (lf 136347898544192)) (node (node (lf 1324114369164197927) (lf 972878680487936056) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1108016365787996386) (lf 116559775957036) (lf 134705073340436)) (node (lf 4228309031) (lf 2007221) (lf 131955757547606) (lf 1130525565012131902)) (node (lf 42336231399437) (lf 3162391) (lf 1053942375476887606) (lf 747682203089190932))) (node (node (node (lf 1243039678521843730) (lf 909823886718533668) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 15101304989) (lf 98966515908636) (lf 1008923972731666518)) (node (node (lf 15704998059) (lf 8560262132181328658494) (lf 15704998059) (lf 15704998059)) (lf 131407411765419) (lf 12080627764) (lf 1103478676466827296)) (node (lf 103916399583387) (lf 1121530463204868280) (lf 16644030584) (lf 1130534363252768862)) (node (lf 6107603027) (lf 3277089) (lf 954865381221597242) (lf 828753594659684372))) (node (node (node (lf 14698373275) (lf 828753595599355942) (lf 14698373275) (lf 14698373275)) (lf 14967070935) (lf 7822239228152575868956) (lf 16441835532)) (node (node (lf 3154468903) (lf 8781695125257353756746) (lf 3154468903) (lf 3154468903)) (lf 69826438324303) (lf 13690830912) (lf 134704670638116)) (node (lf 11732417495893935570990) (lf 1040505) (lf 954862082686713908) (lf 765696601867108364)) (node (lf 5973401683) (lf 3506485) (lf 8634112156672061128762) (lf 7969714100451206758426))) (node (node (node (lf 1564827) (lf 8781650069469870669862) (lf 1564827) (lf 1564827)) (lf 57731139018789) (lf 85770363273244) (lf 134704670638092)) (node (lf 12550840499) (lf 2056437) (lf 16643981384) (lf 1130534359763107882)) (node (lf 12027736550504854511682) (lf 3318163) (lf 837769590544482358) (lf 118753161674764)) (node (lf 53332287348809) (lf 3424597) (lf 1008923970718318656) (lf 972865486348124192)))) (node (node (node (node (lf 9887797112474236461066) (lf 765703198936973348) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 122610379350219) (lf 3482023) (lf 8486457149184428113996)) (node (node (lf 15436529831) (lf 8560262128882793775160) (lf 15436529831) (lf 15436529831)) (lf 1108016365720846502) (lf 136350985551916) (lf 137999044345882)) (node (lf 1107989974220161190) (lf 7986798679) (lf 125359358771296) (lf 134704670638148)) (node (lf 129757137707210) (lf 3293463) (lf 8412634131997808754742) (lf 84667093172244))) (node (node (node (lf 18656968758) (lf 1044936275599491108) (lf 18656968758) (lf 18656968758)) (lf 8265136760400524181660) (lf 112160655638556) (lf 8486511200076538052698)) (node (node (lf 26941055082509) (lf 122052099489860) (lf 26941055082509) (lf 26941055082509)) (lf 15906726093) (lf 116560447045686) (lf 134700912377888)) (node (lf 9224227823600260169882) (lf 2056429) (lf 8633913990591875072044) (lf 2416082956)) (node (lf 14698602707) (lf 3309863) (lf 1026922976333267002) (lf 104458302767124))) (node (node (node (lf 15944730714125) (lf 8781478932684030279718) (lf 15944730714125) (lf 15944730714125)) (lf 6510338081) (lf 7527109337371195686940) (lf 134700912082956)) (node (lf 7449600047) (lf 1974385) (lf 15033172032) (lf 134701315047462)) (node (lf 35738356162593) (lf 991345) (lf 1080962874132135988) (lf 84667093172236)) (node (lf 6376054855) (lf 3522875) (lf 119852807815232) (lf 855768595756777498))) (node (node (node (lf 1318945) (lf 855780690787549232) (lf 1318945) (lf 1318945)) (lf 1603338648727093284) (lf 8486511165991677591580) (lf 134700509380628)) (node (lf 1387139475112869924) (lf 2056439) (lf 13691240524) (lf 1130534360165761072)) (node (lf 57730333745221) (lf 3244301) (lf 8043618185729653817398) (lf 101159767834636)) (node (lf 66526426865737) (lf 3359063) (lf 119855223881792) (lf 792721500045443104)))) (node (node (node (node (lf 2214731789) (lf 972868784883023908) (lf 2214731789) (lf 2214731789)) (lf 9224371956933029609626) (lf 3252619) (lf 1026932873683042380)) (node (node (lf 58827831894059) (lf 972881979022803006) (lf 58827831894059) (lf 58827831894059)) (lf 66527500738633) (lf 12080185396) (lf 1130504671874973722)) (node (lf 66524816023607) (lf 16712130775) (lf 126459138850916) (lf 134705073340486)) (node (lf 6375989319) (lf 3244315) (lf 963870384271835190) (lf 828750296124751892))) (node (node (node (lf 1777849) (lf 4698177572) (lf 1777849) (lf 1777849)) (lf 53332690001999) (lf 125354795368476) (lf 1035947769519194202)) (node (node (lf 129754184655018) (lf 1044946171204288582) (lf 129754184655018) (lf 129754184655018)) (lf 16175177901) (lf 126456051843126) (lf 1130525562998865952)) (node (lf 12685058221) (lf 2007261) (lf 9150593961442522431532) (lf 104457765552140)) (node (lf 1531272257522515988) (lf 3309867) (lf 102263037624378) (lf 122052099489812))) (node (node (node (lf 103364831715482) (lf 8560145025396877279270) (lf 103364831715482) (lf 103364831715482)) (lf 15101305049) (lf 837755301054070812) (lf 134701314785292)) (node (lf 91882494649641645491191824) (lf 16175194289) (lf 16107044928) (lf 1130531060959739942)) (node (lf 5033746499) (lf 925761) (lf 8265096207105371308084) (lf 855771894291628044)) (node (lf 1108007568621101266) (lf 3211591) (lf 963882476215304256) (lf 972862187813519386))) (node (node (node (lf 10625756967207516209168) (lf 972874282441408560) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 134156258181349) (lf 1026906485403975708) (lf 16441966612)) (node (lf 1098981675520925874) (lf 2056419) (lf 126458065109076) (lf 1130514569493037112)) (node (lf 99739700883462732043010058) (lf 3211535) (lf 837769594705231926) (lf 972881979022753804)) (node (lf 136904298930391) (lf 3490139) (lf 1117015860944044096) (lf 855771894694527008))))) (node (node (node (node (node (lf 286739) (lf 972865486348386336) (lf 286739) (lf 286739)) (lf 16711885013) (lf 3375461) (lf 128651317035072)) (node (node (lf 55528894341157) (lf 101159767932984) (lf 55528894341157) (lf 55528894341157)) (lf 61029808136231) (lf 98967589650476) (lf 16442228756)) (node (lf 34638441930791) (lf 2040053) (lf 125358687682646) (lf 138001460527166)) (node (lf 128657491853515) (lf 3178773) (lf 1008906378532094006) (lf 118753161953292))) (node (node (node (lf 221203) (lf 828759092217905188) (lf 221203) (lf 221203)) (lf 14832853149) (lf 524299) (lf 8486484176279750525014)) (node (node (lf 15704883371) (lf 1044939574134489150) (lf 15704883371) (lf 15704883371)) (lf 136355549880548) (lf 123157382692916) (lf 134700912115744)) (node (lf 1531963) (lf 1121531563521933528) (lf 15436071014) (lf 1130525565817438282)) (node (lf 1966304) (lf 3178785) (lf 1035927978309894198) (lf 96760244764692))) (node (node (node (lf 10404368996933625331722) (lf 999910174259494948) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 123710025195735) (lf 8264952078723155656732) (lf 1117015861346893920)) (node (node (lf 3288719399) (lf 1044957166320730182) (lf 3288719399) (lf 3288719399)) (lf 1957999) (lf 123157785346106) (lf 134702522892324)) (node (lf 69823350956091) (lf 1126034063100707004) (lf 837768491032854580) (lf 127550328307724)) (node (lf 134155184283858) (lf 3375413) (lf 981886981804605498) (lf 7010483408616565243930))) (node (node (node (lf 1319067) (lf 8560199068592405823526) (lf 1319067) (lf 1319067)) (lf 15504023779) (lf 85770363207708) (lf 138001460477964)) (node (lf 3691421747) (lf 679987) (lf 15033172040) (lf 138000118366250)) (node (lf 56630687899719) (lf 3219847) (lf 1026919679543509044) (lf 101158828146700)) (node (lf 53332287348821) (lf 3195211) (lf 1117009263874179136) (lf 855771894291660832)))) (node (node (node (node (lf 352267) (lf 1044923081460072480) (lf 352267) (lf 352267)) (lf 1558297154224275530) (lf 3359079) (lf 1035940071326974024)) (node (node (lf 10847144912193109418018) (lf 999900278654812216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1071984270166999206) (lf 117659287601196) (lf 134706147213332)) (node (lf 9076653869361651925158) (lf 2023543) (lf 14362329174) (lf 1130531062570352702)) (node (lf 182524098199620) (lf 3211543) (lf 100064014368822) (lf 828746997589819412))) (node (node (node (lf 18656706578) (lf 972874282441244708) (lf 18656706578) (lf 18656706578)) (lf 14832804045) (lf 100066027552796) (lf 1026938371241181270)) (node (node (lf 1417261) (lf 8781623061066245931070) (lf 1417261) (lf 1417261)) (lf 9224444023324234498250) (lf 102266795671606) (lf 1130500274231050272)) (node (lf 9224227824150620029082) (lf 2056427) (lf 819749694476828716) (lf 1130534363923857512)) (node (lf 6107619411) (lf 3162407) (lf 963872580610555962) (lf 855775192826560532))) (node (node (node (lf 119859250954395) (lf 7453313359374526644262) (lf 119859250954395) (lf 119859250954395)) (lf 123160269373654) (lf 8486322014807327686684) (lf 16844488716)) (node (node (lf 4228243499) (lf 8560289168072744091736) (lf 4228243499) (lf 4228243499)) (lf 132507192090855) (lf 14227767360) (lf 1130496976098770982)) (node (lf 12819316918) (lf 1040497) (lf 981883680853590068) (lf 828746997589819404)) (node (lf 52232775721031) (lf 3522869) (lf 1035930177333149754) (lf 747682203089272858))) (node (node (node (lf 1826971) (lf 828759093157494832) (lf 1826971) (lf 1826971)) (lf 1603338648727339076) (lf 7896161312436369653788) (lf 138003608223756)) (node (lf 12550856883) (lf 2007267) (lf 1032264) (lf 1130507971886301232)) (node (lf 48933166964805) (lf 3350935) (lf 837769591081353270) (lf 127550328438796)) (node (lf 66526963769431) (lf 3473749) (lf 1035945568885194816) (lf 1044923081459793952)))) (node (node (node (node (lf 9887797121270329483274) (lf 792724797103849508) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 122610245066955) (lf 3359091) (lf 963882478899740748)) (node (node (lf 15436529831) (lf 8560289150480558047288) (lf 15436529831) (lf 15436529831)) (lf 1908841) (lf 11543756844) (lf 1130494776270176282)) (node (lf 1515577) (lf 7986798647) (lf 126458870415456) (lf 134705744511044)) (node (lf 5302214727) (lf 3326231) (lf 8486421108292781178934) (lf 972862187813158932))) (node (node (node (lf 152837888065554) (lf 1071957873766367268) (lf 152837888065554) (lf 152837888065554)) (lf 1826911) (lf 116558702215196) (lf 9150593986731289870426)) (node (node (lf 103915728511147) (lf 130849266253892) (lf 103915728511147) (lf 103915728511147)) (lf 15906726061) (lf 117659958689846) (lf 1130514567882424352)) (node (lf 12685107381) (lf 2056413) (lf 1008900880973955116) (lf 91262015406092)) (node (lf 1744981) (lf 3326247) (lf 1035930175722225722) (lf 1044939574134423572))) (node (node (node (lf 18143888187405) (lf 855775193229410342) (lf 18143888187405) (lf 18143888187405)) (lf 15101321437) (lf 7822257242551085383708) (lf 137999446966284)) (node (lf 62126769446957) (lf 16175194349) (lf 15301640256) (lf 137999849930790)) (node (lf 4362592289) (lf 991329) (lf 1116991671687970868) (lf 972862187813158924)) (node (lf 103367511432038939215151174) (lf 3277119) (lf 123151745351744) (lf 972862187813240858))) (node (node (node (lf 53330676293661) (lf 855780690921766960) (lf 53330676293661) (lf 53330676293661)) (lf 1099008067021611234) (lf 9150593952646429409308) (lf 137999044263956)) (node (lf 1387139475112869908) (lf 2023651) (lf 117661971955796) (lf 1130507972423172152)) (node (lf 1663051) (lf 3260685) (lf 8412553067204515938358) (lf 1044936275599491084)) (node (lf 66526963769417) (lf 3359067) (lf 1026943867054456896) (lf 7969786161343779700768)))) (node (node (node (node (lf 3288473613) (lf 792726996127137828) (lf 3288473613) (lf 3288473613)) (lf 9224362949183415074970) (lf 3449251) (lf 9150593983432754987092)) (node (node (lf 90067113590792198824411146) (lf 1044939574134472766) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 66528037642313) (lf 112162266251316) (lf 1130507970409906202)) (node (lf 66524816023605) (lf 16712130743) (lf 131956697071716) (lf 134705744511046)) (node (lf 7449731143) (lf 3277083) (lf 8486484158687564480566) (lf 855771894291628052))) (node (node (node (lf 14497022112) (lf 111055641018404) (lf 14497022112) (lf 14497022112)) (lf 69825498701911) (lf 136349911810076) (lf 1026943868799320160)) (node (node (lf 1062952877965025450) (lf 1071967769371164742) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 15906676941) (lf 128655075131446) (lf 1103509462792863776)) (node (lf 12684992669) (lf 2007229) (lf 1008900882987483180) (lf 4563566604)) (node (lf 1531270608053633044) (lf 3178801) (lf 102263037689914) (lf 999917870841004052))) (node (node (node (lf 120957017759898) (lf 8781505954281794551846) (lf 120957017759898) (lf 120957017759898)) (lf 15101272225) (lf 85766739329052) (lf 137999849668620)) (node (lf 11216124835161333678096) (lf 16175177961) (lf 16643981376) (lf 1103512761730449446)) (node (lf 46734412161093) (lf 794689) (lf 8265123228703135580212) (lf 87965493886988)) (node (lf 135254427492562) (lf 3227975) (lf 1008918473160097856) (lf 999883785980395546))) (node (node (node (lf 1843361) (lf 972874282441424944) (lf 1843361) (lf 1843361)) (lf 1892455) (lf 8634112140179386712092) (lf 134701314785300)) (node (lf 1098981675520925874) (lf 2056403) (lf 136353669906516) (lf 1103500668310323256)) (node (lf 129207314784459) (lf 3244303) (lf 100060390490166) (lf 4698177548)) (node (lf 15101272279) (lf 3539291) (lf 123153758814272) (lf 855771894828744736))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1044923081460056096) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 16711950553) (lf 3457381) (lf 1117024657037197376)) (node (node (lf 1324087980348203042) (lf 999900278654795832) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 108203214782563847118798918) (lf 100067101294636) (lf 16442245140)) (node (lf 4228325431) (lf 2007269) (lf 126458199326806) (lf 138001460543550)) (node (lf 15705260235) (lf 3195157) (lf 1026920777310011446) (lf 1044953867785797644))) (node (node (node (lf 46732801187861) (lf 855780690384781348) (lf 46732801187861) (lf 46732801187861)) (lf 15101305045) (lf 1032203) (lf 8412724221582542372950)) (node (node (lf 128655344107691) (lf 1071961172301365310) (lf 128655344107691) (lf 128655344107691)) (lf 61030076604459) (lf 126455917625396) (lf 1130494776672829472)) (node (lf 34638576050203) (lf 1121531563521933496) (lf 15704506474) (lf 1130534361910591562)) (node (lf 1728595) (lf 3211553) (lf 1053942376819408950) (lf 104457765683220))) (node (node (node (lf 12550643867) (lf 1044946171204288548) (lf 12550643867) (lf 12550643867)) (lf 15101321435) (lf 6863008536317934354460) (lf 1035953267077333092)) (node (node (lf 4228259887) (lf 1071978764487606342) (lf 4228259887) (lf 4228259887)) (lf 69826572574827) (lf 12483280954) (lf 138001460477988)) (node (lf 69823350956087) (lf 8523735103) (lf 8264979113515059462196) (lf 130849265844236)) (node (lf 134155184308437) (lf 3424565) (lf 9150593969139103825978) (lf 720660607338283034))) (node (node (node (lf 1564833) (lf 8781559997477323096102) (lf 1564833) (lf 1564833)) (lf 15772459235) (lf 954848888547246108) (lf 16442228748)) (node (lf 3959857203) (lf 1666396739890462770) (lf 15301640264) (lf 1130514568553513002)) (node (lf 12027664488512367419458) (lf 3252619) (lf 1053941277307781172) (lf 104457765683212)) (node (lf 48934106603593) (lf 3457357) (lf 116556688949312) (lf 87965493919776)))) (node (node (node (node (lf 614411) (lf 8560262115688654241824) (lf 614411) (lf 614411)) (lf 1558297154224275482) (lf 3457387) (lf 1035944469373550664)) (node (node (lf 1491111) (lf 1044936275599605816) (lf 1491111) (lf 1491111)) (lf 1108013067185963174) (lf 123156845821996) (lf 1103469879971020826)) (node (lf 1107989974287311026) (lf 8523800679) (lf 123159932829786) (lf 1130534361105285182)) (node (lf 14832738507) (lf 3227927) (lf 100064014434358) (lf 855768595756695572))) (node (node (node (lf 18656968722) (lf 855785088431357988) (lf 18656968722) (lf 18656968722)) (lf 14832803997) (lf 10469507100) (lf 1035945570495938646)) (node (node (lf 26941055131685) (lf 8781695118660283990078) (lf 26941055131685) (lf 26941055131685)) (lf 9224435015574619766954) (lf 12214337590) (lf 1103483074513403936)) (node (lf 9224227824150619963546) (lf 2056411) (lf 837764092986343468) (lf 84664140333068)) (node (lf 14430150867) (lf 3227943) (lf 981886979388473402) (lf 1044936275599491092))) (node (node (node (lf 18143888236565) (lf 7969822193439333613606) (lf 18143888236565) (lf 18143888236565)) (lf 1843297) (lf 819740902544556060) (lf 134700509380620)) (node (node (lf 4228243495) (lf 8781695132953935151192) (lf 4228243495) (lf 4228243495)) (lf 16108085482) (lf 14362001472) (lf 1130500274633703462)) (node (lf 35738356228145) (lf 1040481) (lf 1008905279020466228) (lf 855768595756695564)) (node (lf 6376071255) (lf 3359035) (lf 1053944575842664506) (lf 792718200034066458))) (node (node (node (lf 1827007) (lf 8560118009296671146032) (lf 1827007) (lf 1827007)) (lf 1603338648727339044) (lf 8486457122796149047324) (lf 134705744510988)) (node (lf 1482805) (lf 2007251) (lf 116561923440716) (lf 1130514568956166192)) (node (lf 57729259987013) (lf 3178765) (lf 7822257256844736544822) (lf 130849265975308)) (node (lf 53332287332425) (lf 3490133) (lf 117656200593472) (lf 6789149504627947126816)))) (node (node (node (node (lf 647215) (lf 828753594659684388) (lf 647215) (lf 647215)) (lf 122610245001371) (lf 3424627) (lf 1008918475173527628)) (node (node (lf 15436529831) (lf 8781695115361749106744) (lf 15436529831) (lf 15436529831)) (lf 57731273498697) (lf 100067638165556) (lf 1130496975293464602)) (node (lf 35737953558581) (lf 7986667575) (lf 136354475212896) (lf 138002265882694)) (node (lf 6375989323) (lf 3162395) (lf 954863185017077814) (lf 87963346403348))) (node (node (node (lf 1515681) (lf 104458168549412) (lf 1515681) (lf 1515681)) (lf 53332690034775) (lf 117658213859356) (lf 1008926171754922074)) (node (node (lf 103365905588394) (lf 999917870841004100) (lf 103365905588394) (lf 103365905588394)) (lf 16175177957) (lf 123157516910646) (lf 1103500666699710496)) (node (lf 12685107373) (lf 2056381) (lf 1116987273641459756) (lf 96760244633612)) (node (lf 48933972254741) (lf 3195179) (lf 1053944574500143162) (lf 111055641018388))) (node (node (node (lf 1279039888305635348) (lf 855775193363628070) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 15101321433) (lf 8043618171436002656284) (lf 16441966604)) (node (lf 11215908654132681342992) (lf 16175194345) (lf 15435874368) (lf 1130514568285077542)) (node (lf 35737953509409) (lf 991297) (lf 98964502741044) (lf 87963346403340)) (node (lf 1108007568621101266) (lf 3350935) (lf 136347495497792) (lf 6789149501329412243482))) (node (node (node (lf 1297071879269613584) (lf 7969849220534656024624) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 134155989721314) (lf 1008892086894460956) (lf 134700912082964)) (node (lf 1387137825643986964) (lf 2023635) (lf 123159530176596) (lf 134702522990648)) (node (lf 58829979623499) (lf 3293453) (lf 8486340043499488362550) (lf 1071957873766367244)) (node (lf 136903762043093) (lf 3440987) (lf 1053965465221333056) (lf 828750297064472608)))) (node (node (node (node (lf 3288604689) (lf 828755793682972708) (lf 3288604689) (lf 3288604689)) (lf 15101305051) (lf 3187075) (lf 1008922873220038740)) (node (node (lf 90068884478223274941366282) (lf 1071961172301348926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 136905372803303) (lf 116560312827956) (lf 1130514567479771162)) (node (lf 16711622839) (lf 2039929) (lf 136354743648356) (lf 138004279394374)) (node (lf 16175079629) (lf 3440925) (lf 981884782781349942) (lf 87965493886996))) (node (node (node (lf 1269787) (lf 118753161936932) (lf 1269787) (lf 1269787)) (lf 69825364451415) (lf 10470015004) (lf 1035951068054077536)) (node (node (lf 129754989961386) (lf 999917870841004102) (lf 129754989961386) (lf 129754989961386)) (lf 15906676909) (lf 136351656640566) (lf 1130534359092019232)) (node (lf 851282596235411612) (lf 1941725) (lf 1116987274044571692) (lf 4697784332)) (node (lf 1531272257522401300) (lf 3211569) (lf 9150539925943575281722) (lf 1071984262045827092))) (node (node (node (lf 990895282853224602) (lf 909818389160575014) (lf 990895282853224602) (lf 990895282853224602)) (lf 1013431976714764448) (lf 954848888547180572) (lf 138000118136844)) (node (lf 1450156) (lf 16175145137) (lf 1032256) (lf 1130534359494672422)) (node (lf 55530505183301) (lf 3162371) (lf 8412724202890844700724) (lf 87965628104716)) (node (lf 135254830153943) (lf 3260743) (lf 1026932871938015296) (lf 747685501624156192))) (node (node (node (lf 15100813469) (lf 999895880608301104) (lf 15100813469) (lf 15100813469)) (lf 61029942616135) (lf 1035913684658733084) (lf 134702522892308)) (node (lf 134152768102578) (lf 2056371) (lf 14228111444) (lf 1103503966845255736)) (node (lf 14631403723) (lf 3260687) (lf 954863182198341686) (lf 111055641018380)) (node (lf 16711885015) (lf 3162463) (lf 1035953265466703936) (lf 7969849211738563002400))))))
set_option maxRecDepth 524288 in
private def p12454 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54c00f88f702f223920a5c2ff05e6044c36786f30b6e055405040bd85fe0bcc089891d065a0cc416c80bd0d4e1aa435f810b0af102f62cf800b02a6007c47b817900320dfc20883d502960a9c05e86cc82971b7c375810b02950b661968331122a241c1f140bd821602861a3858c813b01441a3846481170d3c2324035865a0cc4055829305fe0bcc19682d104fa022c36b86e7077601a408980350e49022e0458069052611341c9857a81170cdc14982ff05e60cb416881130b3e09f448e800b066a0ccc19880bd00be022c09382d9013a1a9c297865c813b0e9404183b3075e100420d83810772028404e8179016223a400c42d985fe0bcc08983310d9e1ab42db82d90cc1022e48e86e10d9a1aa40a9801f0216022a298c20b12450eee35a86e70dde0cdc19983310cd10e4e0938293123a002c19b832f06660cb419880bd072602c400e85310a66082c0bc86d90032020c1dd457b80d215ce1c186f0889b0e0c374444786fe00621cec1130b050e4e3368383841600dc1b1c2ff05e604342cf4293865a0cc414988f90156195216cc051088d00d60858025019e0cbc1988127010615cc2bd808d047e00d41d9429380160b641c188db05261c24368809b0e0e173c0ad8285004a1994003836308420dec1ed8019073a006c35d429385e60b6417d829305fe0cc41c986d70e4e1c5c372439385b20bcc17f832d0662044c1c98069089a02ac17982fb05260cb4198859911c2042c36a86cd0db6049c15385ca889b0bcc17d8293066e0cd419783310dbe1c8c470810b0e5a0a0c2bb859d0082017c226439385fe0bcc08982d905f60a4c470892d07251b96089810b0aee16940a285888b330cb419886e50af3049c2bc439385e60bec149832f07261b7c36a86d90db6082c13f859c87270bf417981e1065e0e4c2ce85990e3e246c391439384161cac38f892a806b10041c98034925b167c105810b0db12496223814708a11b9637582fb05e61b94149892512570d1c2d248e185be238415149298dae041437d4927832a1c1a48ac6ef0dc20a9c379490f921e245437049258dd60a14366492385fe0bcc089859e8b07054c2c1459f8b3e160a490c32d059d247e05386e287cb10841f2436980320da40174579854e15e2387c70f11e61b92387c1950e1d247606380cf0d9d1c3e47986e68b9709fc2e5409b81361c3a334c669017a14be058852e9237074c395491986ba17ca48bc1d3005d195626c86550d4524460a180768d77244438580670d750e0e1c18723032a1c9a297c153024e14ba48ac90f018e1b8a489c0af0d8d236e46d80d101a61b4246dc6df019e1c3a06ec0ad014d022e19682d1059e09f416980dd01150b6619682cf05a20bec17982d9051d037646d80dc922301a403786b08b8b0cc426084ad828a12b22d7c25d03b5167e19783310b3e050c0a385c48b070cbc19885830be605242d748f9865a23e20a5c1270295173e19683310106173a487c0cd01861bb2486c15301b9167e19783310b3e05142b9490b815a037a2dbc10b0dd9162e012800d024e042c021890506d60e6a1f1c58b0b6d0eee1c0809d08020eea1ebc3d707c5242616c80e2920f1b8409386ec920b00940164903824e0272480c2370c79159e006809c8aa3159c1a8855091ff0dac1d44377877610041bb48fd85be038a47dc063009923e616d82ce8c830d7432044d9865a149c1a884d881cf039c07a467981ce04a22e7c0ab0dc5162e19683310b1619e42e748f7865a0cc42db858b865a162c0a181490c09162e19685a7028a162a33cc1470af119d638481990e1d195634b82a70d3d193632a86750c9a013c328467580aa014433a46558cf21a44029865491d3007c32a46c18662047c0a646598d82196432f48e388360eba360c0b301621b021e7c423079d1c7e14082850e3d196605786588e2f1b5c142871686e310841b8467185ce23a42024481803a02cc06c4061866e0cd403043838332067438b436d87c600641b6838287870df400c43bf88360f721d2c08301110e760ad81d302d5036e06d80188733004406b839186e210841df438b86d20062065c0cb00310dae20d838e86d30e3c20d837c8197032c1bf40db8702036c1b583c286cf002c006869686cb107c1c5436188220e72065c369072200b204dc67100ce1afc00d8009066e0cd447986eb00de01ac39586a300be014401288e3065a0d9c00c80cb0dbe023c081802d07160e341b08365074a0e6403c8045008608e404d848091eb10841cc48f386620cb405548f1874a01e21b3c02506cd23be012801906cf0de41bd837d06c20d941b383a507320e3c03c8045046e00ba476c39108220ec2475c3a7070f10841c348e988461052473c36b0765239606b8019077a107c1bc48e383361c8a470c33305f60bac13c48df8082015a07ec13901d70c14075812101f9105e0d581ba87f7105c17343eb883a0faa1e8c20f02520fec20183d087eb0fa41f9c42307e90f1e182829f064907560ea83e908460fca097c331014a04ba1cfc39f083a0f1a46ec1a9037121ee3c080b310f5236e1d6841f077904c6198813091b30f7c46bc41107211ef618d824c8b771ef40e887ba87ff107c1ff45b98a7204dc2dd45378a6e04dc2dc432b860a0caa2e7c32d0662173a0efc1df05ee076246ac2550689234e118813d0689) (q (ReplayFast.packedGroup 6 0x108e21183510c81108e21185f68853045c07a4423869e1812210c64306a217e220fc07500ad10761a585e488370d741a785568833155420ac34b0aad0c9600d832486db066c1b64011803e0042200c01b05d50eee11183ba86f301fc1bc417b819a05ea1c7c2f703850a76200838f0f950a6614c829d0a3d104e0b1816109c1005e00b808711da00ca208c081019e021a207c4290876021421543bf845604f41df440d8b0216140f2857e86db002c0e6836d02cd004602a8010880f06ac0dc40b5816a037a12dc25b0689100e46c816a880301540278754802302cc00843fb82c2079c45843ef80aa006c009439b80560abc1cd42eb80aa0baa1f3c0b300290f8e0408086877f0aec1a2429187be0efc46b83c3000200ba146c29105ea0a321eec3dd0f92014c3af43dd80aa013c3a9415b8216033c1be400f82b6003a139c08504e50f66130826c87ab047c05743d3863a02ba1e6c3c710d2218c13f886a878f0f1c4628281118d0f1e141828511a10dee09e837a877b04d41a24377826e04b20b3c15902da059a1b0c08101a20222093c12701620d84021800506ed0d861b0837500210dde061837683c306cc0f043bb82fa064a1b3c36708150ee610280ae876f041c40c43b3840e02ba0e3c1c704f606e21d7c79b0f1a014439c43ad84de0eae10e83c881eb039407a43a59042042c40943a382ee08321d0c0f5073b0a9c1f8439782161f321c9c39707261e74029875a872f0e5c3e24399863602ba1cbc78f00aa1d3a1c9c04f00a21cea1c7c0530ec10e2e18d81ff015d0e2627c84ef02be138a1c2c1af03b9001e040800681c30b7c070435386a60e141a683510c0d0e16324835b0c150d4e1a9834b06ae18221c1c26304e10dde058801106ee159a1c0c36106ea004a1bfc021004a1cba1bec38b00650dee11880628437086c2024379840e08ac12f4367854e03ca06ec1b101b90d960d780e2821b0bd40864363826e0d1202cc02700b10d7e13a83f88553098c15443478356084219ac22302d10ca600d8327006b00d41b2836e864f01540084325802203c403c42ff87ee083217ec1ab041900a6011802885f70acc0cc426786ca23c20aac26702a90bae03c801301e30dc41d3402981e200a2173c27503190b66158819880ef0d7403b42cf860a0d120e2c365070903660db802a817707141e240b781760d0405b40d781b20d6c06b42cb803a02cc16540a182a60282165c009073105ee00689028087002c021401580120052022c00b008900460048010801f003c0bd40138012004a163c41d07f50abe20d8388800f107c00342ad87b20f4a153c3d907990a4e1ec83a284f7100c1f7427988060e8213bc413081d09d620983e6843b104c20341c58846071210dc4230819086620883aa838f106417341c5882a0b9a003c35f000d03ae09a80ea81ff0c2c07f412d866204b20e1c30506490706197821883330cb41574179865e086a0b4c32f04390556183827482970c1c13d4133860e09da086c30704f1040618481c681f70c240e140e38612070206ec3090389036e19682ac817b0c2c08040b9860a0c9a057c305065102a61988132814f0c641e3405d8016008c027804280b701741a1805a8143018447f807681370ee420d838f00c3042c482405f883e0e5a01ac0210059006600c806500320cdc19a832f066223ea00cc019014200d434c869d05fe0bcc01b869b029e043c08384ae806b1a74348869902a61a644798697066e0ccc34980b9015e122200cc03505fe0bcc00c810f011d006601b88f306ce0cdc199832d0142017c38486ed0dc6006404d82a700c202e432c864d0881006637686b1003e23cc487832d124e1c1c0ad801906fa106c1ee82cf05a20b5c13e870d02d205bc382409d8c6e0d442f8405f814223cc1dd80a1014e02a447986e10dd61aa40a986a9066e0cd402f809d0cbd029e05088f3121e0d9c19682cf05a6029c054c127066a0cbc199832d06620184326819308ae11640bb8452814f1b84354870f003e00641bc841f077a2432050c8f9006a0bec17980e305be027e1458090806b027c034809f006a0a4c35086990d2a1a7417f82f305fa00dc086869b06c6053c082858d047e08e42c085af0b09027e01a869f001e0a4c34e891d0d320cb4198869102a6007c04f86550d46066406e88e4813f1a7426c82ff05e6027c0bc839c813f003c04f82d31241027e00f8153065a0cc406d80ad013e029c34b409f8162194201ac0350e12027c03486d1066e0bac19782ff05e61c2c1058037021a1bd436380fb0d0603c40848540813f00d414987090016028433a86ed0d62007c36880c500320dec21083b70136027c05486e2813f031404182a71226027a054c33706660cb419880c10151028637686b1003e1b44062832d06621b1c040892105a60b4413e8089075a107c1de80d9015a02bc48f4035817a01a405e803505260bfc17980a10dde1c9c3928349006e043437d8929029e1632050c0bd006a0a4c17f82f3029615cc29886d9006e0434380814f020a02820a5c3830e5502f601a8293123a002c17f82f3065a0cc405e86d70dde1c9c35a8153003e044c47b810b0ad6163409382cb058e1b9c06e80da817b0a4c01a82ff05e60cb41988113017a029c0a586a70d7e042c2e280a0829702b417f82f30226167c48e800b0296) (ReplayFast.packedGroup 6 0x35a2afc0550a3d155630185b502921622116c22d020114fe10081c28a7b14f443288bb050a232a29ec53d10be09fc433453d85060a0445e453b8a761a3c02a864e8a77014c02786528a7314e4029804f0eb914e63a880550f8d14c6298873e8a5714ac39a45358e821e5402887a28a671e44028879e8a631e8402887928a571e2c02887988a3f1d64027874c8a0305b40db8466845f147c11784a880f701ec3b640f1900e203c0b6880c80f71fb43d48841108e062c00d805507de03c403d42eb80360bac3d2412981d204a2006c00d00161d2a270c7ad0f4e1ec43d987b504d60a0c28d42af8fca20e43e9802301b20abc1d4807900361d9a19ac17d066903d601380f489bb0a14140888e898f073c22b44c38336059a01ac03507dd12b612b81a087cf074c42843bb803a0f9a159c2b307750c9e00d832689470c7408f83b28237002c477409982360262073c02701cd0e0e09d8344830b0e0c43b81570ffd049e00e81268033061400c42cd859a02aa101c07f0406097c1f6c06d00b50d2e1f6857906960fb224ec4a302ee127208dc3310272046a249c06f0259115e010802e8847080c0804409828a15b2203c4c1098e050c26f43f587ea12b425743f98bca05142df43f5828e0524261411d823a12921f6c4ab081214aa1edc34f09a50f560a281470ae107d60fa85d70bca07bc2fd41f583ea07cc0f885d48707053c0a887f486b308f411c850085ff16ac0a4857e858f08ac16742c3856a0cb41a24231895614c426f411d8a66134a08cc119023a12a208dc22b0689046608c811a832306441a2422f810a124a106c1ab035217a20d7c87b107d06361a884cc825f0d4426840998132150207ec3f3097d02ee18c84e0813b0e740de409989ba13640c6823101fa026413b809d089a114c05d822f035d02ee1fc8359084610840d5816302ee0e0c20283f3041a08d407b816302ee20f204cc0fd0462063418284dd02720cc404c822f068a0b0c097842307f20274126844d02ee03dc05d80ed86a2146205dc5eb0bfa0b9411f8844813303f4118818d027204bc211842107f202740d58177017603b418e809903c60f5205dc263089a027405d83510bd6161411f82c6817702ec2fe418d860a137409c8331069e0d740c6822f068a0bfc161812f0be61784211817701fa06bc1a7835d0a72155c04285f308ae093411b80f710890bfe0c6822f02720cc417f418d86ba0d3c1188421031a04bc118c139066208c417fc18106b10b1e11282fe817718dc29e82630b4218ac2b1808501ca06b418b80bb06cd09de0d9831b07b508960728317058d060615c82ce825f012409c812f044a01240c0817884eb058413a84be81e70214079409982ee058c20383f507da00fc13b8099026113762a08359054206e21fcc5dd06a2185a154c11709a5063621182a90bc206342ec43eb8352071a1edc1ff03b90b9e0b288c0856f0e1c1ed427587ee0fac203426585ce0fe2099c265026506e615b814a831b06ac0bb81ef02ba06e40c6827507d912fe0d5820e8237125c08d849883eb178c0fa85d0823b12fc08b84dc8233047408c84ae8a67047428b44838fd6054c4164477805623ac03c447582ee06320d7c1af03ee038a097c06f025d116615d836281ef03dc0c343a18472159a07bc0f7074208840d8856088a702142474429847e189a204c11d09bd0f261ae84748743154c0c042ef81da02a2172c08509110aa648c863681ef03dc0c3409981320aa20dfc3a1037d08762aa840881ef03dc15c81808383081c05341bb89320d4425540f781ee11640c040f381ca03ca07bc181033e03dc2a082a1029503e60ff831b038503de0c0822301ee03e40cf808b8376022c23041bb86a20d7423b40f9866204e402481c081ef060407b819f084503de241818108a6088c29f855f01f208741778085033e009c0dd80f701ca16341a78584843b0d441ae853b010a067c1ae8351004e159421440f984c6009c2c182ef010a154c18e80f9033e06ee1e4821d0706058429a834f0ba903e607c80f7022a0b9405780b903c60a540dd853304dd14d61e4821d070605842ec42ef8662049417782cf0b720d3c0cf853485df067c177458386a20d740cf85188acb0f2410e838302c218422afc19f09b114fe18f85528a77067c29e44e1853e02e2181c30301510d9e072811701e509c6042826101ca045c1b38270843f087c16742ef8a7e0d3c29d41c183820bbc1a244638aca0d3c2af4357804e118c1ab84e08af715cc295857986a213722b9c3570696137a2aac27b037d10a61a884290b41120e2aa818088c7120c1a884628ad304dc05f4555826e0cc4111855486c70cc41b14567847a188a2b0c20501c515561a283050aa7067c2a0441d8aa60d4420e45538bce0d5c31045418a820d561aa8357069617f22a0c54106a20d7432245418c160d3c2fd44158a820d5c20a45418ad20d442aa453384f61022298c11709810fd60d5834707ea06e2297c23f0c5113be11b88be89c30d2c2324353860a0d4a26cc4d906a20d7431e44d98c020d3c2fa44198832106e20d83510ac511660cf842188420d441ae861e8843178c1a785e686b30d641ad835d08410d661ac834f069a17e21acc60906b217f222bc5ef069e17aa229c19f089b106c2b183510a9d11061ad835d0ac110ae2a783590aa5))) (q (ReplayFast.packedGroup 6 0x1cf4135803389ce05bc39f403180de1cf43a181590122074c13e84030065005e0838081019e021c1d888e311ae0f0c000802c800b00dc00287450e7e00e43a0817100ce1cec39c8017020e12c200bc0390e821cfc39e810303a203c41ca83d7098601a43a140058e7e00143a3801712121cda00bc11900621cd401c87410e7a04fc0628733021202041f18017076a0f5c0b34031800a1d1c1448090800b04640ce873d00721d040b383df07c2235c47380370e72055439a80d1050a04240468005006105560198103011d0446088828507c2239c1b0411983a2046209fc0370e71046601c874082270ae41704111850a05640ce816a821f0f041d740e98aaa17340a185a4819b168c30081430b91031e0638587029216ca063c147028a15d2061c555028e05142bb409f813e20740638820813f030c0668826805303a4182830b0052048c08c86af013e00e40f4409f86160c140148119024603a4357867f0056073c03486fe805303a417482f1005200dc01d86770d6e027c01581cf022601bc35c4029805203a435782e905e2043a014c02905d20bc401e810f80ce043a014c10301d20ba41788039021e1a9433b806b0d1e14ec48281c5005103a6074810306160c1408c812300e60cec19e867f00c604fa074c0e9013f0bb417482df05b6027a074c0ad01d219f4194865a81d302b4074815506520ba41788305061600ec08881190cfd055617482f1060a0c2c01d81110232198a074c0ad01d207b2078c1d1006503a616f80f105b60ba417880e9022601bc035818d03a20554015801b0c9505560e8802b0d1a1a14345867301a20db2074c2e905da0a3c0aa80e883db19ac1948688827f0b7c0788309061604fa0aac15509d107a6182830b0246046437e41e580560c140f2829b03d2145a0f2c305061207940f684fc831b1c64343855f005505560aa828105061c820aac6dd04fe1b4a09fc43109c503c609f815505da0ba417882db05161c5438881710e2600ec0784155860a0c2c09181190ded04fe17682e905e204fc07482db05161c74048816d0e5200ec088413f860a0c2c0b7813f0246046437c413f82e605bc17682e905e21c6416d803b051603c6048811081d30c14185812302321c0a03ec07d04bd010e158832d060a010c1a288d5041a03a40e140ed8a4a0d4426b40e9882a088c0d040438086070c12b805e816b0d441ed40a18a320d7426f4097831a13fa02fc05f00f70d741a784de80bf03b4269404385620bd4106819f048e010c0bf8198808702d415882e105560c7418c8097041a01b4037825704b2093c07481550086017c078838707260f74050807b02e21322078c05b085e03c405087e70fd214043cb40a182a60282078c4e1055e20da050c82b10521d8c0c582ea80bf0a7441687eb1072206c3ea801f0141010e106825706560964158815500da016c090831d0632025c123806f033e093c18d80e9046a0c1402f80f1053a103c056831f008604fc192880f02de201209fc78102de1e1a021c87d11421f6c4048785003e010c00840f180b60d0c09f840f015a0d8c18f80f107a22264400877d059621e21e8c1b702e6112c22a845f02862292078c50102e203c41928782863f0f44235413f8a7206dc1c4405f80b60d0c182831f09c2017c22c840f053a0e1c29581d1021612d202fc05b049e04fc05684eb09da017c28f83f903ce0f5228fc2ff03ce133a02fc05f0813051c20444ed895213940f384ec89d71d0414e83250f4513962cb85c10286179a254c5c30b36050c2f742e586a206c624c82e509a903a6158832d036212a407441b1838614fc0fb824d034201b40d844a9841a080417b834301c5126e1a884d488a70d44257441d89920d4427643d186a21172106c2f70f7a0684036833481d30c141a2851f044e1ef202fc5d90afa17442d4845d0ba60524074820d00820f42021c02506e60dbc1ba836b00be086448289110085105610381ff04990a7614e853485830b0446943dd8eae1f040298796870f0f74298426b8e6609ac39e42bd80a201e20a5c2bd02950d5e15d82ce854b22d44648173118500ae01583050a8100ae015830506121072015c2a5005601fc1828356854b0c2c182841483e3114c289402b83e200ac0db8715005606dc35981b706760c1c19e830506720c2c152806305be1b241c38666887b0154207402b83e20c1c182849b00561af415282df0ca60cf418483390d560304059848a805710f4015438780aa0304207402b85360c14184802108ae0e341c3802b00ea07d224dc6a50042115c1c683870cae0154015443d849e10f435284a90cad10f60f1833b04be093c0f88307060a10f424d84e505be0a92272c66f0953006c23bc05508ed126e19d8307067a0ce418580630182103c036853a887b0c1c18283090d7a1acc152819f07110a6e18484f6849319c41364089818a02220f9c07d0492097a0f8c29b087a07cc0f884a905360c2c218c49b004e10c2254c56109c910f6182829b061612a4013843d09d607bc28b856180fe0cec19e806285370c1c182830909f213f414d84e28abf07440e7871a892701b424942cb82a6031c16541b183620cd228fc309065e08841a24477804211da1fcc147028a0fe4251856e83ab23740d481d4874706b41d143c18abe147c02987c281af02cc00e88e30782) (q (ReplayFast.packedGroup 6 0x10203cc24f00f2036603287ee80f31eac00d805500f20ea4029c36b004101163d5824f0046014c06c884f04ba1fbc09f83a711ea0114104817e81b31eac0118849001a0adc06c40218042245a107c1890341083602a826708ad080e08b849e834706841df81a283db20d443880b30eed071e0f681b0823f0a842bd40d7823e21f2044c1cf10c1020604080d7011101860e380610c59051e30d8593028e177a0e3c061038d06460c7819083fb0fd420340d5891a133c06a850a83f7019c1bb41f183e213520fcc38f01f50006000829d02da0e1a0eac16503a907de2bd84a300bd07d6294835109b507ce18783110a0d0236012808c83e313340b084c883db0d740bd41e1869e05ea0e2c085052e0712094c269019a058c09441db914a0a1442d412982be183a07ac3ab04e5036e09480da813b009c04e80f48137028c04d8165018507661a180c083ab05740ea41c582ca0712000c5390a6600020b8c89902e2226a0e9c8ab02de22820e6c7fd10ea055c44141c584c20a1c10d826e82930a0413f8856814712a4051814907aa16b2018c0310389051627282ff028a051c2b741c98c2a16440a385da8217042c2d341c7920218e2018c0310c7608dc31741c5806218fa0dfc1bf05020a0c44841bf909609fc429419b833614520dec89110a60a0c44b41b588da11bc0b28466817f0cdc19988f3017d035e06280d6819f0624067406187420182074c04b02d1030e06180e8806300c411c852e8367009c0df419b86ba135a030c0610c6106661a082e082870cfc170409b828615f40a1809b0b51050e0ed81430812163a068c1a9062609840e3405980b2034206ec22101b9065e12281e0831b22bc42e8283114d061e4188817050a20d200bc2bb002d044e08981a082f707c4252416b80a2049a0b3c77500aa1fe2094c21502fd047e0e881cf10fd047608e81d3039e228208ec8a303a222a2084c1d106d103f6408880d050a1fc2073c16503ce2282069c11f063a0ee2066c60d0c26058430c40ad8336066422d4061885218f202cc109076d00ce1e38868805b058c10e8060802b04f401981ed01a600541e4803303da033400a80d3025204ec09b80590b8e0474016404183c600f2016c343005a18d4020802701ce0f141e583cf04f207e202cc35d01a50056069835d019a00cc09e813701a604a4056850f0232131421c84f7008207240d58027031a071407383c507960fcc1e7827904f60d1c107816700b206f40cb818b002a090c1ff836e81a704a40f68033019a04f409b83430682034c2d885f108c217ec02081190bc603f40c680e681fb009c0d583c507960fcc13d8347037a05d40c9818681a7033426881fb01a60464019842081a704a40f68033027a04ec09b80ad01fa022c1a18027082e0fa41f883f3052605ac069853682d7010446f8253097d03f60948033027a04dc0f181ef02d60e6408a817b0b5201040e280e704a203f41e2416b836a00cc0fa40d381a607fc0b58451039a06cc1ce8416825300cc09d8129085604ec0948033088104a601980cd027604f409b812903b207cc1ae844483e704ec09e8137019a04a40ec803303e60d742a341f3827604f409b80cd02520764019804103e507662a6844300821512094c033019a04ec09484a5083607dc2a6412983b200cc066813b026e07f408c84630406153c2a381290ab9080e1ae854d0a92152c0f7827483fb0a8407c41298ab606ac10783fd055a04a4069854283f700cc2a041f982ce107c322402d805a18720fbc2390aad07ce1ae855c83db00cc1aa41e987760e4424041db881216f20ecc033027610620e6c4510a8a009c01685aa838b0104073839f00ad06ce2b580f50a89066e0cc8924806707f40194199833211940a48448819b066c0fe80cd033709dc2a0401580360052094c143025106660a28143089d065618d81b3048a07ec0ed418d822a0e2a0c3c5dd02ba17520bdc45d03de118208cc31b0231033612280cc82d704541cc40cd83660762063c0c70199059e0a28678801f0654007400d839a130a004c0090019056e113842282ab08ac101413f80360af2099c217030d04660fb8384820f04f41ab4057804e015a078c0c1016e04dc0554005800a0c0419a40d3823e0e2a068c817021620ba065c0cb09e2033e1c480cb02ba139a065c4130711026e0a181490bb1020e041809b02f5028e1ea8580811b006c02883810089021e15a80a30ad101860b1826c80670d0c0f940318c4a08f4319402f82ee09941d1402d83f20d9200bc30b0705002e15a80a3033100160be82fa80070aac168400180021d1439e826b000606e4019400380021d14135873d034a068c0a584e70a3a05cc14c82070e810006002873100061cd447e8737018a007c001873500c21d0c018801700160004397806b0e7600b4085802e80c301b4397806f0e76000c39a810b00c200be476873b00061cd42088732802f000c39a844711ae005c3a1806f00da1cec030872e802f1ccc0018735005a0dfc035873b002e021c0ad402d80061cd4016802f0212021e0e7873900761d02018c19b0e7d000e043808f01961d1c39f819d0206001439880310e76000c00f808c819702441448086811b23f439b400381a6067400181d30e8601b4397837f0016032a001c29106fa000c0b5827d0121021e04887450266) (ReplayFast.packedGroup 6 0x30404382db01ee005c0d0401b879a05941528089039e0a044604017883a095410f82c70056005c000806b0046006c0d68021028e00a41e68297047e048c27f4029819a1654309809d0ab1008620e80290a4605dc010812902b100a629e83cd02ca05dc11f810b0111006e0e480350a7a05dc2844017886610dc20e8017047e11c423d847f027e048a00bc3cd08fa11e4094802e800700540fb8025017e000c16d808f0052081c01d8017003602f2014c1f90051005e146814d000e00ec00b81bf018500a6047828d01f20534195809b006e107401488ab113a1ed40db88a5051a008c021837b0295010e20e806d000206d2014c17102e6074a00bc41d000e00ec441816f1101000e15d82e100ee02dc07882cd0006010c0c981a1040e01f200ac2bb03ee009414f82d705be107403b80b70182024405f8133020e005c00a814d009a040404d8029033e028c21081e701ce20e43bd887701022162051c14d015a028c27a40ad915a226c41c885902222282051c1ef0a0500a604d814d0051026e20e80a3013605141fd80c68053032c014889f106e215444c811f0ef101361038323040a02f402640ab896a045c250404d8156043c036804c8157053420e80ad0876220c44081610369013601c814d015601c40d082b3009903a624884bb0a3613ec253816101d1036e18080da81ef03dc0c7818282a3054443c415d852e10720acc5ff06a2191a0abc15d0839053e0b0814e82a7079c20e413f852e149200cc161094603bc041801901d2130200cc4a30982058403f8019092901fe0778083087e02740d581a900560654286401980fe04fc0cf803d0d8200620a8c83b01661df20a7c88110e6055c3fd4077867e076200ec01d00ed052e00e81a2829300740c8413f803a0efa09ec01d058104ce00e8458825f007412d412783ce075207ac15f083900ae09785108053032c439401d824e107407a81e3005200dc09e86c30cae04cc33d86a5003a093c0158476827b0cf40148339018204f2093c127083a03d437c816d0ded03d6014833b060e0cf419c830b018203d401d8037027e1b2c33581490d6d03d6182830b06960ce4014833d01820cec183830b0dfa1b1407a866300721abc0a4c063087904fe01d8688827b15cc1838305061608ba09dc0c503d104ce36581e50cf500ae0f3802a8263058420e402986a600a406f4127860a0c2c1a5410f8072043a028c22b00a1001e01d80068247079c173407b80f6134a011c11d006a008c0c64109839a04240a781510fe5040e1a8850c817b01ec02c40a5800a0682039c2cf0af5019618c857a80a701940fd4035814a18ba011c14903b5006e09d80bc80270c4c0e24011810a0eb41b3400d82420caa003c775106622243d78007112a223c0298373001a224c01c87f900220c9c485886e800f223c00980071112006c449803907d9006e0b6841c80271ebc0348166800f223c003806d0fb1001e091877511121ebc03987f9003605644198023024e224c2568189006a004c081836f000e023c007412783c605b4195857308d101ce01c8073112608b428040f7842603da091c42506a2109a08fc28501010426436888302a61fda07ac67f0d020d12074c0f501e5015602a847281bb1434058c351099d02961a885ec813f12742a8408d811a12da04cc35b03e9023625780750859020e0fb8230807b081c01e4019865a0cbc00c405983ee12dc15484a480ab009c2104051866204e41674049840e15ea012c11f037100260e788c4800b00140a582a10aa500160528005065e026411182b902fa03dc099806f05de02a417c808f027e012406f824b00d2091c104818901ba0164091803b014e0b4404181310012027c028801f0162009404687d280a31f3c02a80510ec502c6004801f02a600940588823074a1032012c7490ede1da43b58025033a0422058c15302d602c41cb852c8107071c3e087df0fca1f8c3f087570162020a02cc127069608c4074829f03c201e402c80d903e612c425e84b5097204f424b4127821e103c3e8882f103e2094093876481330294111804b013201bc0bc4131881e05ec03a81b081d3045405c834a800b012c002409980960c0c07440498092026419e82f1026105f618583bc814b04fc0bf817d014905fe15c8223032504fe1118137065e06042a9413d85920712019c0330692076a06cc4a709ae045c25d4079890a121c08b848880ab1f3c40a881d0b16209a022c00f09ba06f2020c7bf119622e446888110f12233c128804480431edc40180550efd003e42580410fde003c0e88039109d003e03c8021109a212c09e838d07ca003c09f885104161f5c02080d8827f010403487ee827b115c3d5407980422134424818b0ee101ce12c81a0808b062c200404180e61dc2010c0790fde0104010804480f300e40204077827a0b0a02ec023009e0e6c02e404180ee1fbc020884e80ef2124427884b0f5600340348850801b131c46c800c80e71eac02a801b00e606241f7840106ea086403b407380f201cc01e884b095a0f9a03cc7ab0036115c106838d049e0dc410783ee804305fc3b8837306ea0dac10c807900421f5a03cc01b0f56015403b813e804301b442587ab00422142022c84b008a12b40d0885100f21dc2022c84b0fae12b40d08851008a1dc20bfc7ab03120fbc3b8404180e6)))) (q (q (ReplayFast.packedGroup 5 0xe2c08a812101d1002e01280cb052a002c006849b0a41003614a83d908160a9c00684cf091212bc1c58115024203cc24c400d801a0d4424a400d801a0e64081400d852a0f6420582a7022a0c84090800d096a03cc250400d87b210141f9841d032e07740ef802b046a036c17e809f06a20062005c025099a13d424584b309f20e2c13081210022127a000c0930016107406e838b006e077c036805b000210d40f7843880171074005848d09ea14140b081ae801710741c580370242077c037806d015a016c000840f090610ba003c323007208140ff82070126107401282d3000e003c005819b083a061c0b2886d0ee6221444880c9019e07a2005c035091a13d428281ed02c20a144424007883a009405e80eb029a07f4003800b099e13d40a78504801705940cd4007821207c444c4005800a045405c832b05f2081c07f80bc800b004c0768025000a001c103841d052e1362002c00501f20372002c0050013059420e4005802a001400588a5118201bc004400b804a07dc0098015012a001416a82db0016047406b814d00ce0494035800d00a210741c382970875003600688bf10c21ee440487db018a007c027811b048208ec28c400d839e1eec40588b30fba06dc02e400b83860bdc07d806f114222643d981b7012d00160e182f701f60b5400181f7004a07f4002819f00a2107400680cb02ca006c172883a800b07dc0fe81410656070c17b80fb05ea0be417982d5058a03e40098003004a005c0108005005610740068165001607ac277402183fa05040128021025a01cc023804b046500860fe8141006e04d409c82d100e200fc095804b05b200ac0ba81ad04220fdc1fe829309b2022c226842104c208940468056802f0be417b824d09260b44036834301520aac0b4401583ee004c07680150656070c17b80fb004a003401b841d061a03e40018017033e032c06f81990286018c12f823500360d4426684cf024e132a00dc4ff098201fc255401781be044a00ac03b01260112009c0a7007602ea005c44d0a06123c00985128007005407c81f7002a002c01d80bb05760254001813701820b6c198812f01d602940158415002e020c02c835900360f3401a4017808a00c400b401b846e005c1a78082802f1074003888d02de221a005c003026604dc198801503ee009405381c3012a0bdc17c82f501f6005c114813d000a05240298493083a003400582d10042006c01885bb004607ac46688bf02de22da011c055089900862678035086e0f34000806100d60a5c07e8041006601d43154017802a0cac0e182f701f604540fb82bb014e02540018133026e0cc40128121006e) (q (ReplayFast.packedGroup 4 0x4427f80230035004600c85210042004427940238af60064290802109e6137c0b1827109461302008c4ab02aa004a007c0190a42008427980010956004c007815509fd003e2bd80190a42008427980f5000212ac009852704c6128c1bc84c1046a039400780050a1a0c5c00840198032137a010c4df033e026200dc52506b6029c0fa40138af610fc07780830026008427f8163040e009c00d81b3063a0b8c0e182950059004e2bd80ef002613fc0b184a30035004e2bd82010026143426f835b03ea03d4053852509460c4c13084c101ca05740e58248804315ec11382010026143426f80d309820d6c0fa80f5014e14941388495026605340fe80091141007e10184b28033009404c40018af6006400080ff05f20ecc0d24019824215ea00bc0010af5005600a82270141005611380b4801f05dc0074013823215ea008c15307d5003e0ab82fd06be11d2006c15302620342003c1eb08390016122802a800707dc047400183ee000c009800505ae0b7c00380010017056c11681a0800307dc0018013000a0b5c16f800701260094000841d05a6002c0b2800d03ce122c210819f01960542006c8431162218443e8785019e04ea005c51b092213ec0b081e7035d00060fb80030026001416b82df000e107416e8295004a00040cf800b006a) (ReplayFast.packedGroup 3 0xbdc070803d003a00d40a980fb003500d643e87850166210a003c2590069000e00e80d900120164003823d000600ec4508861117e041425780df00d2061200bc023002e00b415182bf0071006e00d84cc807b07dc03c402380ca008a01dc06f117d00e60868022803b00742674037838215ea01ac03d0af500ce1d9857a80630f4c2bd402f873215ea016c32b0af500ae0e1857a80530c842bd4027864615ea011c0af0af500861a8800e803f03e42bd401d83ee02aa00dc1f7003d00660fa834d001d004e2508505010a1232008c2050af5003e05080010af6003c01084f30032148402484df0956004c115801d092a))) (q (ReplayFast.packedGroup 2 0x2e04b800b0022005401582f701c5002e003800a801307dc22940038052000a003c0270007017c024805f000e008c0018013001203b2009c00f005e02c2001c017005a0384001802f0002006c43680d5004a004c418401b800622340e7888a8007008c0178031002e003c000801d01b20024001802d0066) (q (ReplayFast.packedGroup 1 0x126a001c00b001e00240dd800d001e000c00f80b080070574098800f062a03941308351099e09240018007034e06ac0eb8005016900360dd80e50019) (ReplayFast.packedGroup 0 0x1004201ec00c803709ae000c00c800f004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12454 : (runProg 6 (evenMask 217) (s12454,get4 s12454 0) p12454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h11 h20 h64 h68 h75 h76 h84 h87 h96 h99 h100 h103 h104 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u71 (R u68 Z367 68) 71) 104)
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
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
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84) u100 100)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u79 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u87 87) u103 103)
  have u15 := (R u79 Z705 79)
  have good : Claims4 f s12454 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7461 u98 98) u99 99),(R u1 Z12 1),(R u1 Z12 1)⟩,Z2280,Z3756,(R (R Z5642 u96 96) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z7733 u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2620,(R Z5053 u127 127),(R Z6132 u74 74)⟩,⟨(R (R Z1340 u74 74) u82 82),(R u121 Z2961 121),(R (R Z5157 u20 20) u84 84),Z6560⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z3388,(R Z5434 u96 96),(R (R Z7012 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u11 (R u1 Z389 1) 11),(R Z7503 u82 82),(R u11 (R u1 Z389 1) 11),(R u11 (R u1 Z389 1) 11)⟩,(R u126 Z2380 126),Z3868,(R Z5788 u127 127)⟩,⟨⟨Z1049,(R Z7778 u99 99),Z1049,Z1049⟩,Z2703,(R (R Z5079 u20 20) u84 84),Z6284⟩,⟨(R u76 Z1436 76),Z3106,(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z6650 u99 99)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z3456,(R Z5493 u127 127),(R (R Z7075 u74 74) u99 99)⟩⟩,⟨⟨⟨Z609,(R (R Z7544 u82 82) u98 98),Z609,Z609⟩,Z2418,Z4933,(R Z5849 u127 127)⟩,⟨⟨(R (R Z1128 u70 70) u82 82),(R Z7828 u99 99),(R (R Z1128 u70 70) u82 82),(R (R Z1128 u70 70) u82 82)⟩,(R u126 Z2818 126),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z6356 u82 82)⟩,⟨Z1553,(R u126 Z3208 126),Z5319,(R (R Z6897 u70 70) u74 74)⟩,⟨(R Z2183 u98 98),Z3547,(R Z5550 u127 127),(R Z7293 u82 82)⟩⟩,⟨⟨⟨(R (R Z703 u70 70) u74 74),(R Z7614 u99 99),(R (R Z703 u70 70) u74 74),(R (R Z703 u70 70) u74 74)⟩,(R u57 Z2509 57),(R Z4984 u96 96),(R Z6060 u70 70)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z2926 u128 128),(R (R (R Z5127 u20 20) u84 84) u100 100),Z6452⟩,⟨Z1726,Z3318,Z5400,(R Z6942 u70 70)⟩,⟨(R (R Z2241 u75 75) u99 99),Z3649,(R (R Z5607 u96 96) u127 127),(R Z7399 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7470 u99 99),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z2295,Z3782,(R (R Z5651 u96 96) u127 127)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7746 u98 98),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2646,(R (R (R Z5060 u20 20) u84 84) u96 96),(R Z6154 u74 74)⟩,⟨(R u11 Z1349 11),(R u126 (R u121 Z2997 121) 126),(R (R Z5161 u20 20) u84 84),Z6580⟩,⟨Z1924,Z3415,(R Z5438 u96 96),(R Z7036 u70 70)⟩⟩,⟨⟨⟨(R (R Z461 u2 2) u12 12),(R (R Z7514 u82 82) u98 98),(R (R Z461 u2 2) u12 12),(R (R Z461 u2 2) u12 12)⟩,(R u126 Z2388 126),(R (R Z4904 u20 20) u84 84),Z5797⟩,⟨⟨(R (R Z1074 u69 69) u81 81),Z7791,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z5086 u20 20) u84 84),Z6304⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z3120 u128 128),(R (R (R Z5191 u20 20) u84 84) u127 127),Z6694⟩,⟨(R u57 Z2086 57),Z3471,(R (R Z5509 u96 96) u100 100),(R (R Z7093 u74 74) u82 82)⟩⟩,⟨⟨⟨Z635,(R Z7589 u98 98),Z635,Z635⟩,(R u79 Z2434 79),(R Z4953 u96 96),(R Z5872 u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z7832 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2836,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),(R (R Z6370 u82 82) u98 98)⟩,⟨Z1566,Z3231,(R (R Z5340 u96 96) u100 100),(R (R Z6918 u70 70) u82 82)⟩,⟨Z2189,Z3568,(R Z5576 u127 127),(R Z7300 u99 99)⟩⟩,⟨⟨⟨(R u79 (R u71 Z740 71) 79),Z7630,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,Z2560,(R Z5000 u100 100),(R Z6080 u70 70)⟩,⟨(R u57 Z1248 57),(R u121 Z2949 121),(R (R (R Z5133 u20 20) u84 84) u100 100),Z6484⟩,⟨(R Z1788 u3 3),Z3324,(R Z5417 u127 127),(R (R (R Z6952 u70 70) u82 82) u99 99)⟩,⟨Z2245,Z3707,(R Z5617 u96 96),(R (R Z7404 u82 82) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),Z7488,(R Z268 u2 2),(R Z268 u2 2)⟩,(R (R Z2320 u46 46) u61 61),Z3823,(R (R Z5692 u100 100) u127 127)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z7753 u99 99),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R Z2664 u99 99),(R (R Z5068 u20 20) u84 84),Z6236⟩,⟨(R Z1391 u75 75),(R u57 Z3030 57),(R (R (R Z5171 u20 20) u84 84) u127 127),(R (R Z6602 u98 98) u99 99)⟩,⟨(R u104 Z1953 104),Z3427,Z5455,(R (R Z7060 u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R u11 (R Z517 u3 3) 11) u12 12),(R (R Z7524 u82 82) u99 99),(R (R u11 (R Z517 u3 3) 11) u12 12),(R (R u11 (R Z517 u3 3) 11) u12 12)⟩,(R u126 Z2394 126),(R (R (R Z4909 u20 20) u84 84) u100 100),Z5817⟩,⟨⟨Z1079,(R (R Z7799 u98 98) u99 99),Z1079,Z1079⟩,(R u126 Z2800 126),(R (R (R Z5090 u20 20) u84 84) u100 100),Z6316⟩,⟨Z1498,(R u126 (R u121 Z3157 121) 126),Z5227,(R (R Z6886 u70 70) u74 74)⟩,⟨(R u121 Z2115 121),Z3503,(R Z5514 u96 96),(R (R Z7137 u74 74) u98 98)⟩⟩,⟨⟨⟨Z654,Z7594,Z654,Z654⟩,Z2461,(R Z4966 u96 96),(R Z6040 u70 70)⟩,⟨⟨(R u7 Z1148 7),Z7852,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z5119 u20 20) u84 84) u96 96),Z6416⟩,⟨Z1612,(R u64 (R u62 Z3268 62) 64),(R Z5348 u96 96),(R (R Z6924 u70 70) u98 98)⟩,⟨(R u11 Z2198 11),Z3595,(R (R Z5588 u96 96) u100 100),(R Z7310 u82 82)⟩⟩,⟨⟨⟨(R u79 (R Z754 u75 75) 79),Z7696,(R u79 (R Z754 u75 75) 79),(R u79 (R Z754 u75 75) 79)⟩,(R (R Z2585 u54 54) u58 58),(R Z5020 u127 127),(R Z6100 u70 70)⟩,⟨Z1302,(R u121 Z2953 121),(R (R Z5142 u20 20) u84 84),Z6524⟩,⟨Z1826,Z3373,Z5422,(R Z6961 u70 70)⟩,⟨Z2254,Z3715,(R Z5625 u96 96),Z7421⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),(R Z7492 u82 82),(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,Z2344,Z3840,Z5738⟩,⟨⟨Z1023,(R (R Z7769 u98 98) u99 99),Z1023,Z1023⟩,Z2678,(R (R (R Z5075 u20 20) u84 84) u96 96),Z6252⟩,⟨Z1398,(R u121 Z3046 121),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z6638 u99 99)⟩,⟨(R u7 Z1993 7),Z3443,Z5473,(R Z7069 u74 74)⟩⟩,⟨⟨⟨(R u76 (R u68 Z590 68) 76),(R Z7535 u82 82),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,Z2404,(R (R Z4914 u20 20) u84 84),(R Z5827 u127 127)⟩,⟨⟨(R Z1124 u82 82),(R Z7817 u98 98),(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u126 Z2812 126),(R (R Z5096 u20 20) u84 84),Z6338⟩,⟨(R u126 Z1536 126),(R u126 Z3204 126),(R (R Z5246 u96 96) u127 127),(R (R Z6891 u70 70) u74 74)⟩,⟨(R (R Z2157 u46 46) u58 58),Z3521,(R Z5519 u96 96),(R (R Z7154 u74 74) u99 99)⟩⟩,⟨⟨⟨(R (R Z677 u30 30) u46 46),Z7601,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u104 Z2489 104),Z4975,(R (R Z6048 u70 70) u82 82)⟩,⟨(R Z1205 u20 20),Z2911,(R (R (R Z5123 u20 20) u84 84) u96 96),Z6440⟩,⟨(R u1 Z1663 1),(R u64 (R u62 Z3278 62) 64),Z5368,(R Z6936 u70 70)⟩,⟨(R (R Z2237 u75 75) u99 99),Z3620,(R (R (R Z5597 u96 96) u100 100) u127 127),Z7360⟩⟩,⟨⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z7705 u98 98) u99 99),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,(R (R Z2611 u82 82) u98 98),Z5042,(R Z6112 u74 74)⟩,⟨(R (R Z1314 u30 30) u58 58),(R u121 Z2957 121),(R (R Z5151 u20 20) u84 84),(R Z6542 u99 99)⟩,⟨Z1885,Z3382,Z5427,(R (R Z7001 u70 70) u98 98)⟩,⟨(R u76 Z2272 76),Z3738,(R Z5635 u96 96),Z7451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7462 u98 98),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u76 Z2281 76),Z3763,(R (R Z5646 u96 96) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7734 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2623,(R Z5056 u127 127),(R Z6136 u74 74)⟩,⟨Z1341,(R u121 Z2963 121),(R (R Z5158 u20 20) u84 84),Z6562⟩,⟨(R (R Z1921 u69 69) u103 103),Z3390,(R Z5435 u96 96),(R (R Z7014 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7508 u82 82),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 Z2382 126),Z3881,Z5790⟩,⟨⟨Z1058,(R Z7779 u99 99),Z1058,Z1058⟩,(R (R Z2715 u84 84) u100 100),(R (R Z5080 u20 20) u84 84),Z6292⟩,⟨(R (R Z1442 u84 84) u96 96),Z3117,(R (R Z5183 u20 20) u84 84),(R Z6652 u99 99)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z3458,(R Z5498 u127 127),(R Z7078 u74 74)⟩⟩,⟨⟨⟨(R Z620 u15 15),(R (R Z7548 u82 82) u99 99),(R Z620 u15 15),(R Z620 u15 15)⟩,(R Z2426 u15 15),(R Z4939 u96 96),(R Z5851 u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z7829 u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2821,(R (R (R Z5102 u20 20) u84 84) u96 96),(R Z6358 u82 82)⟩,⟨Z1554,(R u126 Z3209 126),Z5320,(R (R Z6898 u70 70) u74 74)⟩,⟨(R (R Z2186 u74 74) u98 98),Z3550,(R Z5558 u127 127),Z7297⟩⟩,⟨⟨⟨(R (R Z704 u70 70) u74 74),(R Z7615 u99 99),(R (R Z704 u70 70) u74 74),(R (R Z704 u70 70) u74 74)⟩,(R u57 Z2512 57),(R Z4989 u96 96),(R Z6062 u70 70)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R u57 Z2946 57),(R (R (R Z5128 u20 20) u84 84) u100 100),Z6460⟩,⟨Z1729,Z3319,(R Z5402 u127 127),(R (R Z6948 u70 70) u82 82)⟩,⟨Z2242,Z3651,(R Z5610 u96 96),(R Z7400 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7471 u99 99),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z2310,Z3783,(R (R Z5652 u96 96) u127 127)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z7750 u99 99),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R Z2660 u99 99),(R (R Z5063 u20 20) u84 84),(R Z6158 u74 74)⟩,⟨(R u11 Z1358 11),(R u126 (R u121 Z2998 121) 126),(R (R Z5162 u20 20) u84 84),Z6592⟩,⟨Z1931,Z3422,(R Z5439 u96 96),(R Z7055 u74 74)⟩⟩,⟨⟨⟨(R (R Z462 u2 2) u12 12),(R Z7516 u82 82),(R (R Z462 u2 2) u12 12),(R (R Z462 u2 2) u12 12)⟩,(R u126 Z2390 126),(R (R Z4905 u20 20) u84 84),(R Z5801 u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z7792,(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,Z2761,(R (R (R Z5087 u20 20) u84 84) u127 127),Z6306⟩,⟨Z1481,(R Z3123 u128 128),(R (R (R Z5192 u20 20) u84 84) u127 127),Z6708⟩,⟨(R u57 Z2089 57),Z3472,(R Z5511 u96 96),(R Z7097 u74 74)⟩⟩,⟨⟨⟨(R u79 Z641 79),(R Z7590 u99 99),(R u79 Z641 79),(R u79 Z641 79)⟩,(R u79 Z2440 79),Z4956,(R (R Z6030 u70 70) u74 74)⟩,⟨⟨(R u7 Z1141 7),Z7842,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2839,(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z6386 u82 82)⟩,⟨(R Z1574 u15 15),(R u64 (R u62 Z3265 62) 64),(R Z5342 u96 96),(R Z6920 u70 70)⟩,⟨(R u11 Z2193 11),Z3569,Z5577,Z7303⟩⟩,⟨⟨⟨(R u79 (R u71 Z745 71) 79),Z7631,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,Z2576,(R (R Z5001 u100 100) u127 127),(R Z6086 u70 70)⟩,⟨(R u121 Z1268 121),(R u121 Z2950 121),(R (R (R Z5136 u20 20) u84 84) u100 100),Z6492⟩,⟨(R Z1791 u3 3),Z3326,(R Z5418 u96 96),(R (R Z6955 u70 70) u82 82)⟩,⟨Z2247,Z3710,(R Z5618 u96 96),(R Z7407 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),(R Z7489 u82 82),(R Z269 u2 2),(R Z269 u2 2)⟩,Z2323,Z3830,Z5712⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z7764,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R Z2665 u99 99),(R (R Z5071 u20 20) u84 84),(R Z6240 u82 82)⟩,⟨(R Z1393 u75 75),(R u57 Z3032 57),(R (R Z5172 u20 20) u84 84),(R Z6614 u98 98)⟩,⟨(R (R Z1975 u70 70) u98 98),Z3428,Z5458,(R (R Z7061 u74 74) u99 99)⟩⟩,⟨⟨⟨(R (R (R u11 (R Z518 u3 3) 11) u12 12) u15 15),(R Z7529 u82 82),(R (R (R u11 (R Z518 u3 3) 11) u12 12) u15 15),(R (R (R u11 (R Z518 u3 3) 11) u12 12) u15 15)⟩,Z2396,(R (R Z4910 u20 20) u84 84),Z5818⟩,⟨⟨Z1088,(R (R Z7800 u98 98) u99 99),Z1088,Z1088⟩,(R u126 Z2806 126),(R (R Z5092 u20 20) u84 84),(R Z6318 u98 98)⟩,⟨Z1499,(R u126 Z3197 126),Z5231,(R (R (R Z6887 u70 70) u74 74) u82 82)⟩,⟨(R u121 Z2121 121),Z3505,(R Z5515 u96 96),(R (R Z7138 u74 74) u99 99)⟩⟩,⟨⟨⟨Z657,Z7596,Z657,Z657⟩,(R u64 Z2464 64),Z4968,(R Z6042 u70 70)⟩,⟨(R u7 Z1149 7),Z2878,(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z6422 u99 99)⟩,⟨Z1614,(R u64 (R u62 Z3275 62) 64),(R Z5349 u96 96),(R (R Z6925 u70 70) u99 99)⟩,⟨(R u11 Z2207 11),Z3596,(R (R Z5590 u96 96) u100 100),(R Z7311 u82 82)⟩⟩,⟨⟨⟨Z758,(R Z7697 u98 98),Z758,Z758⟩,(R (R Z2586 u54 54) u58 58),Z5037,(R Z6106 u74 74)⟩,⟨(R (R Z1310 u30 30) u58 58),(R u121 Z2954 121),(R (R (R Z5147 u20 20) u84 84) u127 127),Z6532⟩,⟨Z1832,Z3375,Z5423,(R (R Z6994 u70 70) u99 99)⟩,⟨Z2256,Z3716,(R (R Z5631 u96 96) u127 127),(R Z7437 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z336 7),(R Z7497 u82 82),(R u7 Z336 7),(R u7 Z336 7)⟩,Z2345,Z3854,(R Z5742 u127 127)⟩,⟨⟨Z1038,(R Z7772 u98 98),Z1038,Z1038⟩,Z2680,(R (R (R Z5076 u20 20) u84 84) u100 100),Z6256⟩,⟨Z1401,(R u121 Z3047 121),(R (R Z5178 u20 20) u84 84),(R Z6642 u99 99)⟩,⟨(R u7 Z1995 7),Z3445,(R Z5480 u127 127),(R Z7072 u74 74)⟩⟩,⟨⟨⟨(R u76 (R u68 Z592 68) 76),(R (R (R Z7539 u82 82) u98 98) u99 99),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,Z2406,(R (R Z4915 u20 20) u84 84),(R Z5831 u127 127)⟩,⟨⟨(R (R Z1125 u70 70) u82 82),(R Z7821 u99 99),(R (R Z1125 u70 70) u82 82),(R (R Z1125 u70 70) u82 82)⟩,(R u126 Z2813 126),(R (R Z5097 u20 20) u84 84),Z6340⟩,⟨(R u126 Z1544 126),(R u126 Z3205 126),Z5296,(R (R Z6892 u70 70) u74 74)⟩,⟨(R (R Z2159 u46 46) u58 58),Z3524,(R (R Z5520 u96 96) u127 127),(R (R Z7155 u74 74) u99 99)⟩⟩,⟨⟨⟨(R (R Z699 u70 70) u74 74),Z7603,(R (R Z699 u70 70) u74 74),(R (R Z699 u70 70) u74 74)⟩,(R u104 Z2491 104),(R Z4978 u127 127),(R Z6050 u70 70)⟩,⟨Z1206,(R u104 Z2914 104),(R (R (R Z5124 u20 20) u84 84) u96 96),Z6444⟩,⟨(R u1 Z1672 1),(R u64 (R u62 Z3279 62) 64),Z5375,(R Z6937 u70 70)⟩,⟨(R Z2238 u75 75),Z3644,(R Z5599 u96 96),(R Z7379 u99 99)⟩⟩,⟨⟨⟨(R Z784 u12 12),(R Z7708 u98 98),(R Z784 u12 12),(R Z784 u12 12)⟩,(R (R Z2612 u82 82) u98 98),(R Z5046 u127 127),(R (R Z6114 u74 74) u82 82)⟩,⟨(R Z1336 u82 82),(R u121 Z2958 121),(R (R Z5152 u20 20) u84 84),Z6548⟩,⟨Z1893,Z3384,(R Z5430 u127 127),(R Z7005 u70 70)⟩,⟨Z2274,Z3739,(R Z5636 u96 96),(R Z7453 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7464 u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u76 Z2284 76),Z3775,(R (R Z5649 u96 96) u127 127)⟩,⟨⟨Z882,(R (R Z7741 u98 98) u99 99),Z882,Z882⟩,Z2632,(R (R Z5057 u20 20) u84 84),(R (R Z6138 u74 74) u98 98)⟩,⟨Z1346,(R u126 (R u121 Z2992 121) 126),(R (R Z5159 u20 20) u84 84),(R Z6572 u98 98)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3412,(R Z5436 u96 96),(R (R Z7018 u70 70) u99 99)⟩⟩,⟨⟨⟨(R u11 (R u1 Z398 1) 11),(R Z7512 u82 82),(R u11 (R u1 Z398 1) 11),(R u11 (R u1 Z398 1) 11)⟩,(R u126 Z2384 126),(R (R (R Z4139 u20 20) u84 84) u96 96),Z5791⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R Z7780 u99 99),(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,(R (R Z2718 u84 84) u100 100),(R (R Z5081 u20 20) u84 84),(R Z6294 u82 82)⟩,⟨Z1447,(R Z3118 u128 128),(R (R (R Z5186 u20 20) u84 84) u127 127),Z6664⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z3469,(R Z5502 u127 127),(R (R Z7084 u74 74) u82 82)⟩⟩,⟨⟨⟨(R Z621 u15 15),(R Z7554 u82 82),(R Z621 u15 15),(R Z621 u15 15)⟩,Z2428,Z4945,(R Z5852 u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z7830 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2825,(R (R Z5108 u20 20) u84 84),(R Z6362 u82 82)⟩,⟨Z1557,(R (R u126 Z3210 126) u128 128),(R Z5327 u96 96),(R (R Z6899 u70 70) u74 74)⟩,⟨(R (R Z2187 u74 74) u98 98),Z3563,(R Z5565 u127 127),Z7298⟩⟩,⟨⟨⟨(R u79 (R u71 Z733 71) 79),Z7621,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,(R u121 Z2535 121),(R (R Z4990 u96 96) u127 127),(R Z6068 u70 70)⟩,⟨(R u57 Z1239 57),(R u57 Z2947 57),(R (R (R Z5131 u20 20) u84 84) u100 100),(R Z6468 u99 99)⟩,⟨Z1773,Z3320,(R Z5407 u127 127),(R (R Z6949 u70 70) u82 82)⟩,⟨Z2243,Z3663,(R Z5615 u96 96),(R Z7402 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7472 u99 99),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z2316 u46 46) u61 61),Z3784,(R Z5658 u100 100)⟩,⟨⟨(R Z943 u3 3),(R Z7751 u99 99),(R Z943 u3 3),(R Z943 u3 3)⟩,(R Z2662 u99 99),(R (R Z5064 u20 20) u84 84),(R Z6166 u74 74)⟩,⟨Z1389,Z3018,(R (R (R Z5164 u20 20) u84 84) u127 127),Z6596⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z3424,(R (R Z5442 u96 96) u127 127),(R Z7058 u74 74)⟩⟩,⟨⟨⟨(R (R (R u11 (R Z514 u3 3) 11) u12 12) u15 15),(R Z7518 u82 82),(R (R (R u11 (R Z514 u3 3) 11) u12 12) u15 15),(R (R (R u11 (R Z514 u3 3) 11) u12 12) u15 15)⟩,(R u126 Z2391 126),(R (R Z4906 u20 20) u84 84),(R Z5806 u127 127)⟩,⟨⟨Z1076,Z7793,Z1076,Z1076⟩,Z2766,(R (R Z5088 u20 20) u84 84),Z6308⟩,⟨Z1496,(R u126 (R u121 Z3155 121) 126),(R Z5209 u96 96),Z6712⟩,⟨(R u57 Z2095 57),Z3498,(R Z5512 u96 96),(R Z7098 u74 74)⟩⟩,⟨⟨⟨(R (R Z650 u69 69) u73 73),Z7591,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,(R (R Z2448 u103 103) u127 127),Z4961,(R (R Z6032 u70 70) u74 74)⟩,⟨⟨(R u7 Z1143 7),Z7849,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2852,(R (R (R Z5117 u20 20) u84 84) u96 96),Z6404⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R u64 (R u62 Z3266 62) 64),(R Z5344 u96 96),(R Z6922 u70 70)⟩,⟨Z2194,Z3570,(R Z5580 u127 127),(R Z7307 u82 82)⟩⟩,⟨⟨⟨(R u79 (R u71 Z746 71) 79),(R Z7690 u99 99),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R (R Z2581 u54 54) u58 58),Z5012,(R Z6092 u70 70)⟩,⟨(R u121 Z1274 121),(R u121 Z2951 121),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z6500⟩,⟨Z1820,Z3328,(R Z5419 u100 100),(R (R Z6957 u70 70) u82 82)⟩,⟨Z2248,Z3712,(R Z5620 u96 96),(R Z7409 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),(R Z7490 u82 82),(R Z270 u2 2),(R Z270 u2 2)⟩,Z2332,Z3833,(R Z5724 u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z7766,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2666,(R (R (R Z5072 u20 20) u84 84) u127 127),Z6244⟩,⟨Z1394,(R u57 Z3033 57),(R (R Z5173 u20 20) u84 84),(R Z6622 u98 98)⟩,⟨(R u7 Z1990 7),Z3430,Z5459,(R Z7064 u74 74)⟩⟩,⟨⟨⟨(R (R u11 (R Z519 u3 3) 11) u15 15),(R Z7530 u82 82),(R (R u11 (R Z519 u3 3) 11) u15 15),(R (R u11 (R Z519 u3 3) 11) u15 15)⟩,Z2401,(R (R Z4911 u20 20) u84 84),Z5821⟩,⟨⟨Z1104,(R (R Z7802 u98 98) u99 99),Z1104,Z1104⟩,(R u126 Z2807 126),(R (R Z5093 u20 20) u84 84),Z6328⟩,⟨(R u126 Z1533 126),(R u126 Z3198 126),(R Z5240 u96 96),(R (R Z6888 u70 70) u74 74)⟩,⟨Z2136,Z3506,(R Z5516 u96 96),(R Z7143 u74 74)⟩⟩,⟨⟨⟨Z663,(R Z7597 u98 98),Z663,Z663⟩,(R u104 Z2482 104),Z4969,(R Z6044 u70 70)⟩,⟨Z1197,(R u104 Z2907 104),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z6424 u99 99)⟩,⟨(R u64 Z1616 64),(R u64 (R u62 Z3276 62) 64),(R Z5350 u96 96),(R Z6928 u70 70)⟩,⟨Z2210,Z3610,(R (R Z5591 u96 96) u100 100),(R Z7316 u82 82)⟩⟩,⟨⟨⟨Z774,(R Z7698 u99 99),Z774,Z774⟩,(R Z2607 u98 98),Z5040,(R Z6108 u74 74)⟩,⟨(R (R Z1311 u30 30) u58 58),(R u121 Z2955 121),(R (R Z5148 u20 20) u84 84),Z6536⟩,⟨Z1871,Z3376,Z5425,(R Z6999 u70 70)⟩,⟨Z2259,Z3733,(R Z5632 u96 96),Z7440⟩⟩⟩,⟨⟨⟨⟨(R u7 Z337 7),(R Z7501 u82 82),(R u7 Z337 7),(R u7 Z337 7)⟩,Z2346,Z3861,Z5772⟩,⟨⟨Z1044,(R Z7774 u98 98),Z1044,Z1044⟩,Z2683,(R (R Z5077 u20 20) u84 84),Z6260⟩,⟨Z1407,(R u121 Z3048 121),(R (R Z5180 u20 20) u84 84),(R Z6646 u99 99)⟩,⟨(R u7 Z1996 7),Z3446,Z5483,(R Z7073 u74 74)⟩⟩,⟨⟨⟨(R u76 (R (R Z595 u74 74) u75 75) 76),(R (R Z7540 u82 82) u98 98),(R u76 (R (R Z595 u74 74) u75 75) 76),(R u76 (R (R Z595 u74 74) u75 75) 76)⟩,Z2407,(R (R Z4919 u20 20) u84 84),(R Z5842 u127 127)⟩,⟨⟨(R Z1126 u70 70),(R Z7822 u99 99),(R Z1126 u70 70),(R Z1126 u70 70)⟩,(R u126 Z2815 126),(R (R Z5098 u20 20) u84 84),Z6342⟩,⟨(R u126 Z1546 126),(R u126 Z3206 126),(R Z5297 u127 127),(R (R (R Z6893 u70 70) u74 74) u98 98)⟩,⟨(R (R Z2161 u46 46) u58 58),Z3545,(R (R Z5531 u100 100) u127 127),(R Z7167 u74 74)⟩⟩,⟨⟨⟨(R (R Z700 u70 70) u74 74),Z7604,(R (R Z700 u70 70) u74 74),(R (R Z700 u70 70) u74 74)⟩,(R u104 Z2498 104),(R (R Z4979 u96 96) u100 100),(R Z6052 u70 70)⟩,⟨(R Z1207 u20 20),(R u104 Z2916 104),(R (R (R Z5125 u20 20) u84 84) u96 96),Z6446⟩,⟨Z1723,(R u64 (R u62 Z3280 62) 64),Z5390,(R (R Z6938 u70 70) u98 98)⟩,⟨(R (R Z2239 u75 75) u99 99),Z3645,(R Z5601 u96 96),(R Z7380 u99 99)⟩⟩,⟨⟨⟨(R u79 (R u76 Z791 76) 79),(R Z7714 u99 99),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2613,Z5047,(R Z6118 u74 74)⟩,⟨(R Z1337 u74 74),(R u121 Z2959 121),(R (R Z5155 u20 20) u84 84),Z6554⟩,⟨Z1905,Z3385,(R (R Z5431 u96 96) u100 100),(R (R (R Z7009 u70 70) u98 98) u99 99)⟩,⟨(R u76 Z2275 76),Z3741,(R (R Z5637 u96 96) u127 127),(R Z7454 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z7466 u98 98),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u76 Z2287 76),Z3780,(R Z5650 u96 96)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z7745 u98 98),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z2634,(R (R Z5058 u20 20) u84 84),(R (R Z6142 u74 74) u99 99)⟩,⟨(R u11 Z1347 11),(R u126 (R u121 Z2996 121) 126),(R (R Z5160 u20 20) u84 84),(R Z6576 u99 99)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u103 103),Z3413,(R Z5437 u96 96),(R Z7032 u70 70)⟩⟩,⟨⟨⟨Z459,(R Z7513 u82 82),Z459,Z459⟩,(R u126 Z2386 126),(R (R (R Z4187 u20 20) u84 84) u127 127),Z5796⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z7781 u99 99),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2735,(R (R Z5083 u20 20) u84 84),Z6300⟩,⟨Z1461,(R Z3119 u128 128),(R (R (R Z5189 u20 20) u84 84) u127 127),Z6672⟩,⟨Z2083,Z3470,(R Z5505 u127 127),(R (R Z7086 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u79 Z628 79),(R Z7555 u82 82),(R u79 Z628 79),(R u79 Z628 79)⟩,(R u79 Z2431 79),Z4952,(R Z5856 u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z7831 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2827,(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z6368 u82 82)⟩,⟨Z1560,(R u64 Z3220 64),Z5333,(R (R Z6900 u70 70) u74 74)⟩,⟨(R (R Z2188 u74 74) u98 98),Z3566,Z5570,(R Z7299 u98 98)⟩⟩,⟨⟨⟨(R u79 (R u71 Z739 71) 79),Z7622,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R u121 Z2538 121),(R Z4992 u100 100),(R (R Z6070 u70 70) u98 98)⟩,⟨(R u57 Z1242 57),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5132 u20 20) u84 84) u100 100),Z6472⟩,⟨(R Z1787 u3 3),Z3322,(R Z5414 u127 127),(R (R Z6950 u70 70) u82 82)⟩,⟨Z2244,Z3675,(R (R Z5616 u96 96) u127 127),(R (R Z7403 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7484,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z2318 u46 46) u61 61),Z3806,(R Z5667 u100 100)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R Z7752 u99 99),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,(R Z2663 u99 99),(R (R Z5066 u20 20) u84 84),Z6234⟩,⟨(R Z1390 u75 75),(R u57 Z3029 57),(R (R Z5165 u20 20) u84 84),Z6600⟩,⟨(R u104 Z1952 104),Z3425,(R (R Z5453 u100 100) u127 127),(R Z7059 u74 74)⟩⟩,⟨⟨⟨(R (R (R u11 (R Z515 u3 3) 11) u12 12) u15 15),(R Z7522 u82 82),(R (R (R u11 (R Z515 u3 3) 11) u12 12) u15 15),(R (R (R u11 (R Z515 u3 3) 11) u12 12) u15 15)⟩,(R u126 Z2393 126),(R (R (R Z4908 u20 20) u84 84) u96 96),(R Z5810 u127 127)⟩,⟨⟨Z1077,Z7796,Z1077,Z1077⟩,Z2770,(R (R (R Z5089 u20 20) u84 84) u96 96),Z6310⟩,⟨Z1497,(R u126 (R u121 Z3156 121) 126),(R Z5222 u96 96),(R (R Z6885 u70 70) u74 74)⟩,⟨(R u121 Z2112 121),Z3501,(R Z5513 u96 96),(R Z7135 u74 74)⟩⟩,⟨⟨⟨Z653,Z7593,Z653,Z653⟩,Z2454,(R Z4965 u127 127),(R Z6038 u70 70)⟩,⟨⟨(R u7 Z1146 7),Z7851,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z5118 u20 20) u84 84) u96 96),Z6408⟩,⟨Z1611,(R u64 (R u62 Z3267 62) 64),(R Z5345 u96 96),(R Z6923 u70 70)⟩,⟨(R u11 Z2196 11),Z3589,(R Z5583 u127 127),(R Z7309 u82 82)⟩⟩,⟨⟨⟨(R u79 (R u71 Z751 71) 79),Z7695,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R (R Z2582 u54 54) u58 58),Z5016,(R Z6094 u70 70)⟩,⟨Z1288,(R u121 Z2952 121),(R (R Z5138 u20 20) u84 84),Z6512⟩,⟨Z1821,Z3372,Z5421,(R (R Z6958 u70 70) u82 82)⟩,⟨Z2253,Z3713,(R (R Z5624 u96 96) u127 127),Z7413⟩⟩⟩,⟨⟨⟨⟨(R u7 Z316 7),(R Z7491 u82 82),(R u7 Z316 7),(R u7 Z316 7)⟩,Z2336,Z3837,(R Z5737 u127 127)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z7768,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,Z2669,(R (R Z5073 u20 20) u84 84),Z6248⟩,⟨Z1395,(R u57 Z3034 57),(R (R Z5176 u20 20) u84 84),(R Z6632 u99 99)⟩,⟨(R u7 Z1992 7),Z3441,(R Z5472 u127 127),(R (R Z7068 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z7531 u82 82) u98 98),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,Z2402,(R (R Z4912 u20 20) u84 84),(R Z5822 u127 127)⟩,⟨⟨(R (R Z1123 u70 70) u82 82),(R Z7812 u98 98),(R (R Z1123 u70 70) u82 82),(R (R Z1123 u70 70) u82 82)⟩,(R u126 Z2809 126),(R (R Z5095 u20 20) u84 84),Z6334⟩,⟨(R u126 Z1535 126),(R u126 Z3199 126),(R Z5245 u96 96),(R (R Z6890 u70 70) u74 74)⟩,⟨Z2151,Z3519,(R Z5517 u96 96),(R (R Z7146 u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R Z675 u30 30) u46 46),(R Z7598 u99 99),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u104 Z2485 104),Z4971,(R (R Z6046 u70 70) u82 82)⟩,⟨(R Z1203 u20 20),(R u104 Z2910 104),(R (R (R Z5122 u20 20) u84 84) u96 96),Z6428⟩,⟨Z1623,(R u64 (R u62 Z3277 62) 64),(R (R Z5351 u96 96) u127 127),(R (R Z6932 u70 70) u82 82)⟩,⟨(R Z2236 u99 99),Z3613,(R (R Z5596 u96 96) u100 100),Z7322⟩⟩,⟨⟨⟨(R (R Z779 u12 12) u15 15),Z7701,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,(R (R Z2610 u82 82) u98 98),(R Z5041 u127 127),(R Z6110 u74 74)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u121 Z2956 121),(R (R Z5150 u20 20) u84 84),(R Z6538 u98 98)⟩,⟨Z1879,Z3378,Z5426,(R Z7000 u70 70)⟩,⟨Z2271,Z3737,(R Z5634 u96 96),(R Z7446 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z342 7),(R Z7502 u82 82),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u126 Z2377 126),Z3866,(R Z5773 u127 127)⟩,⟨⟨Z1046,(R Z7775 u98 98),Z1046,Z1046⟩,Z2697,(R (R Z5078 u20 20) u84 84),Z6272⟩,⟨(R u76 Z1430 76),Z3071,(R (R Z5181 u20 20) u84 84),(R Z6648 u99 99)⟩,⟨(R u104 Z2070 104),Z3454,(R Z5487 u127 127),(R (R Z7074 u74 74) u98 98)⟩⟩,⟨⟨⟨Z599,(R (R Z7542 u82 82) u98 98),Z599,Z599⟩,Z2413,(R (R (R Z4920 u20 20) u84 84) u127 127),(R Z5846 u127 127)⟩,⟨⟨(R (R Z1127 u70 70) u82 82),(R Z7827 u99 99),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,(R u126 Z2816 126),(R (R Z5100 u20 20) u84 84),Z6348⟩,⟨(R Z1547 u96 96),(R u126 Z3207 126),(R Z5312 u127 127),(R (R (R Z6894 u70 70) u74 74) u99 99)⟩,⟨(R (R Z2162 u46 46) u58 58),Z3546,Z5549,(R Z7172 u74 74)⟩⟩,⟨⟨⟨(R Z702 u70 70),(R Z7612 u99 99),(R Z702 u70 70),(R Z702 u70 70)⟩,(R Z2503 u128 128),(R Z4981 u96 96),(R Z6056 u70 70)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R u104 Z2923 104),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),Z6448⟩,⟨Z1724,Z3317,Z5397,(R (R Z6939 u70 70) u99 99)⟩,⟨(R (R Z2240 u75 75) u99 99),Z3647,(R Z5602 u96 96),(R Z7398 u82 82)⟩⟩,⟨⟨⟨(R u76 Z797 76),(R Z7715 u99 99),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2619,(R Z5050 u127 127),(R Z6130 u74 74)⟩,⟨(R (R Z1338 u74 74) u82 82),(R u121 Z2960 121),(R (R (R Z5156 u20 20) u84 84) u127 127),Z6558⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),Z3386,(R Z5433 u96 96),(R (R Z7010 u70 70) u98 98)⟩,⟨(R u76 Z2278 76),Z3750,(R Z5638 u96 96),Z7457⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12454 ok12454)
