import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s39697 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 118759604944904) (lf 90117)) (node (lf 12953329823) (lf 1035947767908483083) (lf 972886383914434622) (lf 12953329823)) (node (lf 14161600707) (lf 8633941012189639344172) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 1144046255204073544) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3441023) (lf 118759604977676) (lf 1138699)) (node (lf 22542605918217) (lf 954848888547082268) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1053942375476805684) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 1035951066443448416) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812111379) (lf 864785695515344940) (lf 118759605059606) (lf 1812111379)) (node (lf 26941189365801) (lf 8486511165991677591580) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110881991) (lf 1080992560946430004) (lf 122610110881991) (lf 122610110881991)) (node (lf 3080313) (lf 1103489671180615706) (lf 3080313) (lf 3080313))) (node (node (lf 972878685320429704) (lf 1116992772206690358) (lf 999900283352629284) (lf 972878685320429704)) (node (lf 16711688377) (lf 139646433034280) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 954868680830386240) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 972854494452875272) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3490145) (lf 8781559980984648679432) (lf 1138823)) (node (lf 2886000675) (lf 126452897726564) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 8486457131592242069548) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 9371954912317672259668) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11611021453) (lf 864776894657298443) (lf 972865490374623252) (lf 11611021453)) (node (lf 8633859947400709554314) (lf 819740900799725596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843407) (lf 117653516124212) (lf 1843407) (lf 1843407)) (node (lf 1974509) (lf 1103464381204840456) (lf 1974509) (lf 1974509))) (node (node (lf 46732801122323) (lf 1116987274648551468) (lf 891813891624452122) (lf 46732801122323)) (node (lf 132504104607889) (lf 9372026939125384740892) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043093) (lf 1008906378532159542) (lf 136903762043093) (lf 136903762043093)) (node (lf 140203773386943) (lf 1103475378334548006) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236565) (lf 1080969471201902603) (lf 909828290939273254) (lf 18143888236565)) (node (lf 368669) (lf 1117012562409111592) (lf 368669) (lf 368669)) (node (lf 9371954918371161194702) (lf 9150566950839874437184) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3522857) (lf 828744803935240200) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 972858892767887372) (lf 1409392645)) (node (lf 55528894275619) (lf 1144050653854679160) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477220814650114056) (lf 8634058105779951190060) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1071985919098699946) (lf 9150566962934502342742) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 1053928081825431563) (lf 891813891221798932) (lf 1302673)) (node (lf 97318390243469) (lf 9371810766343270563868) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1117009263874179124) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1103466580496564236) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044682629126) (lf 119855827861556) (lf 828759099197227040) (lf 10256777031044682629126)) (node (lf 1466515) (lf 105557411659816) (lf 1466515) (lf 1466515)) (node (lf 1558295504352788506) (lf 8855401025763917086774) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 134703329247300) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084556) (lf 136348770959432) (lf 972886382572257322) (lf 990879889489084556)) (node (lf 12819292335) (lf 819749693805723692) (lf 12819292335) (lf 12819292335)) (node (lf 15101272225) (lf 9150639008433912496192) (lf 15101272225) (lf 15101272225)) (node (lf 3506485) (lf 7453205256490795139080) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73735) (lf 3473779) (lf 972865489837752332) (lf 73735)) (node (lf 30239724199971) (lf 774704901304713244) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663173) (lf 9150620983040286703660) (lf 1663173) (lf 1663173)) (node (lf 110620845065368920025317422) (lf 8634085152666482901082) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 117656804573224) (lf 7231844335302459260950) (lf 3288473613)) (node (lf 7449468971) (lf 9150539909450900865052) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1144034160575987764) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 1103489670777962516) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860617) (lf 136348502523956) (lf 972886381901168672) (lf 14563860617)) (node (lf 101717107859607) (lf 100062269456424) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 9150639002936354357302) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 1103512763877933126) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 981902372551442443) (lf 118760007991358) (lf 12819112095)) (node (lf 869299194036617376) (lf 7896026213243641315372) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603336999258325028) (lf 1053962166686400584) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 8781397851398063046664) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 7305766411889671651336) (lf 155659)) (node (lf 15100813469) (lf 1144034161180262490) (lf 972888583340376132) (lf 15100813469)) (node (lf 1613893) (lf 954857684640268332) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 8855401042256591503444) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 9060024331) (lf 972885281047347212) (lf 614411)) (node (lf 1333088032240467976) (lf 85768618278940) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 105557948629044) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 8855473106447699329120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 954857688062918700) (lf 972885281718435862) (lf 10134659219)) (node (lf 62126769446957) (lf 9371954881531346681884) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 1144046255204073524) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007277) (lf 134702523744288) (lf 2007277) (lf 2007277))) (node (node (lf 85232590831888008332066826) (lf 954868679756480523) (lf 972885282657959972) (lf 85232590831888008332066826)) (node (lf 12819194011) (lf 1035944469373550632) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862875) (lf 9150539929242110165056) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 5682263782215928414216) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3424613) (lf 5534689831825006821388) (lf 1204363)) (node (lf 11208532131) (lf 136347495727115) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 9371900847131911159852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545428901930) (lf 8634112170965712289876) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11611119757) (lf 954848891969896476) (lf 972867689397911572) (lf 11611119757)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843345) (lf 126450682888244) (lf 1843345) (lf 1843345)) (node (lf 974947) (lf 1103473177297993736) (lf 974947) (lf 974947))) (node (node (lf 10182981046450943836164) (lf 100064618266676) (lf 6272631663363885400096) (lf 10182981046450943836164)) (node (lf 8855301943827497320592) (lf 864785690750451752) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711885015) (lf 7896161326730020814902) (lf 16711885015) (lf 16711885015)) (node (lf 140203706269886) (lf 1103490771497566246) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1946378261) (lf 1144019866924613643) (lf 972881984257245222) (lf 1946378261)) (node (lf 69823350956063) (lf 1053965465221333032) (lf 69823350956063) (lf 69823350956063)) (node (lf 9371954918370892693662) (lf 8634085138372831739968) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309867) (lf 5903651732698609958920) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 972859992279531532) (lf 4630814725)) (node (lf 55528894341157) (lf 819740897712603164) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 1008900881242652716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974509) (lf 8855446079352376918102) (lf 1974509) (lf 1974509))) (node (node (lf 1433739) (lf 1144000076319801372) (lf 7453367392674450538516) (lf 1433739)) (node (lf 792728653582860428) (lf 85768618442780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 117654455762996) (lf 14698569923) (lf 14698569923)) (node (lf 1108019663920054450) (lf 1103486371706159116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12282224791) (lf 9060515892) (lf 882806692772347936) (lf 12282224791)) (node (lf 1499191) (lf 119852807651368) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1008906378800791606) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 134705074077790) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 981901273039798283) (lf 118759605272624) (lf 2214846491)) (node (lf 17114325151) (lf 963864884029063212) (lf 17114325151) (lf 17114325151)) (node (lf 7181475939) (lf 116554944118856) (lf 7181475939) (lf 7181475939)) (node (lf 3473719) (lf 828752500516749320) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122439) (lf 3408249) (lf 972867688861040652) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 7822194192156302082076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713357) (lf 9371999926323713490988) (lf 13624713357) (lf 13624713357)) (node (lf 132507192090855) (lf 1035947767908565082) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940489) (lf 9328951336) (lf 7305649325995941199894) (lf 9731940489)) (node (lf 11879702699) (lf 963856088875843612) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 1080987063388209204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 1103512760522489876) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942549) (lf 864791193073483830) (lf 972868789983297572) (lf 14563942549)) (node (lf 105015642742935) (lf 105557948629032) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 963875879145504832) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 134706148081774) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 1035945568885194763) (lf 118760410644548) (lf 14966579355)) (node (lf 106115221553312) (lf 8486322023603420708908) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808365639) (lf 1117015860944044104) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 7453250292487068925960) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 7305793433487435923464) (lf 548883)) (node (lf 12953329809) (lf 1035951068658057312) (lf 999917877820375110) (lf 12953329809)) (node (lf 55531042021381) (lf 94564711465004) (lf 55531042021381) (lf 55531042021381)) (node (lf 16644964582) (lf 8634058127770183745620) (lf 16644964582) (lf 16644964582))) (node (node (lf 1663115) (lf 85770966990876) (lf 972859992816402452) (lf 1663115)) (node (lf 10994736874783047434250) (lf 1116978477548339228) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1827023) (lf 1008911876090232884) (lf 1827023) (lf 1827023)) (node (lf 1974385) (lf 9372026976508780085344) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 981879285827190828) (lf 999917874599149590) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 1144000075715608604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976533143) (lf 7896071254737473241142) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 1103503965234642976) (lf 2089087) (lf 2089087))) (node (node (lf 10537361555) (lf 981890277923356683) (lf 828755801064947750) (lf 10537361555)) (node (lf 12752076954) (lf 117654455762984) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862815) (lf 8486466149786613104704) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 828743704423596040) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3359079) (lf 6124985642184786214924) (lf 1597587)) (node (lf 11476983971) (lf 1144040758250029158) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8486466138791496826924) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962059) (lf 9371999948313946046548) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 981870486713761803) (lf 8191102047635353419796) (lf 385041)) (node (lf 26941055082509) (lf 7896071240443822080028) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 139646433034292) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 1103489669972656136) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 9060286516) (lf 7305649331493499338784) (lf 10537312389)) (node (lf 3691421747) (lf 981879282806915112) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 8634031089679745056822) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 134704671309866) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 119855827861576) (lf 8191246172719034187814) (lf 88521223397517)) (node (lf 12953575607) (lf 131948912345128) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818464) (lf 1053947873035321408) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211569) (lf 6051252706886319079432) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 972862191302819852) (lf 13221568645)) (node (lf 11544076450) (lf 963856087935942684) (lf 11544076450) (lf 11544076450)) (node (lf 14698537163) (lf 9150593961442522431532) (lf 14698537163) (lf 14698537163)) (node (lf 62129856929895) (lf 1144031961552814166) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695879) (lf 3489988619) (lf 7453376399873705295892) (lf 1695879)) (node (lf 1062946280693858444) (lf 1116978477548503068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 1117010363385823284) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 1103503963892465676) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 126453166161972) (lf 7305766425083811184672) (lf 118209782145171)) (node (lf 34638307581975) (lf 128649974415400) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 1035927976699265078) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 134704671473726) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 116554944118795) (lf 7453367408067613327408) (lf 2080595991)) (node (lf 1581121) (lf 1035922479140732972) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 117654455763016) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 6494001586253917896712) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3506553) (lf 828755799320117260) (lf 1122313)) (node (lf 127005875298467) (lf 8486276978811053899804) (lf 127005875298467) (lf 127005875298467)) (node (lf 1941701) (lf 864791188308672564) (lf 1941701) (lf 1941701)) (node (lf 140203907735783) (lf 1144034160576069722) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715081) (lf 136348502523944) (lf 7305658333195195957270) (lf 10805715081)) (node (lf 11745452199) (lf 9150548916650155622428) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 128649974808628) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114783927) (lf 134702523662358) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416458889) (lf 963870384875814966) (lf 828759099465662500) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 105559827677224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 1035933474257174592) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 5682227753418909384712) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 118760544862278) (lf 1318945)) (node (lf 5033746499) (lf 9371765739143089799212) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 139646433263688) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244363) (lf 7231916385199915925512) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 7453376393276635529224) (lf 1138821)) (node (lf 8265006124671624773776) (lf 1117015861950873696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295801989) (lf 7896161321232462676012) (lf 14295801989) (lf 14295801989)) (node (lf 16644964582) (lf 1008922871475208276) (lf 16644964582) (lf 16644964582))) (node (node (lf 9887652990688889487364) (lf 85765396856843) (lf 972862191839690772) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 7822239228152575868956) (lf 15772000427) (lf 15772000427)) (node (lf 16040714443) (lf 1080969471201902644) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107185) (lf 9371999958209550696550) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161240211) (lf 1035922479140667403) (lf 972865490777276442) (lf 14161240211)) (node (lf 132504104607919) (lf 8855491083462813499420) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076770979996205891734) (lf 8633941017687197483062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563509310) (lf 134702523777060) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698143899) (lf 105562445217856) (lf 972874287675736102) (lf 14698143899)) (node (lf 532525) (lf 1144031961552699432) (lf 532525) (lf 532525)) (node (lf 140202699612367) (lf 981890278594658368) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 8191020976244990836744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3359083) (lf 7010429357724455305228) (lf 872488965)) (node (lf 15235113123) (lf 1117021358502264843) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865442438) (lf 9371909854331165917228) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1071986469458690250) (lf 8265123247394833252438) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 85771235917852) (lf 828759098391920660) (lf 647215)) (node (lf 97318390292621) (lf 8486367050803601473564) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 116554944118836) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1103503963624030216) (lf 2007251) (lf 2007251))) (node (node (lf 954848892909928580) (lf 116553870114827) (lf 7305658338692754096160) (lf 954848892909928580)) (node (lf 1499315) (lf 1080958476085461032) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 8265105215404137693238) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 1103492971191943216) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 126452897726536) (lf 972874287944171562) (lf 121506572230797)) (node (lf 106115691372703) (lf 1144040757645852712) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 8634112159970596012096) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309875) (lf 828750301493461000) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 828750301761896460) (lf 11074183301)) (node (lf 1368103) (lf 1035913683047612444) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 1116987273641754668) (lf 15772377291) (lf 15772377291)) (node (lf 69826438324327) (lf 9372026971011221946454) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 105557411561483) (lf 8191264177221939052564) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 8265096193911231774748) (lf 4228259887) (lf 4228259887)) (node (lf 186922681532436) (lf 1035947767908483124) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523800679) (lf 1103473178103300116) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563860629) (lf 128652189450292) (lf 972885282389524512) (lf 14563860629)) (node (lf 11437512780695877238806) (lf 864791188308672552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 8634112154473037873206) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 1103512763743715396) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 1117009264881107028) (lf 999917876343980080) (lf 6375596055)) (node (lf 106115691389105) (lf 1144008871808237612) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 1117010363385823304) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 7305658325498614562824) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 7305703363693911605260) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 9371720694350722990108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832672909) (lf 981884780365135924) (lf 14832672909) (lf 14832672909)) (node (lf 131407411994831) (lf 9371999951612480929882) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1319057) (lf 94561490010119) (lf 7305703369191469744150) (lf 1319057)) (node (lf 16040452263) (lf 8855419025868775440412) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672326) (lf 1053968763756265524) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 1103503964563554326) (lf 2039929) (lf 2039929))) (node (node (lf 828750302433935496) (lf 1035927978913873974) (lf 855785095276511268) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 1144019866924613672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701903) (lf 1144019866924679232) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 828739306377019400) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225552) (lf 1008926169741606923) (lf 130856380727406) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 8043645201829859950636) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 1080992560946430024) (lf 15504007367) (lf 15504007367)) (node (lf 3391829) (lf 855785093397463048) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 999900281473581064) (lf 155653)) (node (lf 15100813471) (lf 1053962168632688730) (lf 999917877283504190) (lf 15100813471)) (node (lf 15235342531) (lf 8855301941074556616748) (lf 15235342531) (lf 15235342531)) (node (lf 16577781927) (lf 1144050653250650184) (lf 16577781927) (lf 16577781927))) (node (node (lf 106507) (lf 3473791) (lf 999900281742016524) (lf 106507)) (node (lf 26940786663433) (lf 963856087936040988) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 1080963973643681844) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 1117015860944076896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 864785690750451723) (lf 999900282413105174) (lf 3422724115)) (node (lf 35737416622121) (lf 8634085118581622439964) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653084887) (lf 1117021358502264884) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130745) (lf 1103490770692259866) (lf 16712130745) (lf 16712130745))) (node (node (lf 972878685320413320) (lf 1116992771199516683) (lf 1071957877390688292) (lf 972878685320413320)) (node (lf 136352328261814) (lf 963886874261880872) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424395685918) (lf 8486457142587358347328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 8190984947447971807240) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3514795) (lf 999917873659625480) (lf 1204359)) (node (lf 3422871587) (lf 126450683117579) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 8634031084182186917932) (lf 47834058006599) (lf 47834058006599)) (node (lf 58830516477995) (lf 1035944469373681748) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293049477) (lf 85770967253020) (lf 8191075026037589147668) (lf 95118293049477)) (node (lf 1417261) (lf 8486322014807327686684) (lf 1417261) (lf 1417261)) (node (lf 1974479) (lf 119852807815220) (lf 1974479) (lf 1974479)) (node (lf 16175177905) (lf 1103466580228128776) (lf 16175177905) (lf 16175177905))) (node (node (lf 46732801187861) (lf 1116987273641295883) (lf 7305793443383040573466) (lf 46732801187861)) (node (lf 864788446912544912) (lf 9372062967922403770396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564384981) (lf 1053942375476953142) (lf 14564384981) (lf 14564384981)) (node (lf 140204243271902) (lf 1103478676869480486) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143888236557) (lf 1116998269764829248) (lf 118759605190694) (lf 18143888236557)) (node (lf 1564735) (lf 1144034160575987752) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 9371927879724791709760) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162411) (lf 7305586267904576503816) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 8191020978444014092300) (lf 2483134469)) (node (lf 29140078370853) (lf 1144050653250650123) (lf 29140078370853) (lf 29140078370853)) (node (lf 180324806475784) (lf 8855419034664868462636) (lf 180324806475784) (lf 180324806475784)) (node (lf 16175177963) (lf 9371927891819419615318) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433745) (lf 1080949681536499740) (lf 999900282278887444) (lf 1433745)) (node (lf 130304007577765) (lf 963856087936204828) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 1144030862041055284) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1103473177566429196) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044239291965446) (lf 119852807651339) (lf 7231916398394055458848) (lf 10256777044239291965446)) (node (lf 3557187621) (lf 4832264232) (lf 3557187621) (lf 3557187621)) (node (lf 12765570287405265141786) (lf 9150548930943806783542) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 134703463465030) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 139647037456456) (lf 855785096081817648) (lf 990878240020267148)) (node (lf 12819292319) (lf 864785690750517292) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764448) (lf 9371999937318829768768) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522869) (lf 972865489569316872) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3506547) (lf 8191075021639542636556) (lf 188423)) (node (lf 56628540137507) (lf 6715389547731715719196) (lf 56628540137507) (lf 56628540137507)) (node (lf 1810635) (lf 9371981911925203976236) (lf 1810635) (lf 1810635)) (node (lf 110621361578709332567638062) (lf 8855446081551400173658) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214731785) (lf 119855827861544) (lf 7305631311597431685142) (lf 2214731785)) (node (lf 4228243495) (lf 9371900838335818137628) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 123152013983796) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 1103490770289606676) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139159) (lf 136347495333899) (lf 8191246169420499304480) (lf 14564139159)) (node (lf 135802102669479) (lf 1035927976698888232) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843421) (lf 9371999931821271629878) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 134704671572042) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 1008923973335646294) (lf 999903583229689918) (lf 14966595743)) (node (lf 106115624272048) (lf 8043600165833586163756) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603336999258325028) (lf 1117012562409111624) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 6494019600652427411464) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 7453340364479616499720) (lf 286731)) (node (lf 106113677893777) (lf 1144034160575987723) (lf 999917877686157380) (lf 106113677893777)) (node (lf 46734143692867) (lf 963864884029227052) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 9150548947436481200212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 117656804573195) (lf 972886380558991372) (lf 1155211)) (node (lf 1400875) (lf 1035913683047710748) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 954868679756480564) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 9371981940512506298464) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403094675) (lf 954857684640038923) (lf 8191237156723686408214) (lf 10403094675)) (node (lf 62126769446953) (lf 1053928081826021404) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 1144050653250650164) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007261) (lf 1103489671583268896) (lf 2007261) (lf 2007261))) (node (node (lf 10404368998033136959498) (lf 954868683447631936) (lf 972886382169604132) (lf 10404368998033136959498)) (node (lf 12013887643) (lf 1053958868151468072) (lf 12013887643) (lf 12013887643)) (node (lf 123710025195679) (lf 9371900858127027437632) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 5903624711100845686792) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3457381) (lf 5682263784414951669772) (lf 1335435)) (node (lf 11476967587) (lf 139646433263627) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8043744281021662281772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630361895557480490) (lf 9371981933915436531796) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 963856091224653852) (lf 828753600833699860) (lf 6346382602072256233604)) (node (lf 3020251173) (lf 9371765730346996776988) (lf 3020251173) (lf 3020251173)) (node (lf 1974417) (lf 128649974579252) (lf 1974417) (lf 1974417)) (node (lf 974931) (lf 1103478674856214536) (lf 974931) (lf 974931))) (node (node (lf 10537312403) (lf 105562176487476) (lf 6493992592248802672672) (lf 10537312403)) (node (lf 1080969475564880016) (lf 94562832187432) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136904298930389) (lf 8265096208204882935862) (lf 136904298930389) (lf 136904298930389)) (node (lf 1148553160883421374) (lf 1103492970520854566) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888187405) (lf 116557292929096) (lf 972885282792177702) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 1144037459110920232) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9371950412022486253726) (lf 9150593972437638709312) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326251) (lf 828747002958528520) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 6272586616372495335436) (lf 9463472261)) (node (lf 55528894275589) (lf 864776894657396764) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328513094792527882) (lf 8486511174787770613804) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177901) (lf 9150593984532266614870) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695883) (lf 94560953106443) (lf 972885281584218132) (lf 1695883)) (node (lf 1062946280693907620) (lf 1035913683047874588) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 1035945568885194804) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 1103489670241091596) (lf 2040053) (lf 2040053))) (node (node (lf 14429708439) (lf 6711312395) (lf 891813892027105312) (lf 14429708439)) (node (lf 34638307680295) (lf 123151745187880) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066907) (lf 8486511180285328752694) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 134706147819630) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 981901276328181844) (lf 999900284157935664) (lf 2214846487)) (node (lf 140200551833775) (lf 981879282806980652) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806339) (lf 1117009263874179144) (lf 6778806339) (lf 6778806339)) (node (lf 3522871) (lf 7305649318299359805448) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3424633) (lf 828753600296828940) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 7895981168451274506268) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832722061) (lf 9150666019036560490540) (lf 14832722061) (lf 14832722061)) (node (lf 140203907735787) (lf 1053962166686482522) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805715085) (lf 126452897726504) (lf 972867689532129302) (lf 10805715085)) (node (lf 11879702695) (lf 8486466129995403804700) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 1117015860944044084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1103469879702585366) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416360585) (lf 864791188308672523) (lf 828755800930730020) (lf 12416360585)) (node (lf 135802505322663) (lf 954868679756480552) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810589) (lf 981890277923422272) (lf 1810589) (lf 1810589)) (node (lf 3178773) (lf 1103512765488545886) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 1053959967663112203) (lf 999906881764573252) (lf 12819095703)) (node (lf 1597507) (lf 8633895976193365557292) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 1144037459110920264) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490121) (lf 972870987127537672) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 7453367386077380771848) (lf 548899)) (node (lf 15100813457) (lf 1035951066443415563) (lf 1071975471858434118) (lf 15100813457)) (node (lf 11953868501719538221060) (lf 1053936877918814252) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16644964582) (lf 8855419056655101018196) (lf 16644964582) (lf 16644964582))) (node (node (lf 1155085) (lf 774704900767711243) (lf 8191029990041315360788) (lf 1155085)) (node (lf 11745468587) (lf 1144000075715215388) (lf 11745468587) (lf 11745468587)) (node (lf 1958095) (lf 105559827677236) (lf 1958095) (lf 1958095)) (node (lf 24696987758) (lf 9372063005305799114848) (lf 24696987758) (lf 24696987758))) (node (node (lf 12013723795) (lf 981879282806915083) (lf 6051252716781923729434) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 8634112140179386712092) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571270) (lf 8043645207327418089526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826438225983) (lf 1103512761327796256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407060603027) (lf 981890281211904064) (lf 828759099599880230) (lf 120407060603027)) (node (lf 11946770586) (lf 1035945568885194792) (lf 11946770586) (lf 11946770586)) (node (lf 122610245099727) (lf 8634040102376557953088) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162407) (lf 7305577260705321746440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3408231) (lf 6272559594774731063308) (lf 1597603)) (node (lf 12013854883) (lf 1144040757645852683) (lf 12013854883) (lf 12013854883)) (node (lf 963883583311200390) (lf 8634040091381441675308) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411962027) (lf 9150666041026793046100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1008892087498440732) (lf 8781397857995132813332) (lf 647185)) (node (lf 3288702989) (lf 8043645193033766928412) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 963886874261880884) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 1103490769484300296) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14295474325) (lf 4832264203) (lf 972867690203217952) (lf 14295474325)) (node (lf 3691405347) (lf 1008900880973791272) (lf 3691405347) (lf 3691405347)) (node (lf 1117015867454570708) (lf 8855392018564662329398) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227907) (lf 134702523875376) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682651) (lf 123154362794056) (lf 999917875672891430) (lf 121506840682651)) (node (lf 12953575599) (lf 136347495727144) (lf 12953575599) (lf 12953575599)) (node (lf 23623114784) (lf 1080969471202197568) (lf 23623114784) (lf 23623114784)) (node (lf 3244337) (lf 6125039683181291503624) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 8781343810401557757964) (lf 10000375941)) (node (lf 94569074278532) (lf 981870486713860124) (lf 94569074278532) (lf 94569074278532)) (node (lf 15772278987) (lf 9371954890327439704108) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574827) (lf 8634112172065223917654) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433759) (lf 9328558120) (lf 972886381095862292) (lf 1433759)) (node (lf 1433647) (lf 1144000075715379228) (lf 1433647) (lf 1433647)) (node (lf 186922681647172) (lf 1144031961552699444) (lf 186922681647172) (lf 186922681647172)) (node (lf 8121147495) (lf 1103464382010146836) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551422750854) (lf 128649974415367) (lf 972881983854592032) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 131948911951912) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253867162) (lf 1053942375477182518) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 1103490773510832196) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1035944471588290644) (lf 972885283463266352) (lf 4228112411)) (node (lf 4362592305) (lf 1053936877918650412) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 1035945568885194824) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 828753600028393480) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40134925950981) (lf 3539321) (lf 972870987395973132) (lf 40134925950981)) (node (lf 127005875364007) (lf 8633850931400998748188) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613965) (lf 100060390408244) (lf 1613965) (lf 1613965)) (node (lf 140203907735759) (lf 9371981937213971415130) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879456905) (lf 136347495235595) (lf 972868789043773462) (lf 11879456905)) (node (lf 12819226795) (lf 981870487385358364) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 131948912345140) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781975) (lf 1103489670912180246) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942537) (lf 981884783385329718) (lf 7231916400593078714404) (lf 14563942537)) (node (lf 9076653869361651925142) (lf 1035933474257109032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 1053947873035092032) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162391) (lf 5903588682303826657288) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293661) (lf 1117010363385823243) (lf 999907981276201030) (lf 53330676293661)) (node (lf 5570617411) (lf 864785691287486508) (lf 5570617411) (lf 5570617411)) (node (lf 13208400238163494748198) (lf 1053968763756265544) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293515) (lf 7305703361494888349704) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 972886380290555912) (lf 1204357)) (node (lf 1335331) (lf 1117015860944044043) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 8043735273822407524396) (lf 116561454579844) (lf 116561454579844)) (node (lf 2031856) (lf 8634085149367948017748) (lf 2031856) (lf 2031856))) (node (node (lf 95117487743109) (lf 85771235524636) (lf 8191048004439824875540) (lf 95117487743109)) (node (lf 11745452195) (lf 7896026204447548293148) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 1116998268757737524) (lf 14966972615) (lf 14966972615)) (node (lf 1974511) (lf 9372063010803357253738) (lf 1974511) (lf 1974511))) (node (node (lf 7748434236364146507923) (lf 1053936877918584839) (lf 7305649328194964455450) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 9150638988642703196188) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061472918) (lf 8855301946572114755638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884026638398) (lf 1103489671851704356) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14698111123) (lf 1035933474257109003) (lf 855785095410728998) (lf 14698111123)) (node (lf 532509) (lf 1008926169741606952) (lf 532509) (lf 532509)) (node (lf 140202699612319) (lf 8486484164185122619456) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 8781316786604770230280) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 7231790286609372577804) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1144042957273284714) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 8265123224305089069100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458690218) (lf 981902373222563926) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 1035913685262712860) (lf 7231916391796985692180) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 8633941003393546321948) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 1035944469373550644) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 1103512759717183496) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 117656804573236) (lf 972868789714862112) (lf 1237015)) (node (lf 12282388643) (lf 1116987273641295912) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 963870382527004726) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326211) (lf 134704671359024) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 126450682888203) (lf 882806693443436586) (lf 121506572181645)) (node (lf 140200686117047) (lf 1144042956669141032) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321377) (lf 8855473088855513284672) (lf 15101321377) (lf 15101321377)) (node (lf 3391797) (lf 7010483398720960593928) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 7231844329804901122060) (lf 13221666949)) (node (lf 30239321546787) (lf 1080949679992406044) (lf 30239321546787) (lf 30239321546787)) (node (lf 129207314800843) (lf 1144008871808630828) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833839) (lf 9372062999808240975958) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 105562444922920) (lf 999917874464931860) (lf 1187857)) (node (lf 7449485359) (lf 8486457122796149047324) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 1053962166686400564) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 1103478675661520916) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458903) (lf 131948911951883) (lf 8191237162221244547104) (lf 12416458903)) (node (lf 101717107957927) (lf 954863182198259752) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 8855473083357955145782) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 1103492972668338246) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 1144030862645379156) (lf 8781650074967428808752) (lf 6375858207)) (node (lf 106115691389089) (lf 7084369473998944649260) (lf 106115691389089) (lf 106115691389089)) (node (lf 1053968771877191842) (lf 1144031961552699464) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3162439) (lf 7453232278088559411208) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 972874285930905612) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 819740897712701468) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906414733) (lf 1008906378532012084) (lf 15906414733) (lf 15906414733)) (node (lf 131407411994799) (lf 9150666044325327929434) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1450129) (lf 94567060111404) (lf 972874286601994262) (lf 1450129)) (node (lf 16040583343) (lf 9150566931048665137180) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 1080990361923141684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 25233924214) (lf 1103512760656707606) (lf 25233924214) (lf 25233924214))) (node (node (lf 972865490509791368) (lf 1035927976698888203) (lf 882806693040783396) (lf 972865490509791368)) (node (lf 12953526455) (lf 117653516124200) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701855) (lf 7896161332227578953792) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 7231754255613330292744) (lf 3293463) (lf 3293463))) (node (node (lf 10805829789) (lf 119853479051275) (lf 1071978769453793374) (lf 10805829789)) (node (lf 14161584323) (lf 8265006130714777223212) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 1117021358502264904) (lf 15504007335) (lf 15504007335)) (node (lf 3424597) (lf 882806691161735176) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 1071957875511640072) (lf 286725)) (node (lf 10805813393) (lf 1053962166686400523) (lf 1071975471321563198) (lf 10805813393)) (node (lf 14161633475) (lf 9150449846254446313516) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 963886875201421396) (lf 15503777959) (lf 15503777959))) (node (node (lf 221195) (lf 3506559) (lf 1071957875780075532) (lf 221195)) (node (lf 26940786647049) (lf 981870486713958428) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1116992771199516724) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017742) (lf 1144037459110953056) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812127763) (lf 94567060275244) (lf 7305793441184017317910) (lf 1812127763)) (node (lf 35737416605737) (lf 8855446047466539712540) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 1144042956669141044) (lf 122610110881943) (lf 122610110881943)) (node (lf 16711884985) (lf 1103492969715548186) (lf 16711884985) (lf 16711884985))) (node (node (lf 1269787) (lf 1144014369970962486) (lf 7305766427282834440228) (lf 1269787)) (node (lf 12819259563) (lf 981901273039798312) (lf 12819259563) (lf 12819259563)) (node (lf 123710025195735) (lf 8634031095177303195712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 8781280757807751200776) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3375461) (lf 1071975467697684488) (lf 1335431)) (node (lf 6644097059) (lf 128649974808587) (lf 6644097059) (lf 6644097059)) (node (lf 56630151028807) (lf 8855392013067104190508) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098570) (lf 1117009263874310228) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10537246853) (lf 85766739034123) (lf 828752501322055700) (lf 10537246853)) (node (lf 26941055131685) (lf 8633895967397272535068) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079631) (lf 123151745351732) (lf 16175079631) (lf 16175079631)) (node (lf 16175177905) (lf 1103469878763061256) (lf 16175177905) (lf 16175177905))) (node (node (lf 46732801122309) (lf 1116987274916986924) (lf 972886381498515482) (lf 46732801122309)) (node (lf 1080969475564880044) (lf 94561490010152) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136904298930391) (lf 1116992771199664182) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204243271870) (lf 134702523793446) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214830107) (lf 1116998268757737483) (lf 999900283486847014) (lf 2214830107)) (node (lf 35738356211759) (lf 123152013983784) (lf 35738356211759) (lf 35738356211759)) (node (lf 9371954918371161194654) (lf 1008911876358930496) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195179) (lf 972859992011096072) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 8781316788803793485836) (lf 4630618117)) (node (lf 55528357437477) (lf 774704900767809564) (lf 55528357437477) (lf 55528357437477)) (node (lf 180324806459400) (lf 9150566939844758159404) (lf 180324806459400) (lf 180324806459400)) (node (lf 1941739) (lf 1008923970986836054) (lf 1941739) (lf 1941739))) (node (node (lf 1695889) (lf 1116978478555529244) (lf 7305766418486741418004) (lf 1695889)) (node (lf 130304007577741) (lf 981870486714122268) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 981902372551442484) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1103478675124649996) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 123154362794036) (lf 7305703374689027883040) (lf 84023517546408279781031942)) (node (lf 3557072917) (lf 116553870114856) (lf 3557072917) (lf 3557072917)) (node (lf 122610379350219) (lf 9371909859828724056118) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 134703731900490) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489035404) (lf 963886877550231636) (lf 882806693846089776) (lf 990879889489035404)) (node (lf 17114325175) (lf 94562832252972) (lf 17114325175) (lf 17114325175)) (node (lf 1859683) (lf 9372026958916594040896) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 6272631650169745866760) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3252619) (lf 828752500785184780) (lf 319495)) (node (lf 56628540203047) (lf 7084324429206577840156) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941707) (lf 8855491092258906521644) (lf 1941707) (lf 1941707)) (node (lf 110621361578709332299202606) (lf 9150593986731289870426) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473609) (lf 123154362794024) (lf 972865490508840982) (lf 3288473609)) (node (lf 7449468967) (lf 8043744272225569259548) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 1035951066443415604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114800375) (lf 134704671129620) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805747849) (lf 136348770959412) (lf 999917875270238240) (lf 10805747849)) (node (lf 105015642841239) (lf 1053942375476805672) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 9372026953419035902006) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 1103503968053215306) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1008923970718318603) (lf 891820490707484740) (lf 10671579287)) (node (lf 106115624272032) (lf 8264961094718503436332) (lf 106115624272032) (lf 106115624272032)) (node (lf 195719848296484) (lf 1144034160575987784) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342663) (lf 828755799051681800) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 972881982243979272) (lf 548875)) (node (lf 123705863938193) (lf 123154362826848) (lf 1071975471724216388) (lf 123705863938193)) (node (lf 55531042021443) (lf 981879282807144492) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 981901273710936148) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 123154362793995) (lf 999917873928060940) (lf 1269899)) (node (lf 10994466657705893576714) (lf 1053928081825628188) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695947) (lf 963875879145439284) (lf 1695947) (lf 1695947)) (node (lf 9372026984762097385646) (lf 9150639026026098540640) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013707411) (lf 963864887586111532) (lf 972886381230080022) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 1080949679992897564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 118211661586583) (lf 864791188845625398) (lf 118211661586583) (lf 118211661586583)) (node (lf 1941725) (lf 1103490771094913056) (lf 1941725) (lf 1941725))) (node (node (lf 10671595675) (lf 963875882433953856) (lf 999917875538673700) (lf 10671595675)) (node (lf 12752142506) (lf 1144030862041055272) (lf 12752142506) (lf 12752142506)) (node (lf 140202833862871) (lf 8043744292016778559552) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 6124985639985762959368) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3506533) (lf 5903624713299868942348) (lf 1597579)) (node (lf 12013838499) (lf 1053968763756265483) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 8265105209906579554348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407546245347) (lf 8855491114249139077204) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 139275) (lf 963856087935844363) (lf 7231871355800711905300) (lf 139275)) (node (lf 24741897609229) (lf 864776895194464284) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079569) (lf 131948912115764) (lf 16175079569) (lf 16175079569)) (node (lf 811091) (lf 134702523547656) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 105557411659787) (lf 828752502127362080) (lf 14295408787)) (node (lf 1080969475564863632) (lf 954857684640038952) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 954863183272247350) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 134704671277094) (lf 3162371) (lf 3162371))) (node (node (lf 2214830101) (lf 117656804573256) (lf 8781532975879558823974) (lf 2214830101)) (node (lf 11732696719620923834398) (lf 126450683117608) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843297) (lf 9371954901322555981888) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 7453178234893030866952) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 7231817308207136849932) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 85766739132444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 8634085127377715462188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941677) (lf 9371954913417183887446) (lf 1941677) (lf 1941677))) (node (node (lf 1302663) (lf 94567328481320) (lf 8191237155624174780436) (lf 1302663)) (node (lf 1062946280693907596) (lf 1053928081825792028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8043744303020015894674) (lf 1053959967663112244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 1103490769752735756) (lf 2007253) (lf 2007253))) (node (node (lf 14429905047) (lf 9328951348) (lf 118759605141536) (lf 14429905047)) (node (lf 34638307680279) (lf 6711312424) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 8855446061760190873654) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 1103489673596534846) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 1008922873824018516) (lf 1071957878195994672) (lf 4228128799)) (node (lf 140200551833759) (lf 1008900880973856812) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778806307) (lf 981902372551442504) (lf 6778806307) (lf 6778806307)) (node (lf 3162431) (lf 972867688592605192) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1368199) (lf 3449251) (lf 7231871351402665394188) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8043555121041219354652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906463885) (lf 9372026947921477763116) (lf 15906463885) (lf 15906463885)) (node (lf 132507192090831) (lf 1080983764853358682) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 126453166161960) (lf 828753600967917590) (lf 11879456909)) (node (lf 12819243183) (lf 8634040082585348653084) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834291348) (lf 1144037459110920244) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783975) (lf 1103473178237517846) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563844233) (lf 100064618414134) (lf 7305676355290286866468) (lf 14563844233)) (node (lf 135801968320663) (lf 963875879145439272) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1008911876090298432) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 5460866824533992112136) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 1080981567373705302) (lf 1071964475802632260) (lf 14966579351)) (node (lf 4765294659) (lf 8855256905078282829868) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 131948912345160) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 828759097586614280) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 972885280778911752) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 1035951068926492768) (lf 15101075617) (lf 15101075617)) (node (lf 11953940559313576148996) (lf 1116987273641525292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1966310) (lf 9150566961834990714964) (lf 1966310) (lf 1966310))) (node (node (lf 80999653353768227677749252) (lf 85765396856839) (lf 7231817312605183361044) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 7084369465202851627036) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 1035933474257109044) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713584) (lf 1144040757645852772) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161207443) (lf 94567060504620) (lf 7231844337501482516506) (lf 14161207443)) (node (lf 106114751783085) (lf 8855473069064303984668) (lf 106114751783085) (lf 106114751783085)) (node (lf 8191327264458147414166) (lf 864791190724673590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640414) (lf 1103473179177041956) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698127515) (lf 1008911876090232843) (lf 7231916401692590342182) (lf 14698127515)) (node (lf 104465551409306) (lf 1053959967663112232) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202699612375) (lf 8855401031261475225664) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 7453151213295266594824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 6493920523659648335884) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 1080992560946429963) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 8855401020266358947884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411765419) (lf 9372026969911710318676) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 85770967482396) (lf 7231889370199221420052) (lf 385055)) (node (lf 11068262641749675245580) (lf 8265006121918684200988) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 981901273039798324) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 1103492968507588616) (lf 2023669) (lf 2023669))) (node (node (lf 14295408773) (lf 9328721972) (lf 828753601639006240) (lf 14295408773)) (node (lf 3691405331) (lf 1035922479140667432) (lf 3691405331) (lf 3691405331)) (node (lf 1794139) (lf 9371900852629469298742) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 1103489672657010736) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 123151745351691) (lf 1071975469710950438) (lf 86322065875085)) (node (lf 12953575583) (lf 139646433263656) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 1116998268758032448) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 6272613635771236352008) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 6051252709085342334988) (lf 11074117765)) (node (lf 11074289796) (lf 1008892084880736284) (lf 11074289796) (lf 11074289796)) (node (lf 14698504387) (lf 1035922479141126188) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574823) (lf 8855473100950141190230) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695903) (lf 100064618266664) (lf 8191246162823429537812) (lf 1695903)) (node (lf 3288719403) (lf 7896161312436369653788) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647124) (lf 1008926169741606964) (lf 186922681647124) (lf 186922681647124)) (node (lf 8121147479) (lf 1103469879568367636) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764245) (lf 128651921014836) (lf 8191210140623480274976) (lf 10805764245)) (node (lf 11437512784544503578662) (lf 136347495333928) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 1080963973644058678) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 134704671522884) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1035944469373550603) (lf 8191237171017337569328) (lf 6375596059)) (node (lf 35738356162593) (lf 1080958476085526572) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1053959967663112264) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7010510420318724866056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 828759097855049740) (lf 40134926016521)) (node (lf 819750800901554310) (lf 8855211860285916020764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810573) (lf 954863182198259764) (lf 1810573) (lf 1810573)) (node (lf 140203907735727) (lf 8855491117547673960538) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187977) (lf 139647037456424) (lf 8191102048734865047574) (lf 1187977)) (node (lf 16040452267) (lf 8486484144393913319452) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 136347495727156) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1103490770423824406) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139169) (lf 981884780365135883) (lf 7305703376888051138596) (lf 14564139169)) (node (lf 9076626847213796245654) (lf 1053947873035026472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 1080969471201968192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 6124949611188743929864) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808796176) (lf 1144031962157006934) (lf 1071965575314260038) (lf 10625612834976808796176)) (node (lf 6644359235) (lf 7822284272944942678060) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012120989734) (lf 1080990361923141704) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342667) (lf 7453277314084833198088) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 8191246156226359771144) (lf 1335429)) (node (lf 2617548835) (lf 1144037459715145824) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8265096202707324796972) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8855446078252865290324) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 819740903148535836) (lf 7231844334202947633172) (lf 95118293082253)) (node (lf 15772016811) (lf 8043600157037493141532) (lf 15772016811) (lf 15772016811)) (node (lf 16040714439) (lf 1144019866924613684) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 1103458883646619656) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 1053936879865249836) (lf 828753601236353050) (lf 1220629)) (node (lf 132504104607917) (lf 9371999917527620468764) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 9371810780636921724982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388959) (lf 1103490771363348516) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043492070650799079562) (lf 1053947873035026443) (lf 882806693175001126) (lf 8043492070650799079562)) (node (lf 434221) (lf 1053962166686400552) (lf 434221) (lf 434221)) (node (lf 140202699579599) (lf 8634058116775067467840) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326247) (lf 5682272789415183171592) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 7305577262904345001996) (lf 2483101701)) (node (lf 1351717) (lf 1117024658043895920) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 981879283478380588) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 8486484176279750525014) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 1035913683047514123) (lf 7305703368091958116372) (lf 1187979)) (node (lf 95119232770189) (lf 8855301932278463594524) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1053958868151468084) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1103463281961631756) (lf 2023651) (lf 2023651))) (node (node (lf 47832446984211) (lf 117653515960331) (lf 8191102054232423186464) (lf 47832446984211)) (node (lf 12282388627) (lf 1144008871808172072) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 8486466144289054965814) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 1103503966308384816) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 128651921014856) (lf 891813892698193962) (lf 720662262378037388)) (node (lf 140200686117039) (lf 1117024657037197352) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305049) (lf 9371981922920320254016) (lf 15101305049) (lf 15101305049)) (node (lf 3424565) (lf 7231844327605877866504) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 7305631306099873546252) (lf 13221798021)) (node (lf 30239724216359) (lf 1116978477548240924) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768067) (lf 8634112148975479734316) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438291535) (lf 1008926170010091610) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 9060286504) (lf 7231817313704694988822) (lf 1140957193)) (node (lf 3154468903) (lf 8634031075386093895708) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 1080983764853276724) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800631) (lf 134702523645972) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942551) (lf 131950724382772) (lf 8781532972581023940640) (lf 14563942551)) (node (lf 105015777091751) (lf 963870381587218472) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810651) (lf 9371981917422762115126) (lf 1810651) (lf 1810651)) (node (lf 3326221) (lf 134704671539270) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 1144030862041055243) (lf 882809992917844030) (lf 10805829787)) (node (lf 106115691323553) (lf 819749695013699628) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848542276) (lf 1008926169741606984) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 972868788104249352) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152083120300038) (lf 3383707) (lf 882806691430170636) (lf 9740205152083120300038)) (node (lf 8486322024707295297670) (lf 864776894657495068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970471896088716) (lf 100062269456436) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140203773485263) (lf 9372026973210245202010) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1204243) (lf 94561490010123) (lf 882806692101259286) (lf 1204243)) (node (lf 8781505959783715651750) (lf 9371927859933582409756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419007622332438) (lf 1117019159478976564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25233924214) (lf 1103475377529241626) (lf 25233924214) (lf 25233924214))) (node (node (lf 972878685320429716) (lf 1035927979182309430) (lf 891813892295540772) (lf 972878685320429716)) (node (lf 136902151184567) (lf 128649974579240) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 8043735284817523802176) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 7305541231908302716936) (lf 3326231) (lf 3326231))) (node (node (lf 106113677910173) (lf 119856096378970) (lf 972885284402790462) (lf 106113677910173)) (node (lf 15235326147) (lf 864785693166534700) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 1144042956669141064) (lf 16040911047) (lf 16040911047)) (node (lf 3473749) (lf 891813890416492552) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 7231979435594699227144) (lf 548869)) (node (lf 12953329821) (lf 1117012562409111563) (lf 972886384317087812) (lf 12953329821)) (node (lf 15235375299) (lf 9371810775139363586092) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 8486466160781729382484) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 85770966892555) (lf 7305793435686459179020) (lf 352267)) (node (lf 1333091880732508196) (lf 1008892084880834588) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 1144014369366392884) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 8634112177562782056544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3422773267) (lf 94567328710700) (lf 7453367393773962166294) (lf 3422773267)) (node (lf 62125695672361) (lf 9150593952646429409308) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 1117024657037197364) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521802424) (lf 1103478676466827296) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404098780955983101962) (lf 105562176553024) (lf 972881984123027492) (lf 10404098780955983101962)) (node (lf 12819259547) (lf 1008922871206674472) (lf 12819259547) (lf 12819259547)) (node (lf 123710025195727) (lf 8855392024062220468288) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 5534689829625983565832) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3391845) (lf 8781650052977196253192) (lf 1597575)) (node (lf 3422904355) (lf 131948912345099) (lf 3422904355) (lf 3422904355)) (node (lf 56630687899719) (lf 9150539918246993887276) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 1144030862041186388) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11610988677) (lf 85771235688476) (lf 7305649324896429572116) (lf 11610988677)) (node (lf 3288703019) (lf 8855256896282189807644) (lf 3288703019) (lf 3288703019)) (node (lf 1974497) (lf 6711476276) (lf 1974497) (lf 1974497)) (node (lf 1974449) (lf 1103472077786349576) (lf 1974449) (lf 1974449))) (node (node (lf 10182836931262867980292) (lf 1144008872412823596) (lf 999917874867585050) (lf 10182836931262867980292)) (node (lf 1080961229026328720) (lf 819749693805658152) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272279) (lf 1144014369366540342) (lf 15101272279) (lf 15101272279)) (node (lf 140204243140798) (lf 1103489671985922086) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 15944730714125) (lf 1144019867529101376) (lf 1071957877524906022) (lf 15944730714125)) (node (lf 69823350956087) (lf 1035951066443415592) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161129118) (lf 8486511185782886891584) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244331) (lf 8191029983444245594120) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 7231799293808627335180) (lf 4630683653)) (node (lf 55528894308389) (lf 85765396955164) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 9371927868729675431980) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 8486511197877514797142) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302667) (lf 1116978477548142603) (lf 7305793440084505690132) (lf 1302667)) (node (lf 130303739076749) (lf 1008892084880998428) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1008923970718318644) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 134702523580428) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 123154631229492) (lf 972874287273082912) (lf 12282159251)) (node (lf 1387137825643986964) (lf 117653515960360) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350171) (lf 981884781036519478) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 16443441336) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 963886874261880843) (lf 891813893100847152) (lf 1302559)) (node (lf 17114325167) (lf 954857684640104492) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 9372062987713613070400) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 6493992579054663139336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3375481) (lf 7305649320498383061004) (lf 581639)) (node (lf 88858040197222780681601030) (lf 774704902646890524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663117) (lf 9150638997438796218412) (lf 1663117) (lf 1663117)) (node (lf 110621361574202983892762670) (lf 9371954915616207143002) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288604689) (lf 9060515880) (lf 828752501456273430) (lf 3288604689)) (node (lf 7449600047) (lf 8265105201110486532124) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 1053965465221333044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 1103503964429336596) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 139647037456436) (lf 828753601907441700) (lf 12416458901)) (node (lf 100617327796375) (lf 1144014369366392872) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810645) (lf 954868679756546112) (lf 1810645) (lf 1810645)) (node (lf 3293455) (lf 134705074339934) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 1035945571099918422) (lf 909834889216999492) (lf 12819095707)) (node (lf 106115624206496) (lf 819749696892747820) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892455) (lf 123152013983816) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 7305676339897124077576) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 8191210127429340741640) (lf 286739)) (node (lf 123708011454621) (lf 123152013983755) (lf 972888583474593862) (lf 123708011454621)) (node (lf 55531042054213) (lf 1008900880974020652) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081639) (lf 8486484175180238897236) (lf 16712081639) (lf 16712081639))) (node (node (lf 1400971) (lf 126452897726475) (lf 7231799298206673846292) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 1080949679992504348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695943) (lf 981890277923356724) (lf 1695943) (lf 1695943)) (node (lf 9372022478413690945710) (lf 9371999954911015813216) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 981879282806915079) (lf 8191246163922941165590) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 1116978477548732444) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068487) (lf 7822284278442500816950) (lf 135804653068487) (lf 135804653068487)) (node (lf 16376496348) (lf 134704671227936) (lf 16376496348) (lf 16376496348))) (node (node (lf 120407194837147) (lf 963875879145439243) (lf 1071975469576732708) (lf 120407194837147)) (node (lf 12752142490) (lf 1008923970718318632) (lf 12752142490) (lf 12752142490)) (node (lf 140202833862863) (lf 963875880085143616) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 6493920521460625080328) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3539301) (lf 6051198665889813790732) (lf 1335443)) (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 963864884968865836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245323) (lf 9150639019429028773972) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 253969) (lf 981870489734168604) (lf 7305658332095684329492) (lf 253969)) (node (lf 3288703013) (lf 7822284264148849655836) (lf 3288703013) (lf 3288703013)) (node (lf 131956429406352) (lf 136347495497780) (lf 131956429406352) (lf 131956429406352)) (node (lf 811059) (lf 1103486371437723656) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 105562444922932) (lf 7010501426313609642016) (lf 117108525670547)) (node (lf 1466419) (lf 963864884028997672) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 8486457137089800208438) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 1103503965637296166) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 117657073008712) (lf 972886382303821862) (lf 88521223397525)) (node (lf 96114251527134608588390430) (lf 128649974808616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 23623114846) (lf 1035933474257403968) (lf 23623114846) (lf 23623114846)) (node (lf 3178801) (lf 972862191034384392) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 7305604284502109274124) (lf 11074084997)) (node (lf 94569074278532) (lf 954848888546983964) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198019) (lf 8855446056262632734764) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 1035945568885309526) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 9060122664) (lf 8781532965983954173972) (lf 1433735)) (node (lf 1062944631225090188) (lf 1080949679992668188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 1080981565829988404) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 134704671064076) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 126450682724363) (lf 7231979448788838760480) (lf 100615985488019)) (node (lf 30239992635415) (lf 126450682724392) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 9371954895824997842998) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 1103490773108179006) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 1008922874092453972) (lf 972881984928333872) (lf 6375612447)) (node (lf 9371810785588483047582) (lf 94564711301164) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181492323) (lf 1008923970718318664) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 6272640657369000624136) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1630343) (lf 3473785) (lf 7305658327697637818380) (lf 1630343)) (node (lf 127005338427555) (lf 774704904525938716) (lf 127005338427555) (lf 127005338427555)) (node (lf 1810629) (lf 9372062976718496792620) (lf 1810629) (lf 1810629)) (node (lf 132507192090799) (lf 1117012562409193562) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187981) (lf 128652189450280) (lf 7231871356900223533078) (lf 1187981)) (node (lf 16040468655) (lf 8855401011470265925660) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 126450683117620) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 1103478675795738646) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139157) (lf 954863185621057590) (lf 972870989006585892) (lf 14564139157)) (node (lf 7010591510958326464662) (lf 981890277923356712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 105559827742784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 5534653800828964536328) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 1080981567642140758) (lf 909835988728627270) (lf 14966841503)) (node (lf 5033730115) (lf 9150404810258172526636) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 136347495727176) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 7010555456314998652936) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 8191237149027105013768) (lf 1106053)) (node (lf 123708011454609) (lf 1053965465221333003) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295802051) (lf 1144008871808401452) (lf 14295802051) (lf 14295802051)) (node (lf 2031846) (lf 9371927890719907987540) (lf 2031846) (lf 2031846))) (node (node (lf 9887580933094851559428) (lf 85770967089180) (lf 7305604288900155785236) (lf 9887580933094851559428)) (node (lf 129204227498147) (lf 819740898920677404) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 1053947873035026484) (lf 14966972619) (lf 14966972619)) (node (lf 24696987696) (lf 1144042956669141092) (lf 24696987696) (lf 24696987696))) (node (node (lf 12013756563) (lf 94564711235595) (lf 7305631313796454940698) (lf 12013756563)) (node (lf 132503030849709) (lf 9371981903129110954012) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 8486367065097252634678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563640382) (lf 1103478676735262756) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10671579283) (lf 105559827677195) (lf 7305703377987562766374) (lf 10671579283)) (node (lf 532533) (lf 1080981565829988392) (lf 532533) (lf 532533)) (node (lf 122610245099679) (lf 8265123235300205346880) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 972858892499451912) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3457383) (lf 828743704692031500) (lf 1089541)) (node (lf 12013887651) (lf 1117021359509012586) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575395639430) (lf 9150548925446248644652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 129207851638955) (lf 9372062998708729348180) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 85768618082315) (lf 8191120062033862934548) (lf 647199)) (node (lf 97318390292645) (lf 864776897073512476) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 1008922871206674484) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 134704671031304) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 116557292929076) (lf 7231871362397781671968) (lf 117108525670533)) (node (lf 11289650596080848748562) (lf 1053936877918584872) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 52232909905995) (lf 8043744286519220420662) (lf 52232909905995) (lf 52232909905995)) (node (lf 3285391) (lf 1103490772168654896) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 9060515912) (lf 828759099868315690) (lf 121506572230805)) (node (lf 17114341567) (lf 1053968763756265512) (lf 17114341567) (lf 17114341567)) (node (lf 15101321433) (lf 1144019866924908608) (lf 15101321433) (lf 15101321433)) (node (lf 3277107) (lf 6493974564656153624584) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 6493974566855176880140) (lf 13221601413)) (node (lf 11544076420) (lf 85768618180636) (lf 11544076420) (lf 11544076420)) (node (lf 15772246211) (lf 1053936877919043628) (lf 15772246211) (lf 15772246211)) (node (lf 62129856897071) (lf 9371981935014948159574) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 100059182333963) (lf 8781541973183208931348) (lf 1695919)) (node (lf 3288719399) (lf 8043735265026314502172) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 119853479051316) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 1103472078591655956) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376981) (lf 128649974415371) (lf 7305793446681575456800) (lf 12416376981)) (node (lf 11437512784544503578646) (lf 139646432870440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 1144014369366769718) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 1103503967650562116) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1053958868151468043) (lf 972886382974910512) (lf 4228112407)) (node (lf 4362477601) (lf 1116987273641361452) (lf 4362477601) (lf 4362477601)) (node (lf 15772442819) (lf 1080981565829988424) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 7231871349203642138632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 7231916387398939181068) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1941645) (lf 963870381587218484) (lf 1941645) (lf 1941645)) (node (lf 140203773485287) (lf 9150639022727563657306) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879587985) (lf 139646432772107) (lf 7231916392896497319958) (lf 11879587985)) (node (lf 12819226791) (lf 8634058096983858167836) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 139646433263668) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 134704671146006) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139145) (lf 100062269456395) (lf 972874287541518372) (lf 14564139145)) (node (lf 9076653869361651826838) (lf 1080969471201902632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001951) (lf 1116998268757803072) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 6493884492663606050824) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884652048) (lf 1144031961552699403) (lf 122060287705182) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 7896071249239915102252) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 1144040757645852744) (lf 16040911075) (lf 16040911075)) (node (lf 3375445) (lf 972874285662470152) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 972888579313844232) (lf 1597573)) (node (lf 2885984291) (lf 1144037459110920203) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 954857685714108460) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076801099) (lf 9150593983432754987092) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10537279629) (lf 864776899422322716) (lf 7305631310497920057364) (lf 10537279629)) (node (lf 15771984035) (lf 8264961085922410414108) (lf 15771984035) (lf 15771984035)) (node (lf 16040845519) (lf 116553870278708) (lf 16040845519) (lf 16040845519)) (node (lf 16175194289) (lf 1103463281693196296) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190509587) (lf 1053936877918584843) (lf 882806692369694746) (lf 46731190509587)) (node (lf 132503030833297) (lf 9150666010240467468316) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 963870381587365942) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310257855) (lf 134704671260708) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1286173) (lf 1053947875249963072) (lf 891813892429758502) (lf 1286173)) (node (lf 434205) (lf 1080983764853276712) (lf 434205) (lf 434205)) (node (lf 140202699579551) (lf 8855419045659984740416) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408169) (lf 5903633718300100444168) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 7453151215494289850380) (lf 4630585349)) (node (lf 55528088969251) (lf 1117024657037197323) (lf 55528088969251) (lf 55528088969251)) (node (lf 180324806475844) (lf 8486484153190006341676) (lf 180324806475844) (lf 180324806475844)) (node (lf 1062978719843958954) (lf 8855419057754612645974) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 1053928083772227612) (lf 882806691967041556) (lf 1187975)) (node (lf 130303739125925) (lf 9150449837458353291292) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 1080980466318344244) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1103464381473275916) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 119852807651335) (lf 7305676353091263610912) (lf 10256632915856606773254)) (node (lf 1466531) (lf 100059182432296) (lf 1466531) (lf 1466531)) (node (lf 1558297154224209946) (lf 8634040096878999814198) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3482023) (lf 1103512762401538096) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 136348502523976) (lf 972885283060613162) (lf 990879889489084564)) (node (lf 140200686117023) (lf 1144046255204073512) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101304993) (lf 8855491103254022799424) (lf 15101304993) (lf 15101304993)) (node (lf 3473717) (lf 7305631303900850290696) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3424627) (lf 7453205258689818394636) (lf 1105927)) (node (lf 56628540153895) (lf 1144000075715117084) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 8855473077860397006892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291503) (lf 8486511200076538052698) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 116557292929064) (lf 7305604289999667413014) (lf 2214731789)) (node (lf 4228243499) (lf 8855392004271011168284) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 1117012562409111604) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 1103486372243030036) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376969) (lf 136347495333895) (lf 7453376406470775062560) (lf 12416376969)) (node (lf 105015777091735) (lf 1008906378532012072) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 8855491097756464660534) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 1103503967784779846) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 981902375571374166) (lf 891817192172601406) (lf 10805829783)) (node (lf 106115288670369) (lf 7822239236948668891180) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542244) (lf 119853479051336) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 8191102041038283653128) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3408255) (lf 891813890684928012) (lf 79174032212100)) (node (lf 26940786663461) (lf 85766739230748) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 1035927976698888244) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 9372063002007264231514) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 94567328546860) (lf 891813891356016662) (lf 1543675923)) (node (lf 1450033) (lf 1008892085149630492) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 1144040757645852724) (lf 119311441748167) (lf 119311441748167)) (node (lf 25233924214) (lf 1103486372645683226) (lf 25233924214) (lf 25233924214))) (node (node (lf 972878684649324680) (lf 1080963975456096310) (lf 118759605174308) (lf 972878684649324680)) (node (lf 16711622839) (lf 136347495497768) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418591) (lf 8265096213702441074752) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 7453115184498247565320) (lf 3162395) (lf 3162395))) (node (node (lf 123705863954589) (lf 1035947770123173978) (lf 8191237178713918963774) (lf 123705863954589)) (node (lf 13624729795) (lf 8486367059599694495788) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 1117024657037197384) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 909828288926007304) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p39697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e8604681e926e54e7e34e8326a73b091c916539b85f24e3e036938ea73308a412a47658b5a07e205dc765017501fe012801d00fd4e5e07d848f01b14dce07d9319892203623bbd31901311dc642487708ec7018405d80610ec621943bb9373027d4e56280817aa7270f540fa539183ae1e6a9c7c5ff04ed4e360439322a7170d4439b53898fb61d1a9c3c7810fb94dde0369376889b0fc422652ffa5fe02ea970c2dd25c14e1607d9380a7071f743f7c8770fdd4e0604782e901b14c0618f80d88fbf02ec98081408ebf02ec3af876310ea21943a387df00f2001c214445f8122117a9bfc06d05d60362126c24d072e0c323cdc3510f354df6062832aa6f700e404c5379895603629bbc60508711da63b480baa6eb01840a0444d8c4211329b9c34904e94dc63af80ba90f31a9c257425784ae09a242ec87910ba1aca9b7c6a706554db60308281007a01da9b5c74b0f654da6071828305ae1e6a9b3c3d506254bb60e380c101a61c4c33283af0d220f44195479b80c24c3c40a879b04ce003c00292eca61f01843a7877b261d4bfe97f826aa6cb1c4c1d747d190921f429b1c6a7064d4d861518322a6bf4c0c3c152f3802a02ec97987308f5320543d4535d81ae12ba9adc22b05991f963ea87e4a6334c6405d535980aa0af49abc22b049d1d863b080baa6ab4c9c0fa535384524be29a8c06101ba025403c934f8e961d5a9a6c4b90ade14f29a5c56f1d094d2625a84d2851b021c146534786f60dca9a2c6d1268715c49435341840e06fa99fc2eb04e94cf60ab815507c91d063a087fea67721fc406c87910194ce62d892830dfd21ae436886a8ecf1d9c05d52739012208c44247f990f21fe23d1c7a324e60c3299bc20f07cd4cd636d85750e3121ee43e887b258d4cce24980d8a663127c2d3479381d21e4a997c0650eca1e6405d865d04d94cb643a87a2a65716dc28c5329844217b4136479790ca1e5a993c78d0e9721943a55325834207d2990c06505064c82991c06301764c040a25321807601da3aac8770ea94b7e96f830ea63f488441252e78d664b9c4125313810e01941109313051e1e543d2c8770f494bfe97f8796a63b0194989531b8392068c05d809726331d7c43a8752a5fb0384158830e8f27022c02580aa8e7b194c62f47398fca02ec39e87688e5f1e4c3cd872f0e721d1c3f192fca62f1d8c05d52fda5fa01ea98ac8650fbd4c4e1108268a6230fc427b842ea61f01dc001813ea61b013c924530b8eaa21dc3d8530981224c1e24680d8a60b4c0405d47378e6e02ea981c8650eed4c063bb92ff90ca1d8a39bc7370ec91ed639c87b4a5fb001c215477390ea1dca97dc063007a038c96ec07701764b743a352f985ee01b41ae82748f0b21243c24779848e391239bc7370ef204fa974d2e90f254bde0e8813ea5eb21d43c9478190ee1e023edc8750fb54bce43b8760a5e31e240fb52ef8ef221243cc52ed827e01dc975c77325d321d43a3476d90ee1db2973c87d10b5498e0489262a5cb1ce43cd52e390fe20ee43c883a84af1e6c05d87390ecd0946128801d04ad4b861108266a5bf02ec3d792dd90ea1d7a96dc06d05ee08a413a52d980da0bdc114827690ab220c34a873f8e7e215296bc01f0066093a96ac05124794b4e24d85aaa4471b4491147cb8ce21c923a1c7430f954b4636685210e0d4b3e11982350d914a462b59290a59b13543ff86ff0e831d0443847458e8a21ea965c14d06e94b2636986faa58f1b4438c47bb90f21eea3a2c74510ce1bfa962c6df084e13e2961c0d70b514b0637586cb06fa1c1a95fc6d10dfd4af61858694a577499c01a52b98b6212cc40e92b78ff6135295ac6dd0e311f1643e87c4a56707c4958c133037d4abe36684bb0a4615a409984e6a55b2ff4955c397179d4aa625a84d4a54f1574387485f90be1aca3fdc86d0ff54a963728724a5471fdc405c87d10154a86405887d10cd4a7e29e929d8d66203c436885ea53713e43fb880390fa200a94cc38f07220cfc15047bd90da1ef294bc3e706330c8418c80d8a52b15ac04f820d03814a4e11c82f505414a46105809f03814a3e35b922ea51b0bc4150528b8e2a1a4c944c87b10fa213a943c6fb250b16bc941c86b10da2072940c6dd074e0d5293fc4b309a549f684482b123a549ee116822b072549e61c78393011e08ac17982a0a4ef0edc1c75275812212541ff845ea4e721d43d747cd90ea1f32938c06f086a1bcc219526f8fc249b64248778a4d710d42fc86010d9149a606580d10069499e116822f0d91499603784950865498e24b845ea4c31b9437485a0a4bf127c06c525d821e133292dc49124b3078c2d15257817e033410c52558c9a1c3a929c6cb0dca1c1a928c5bb249f1244257524d81a60862925c06901e601fa924c06900fd491e07b83df0655146e177868c8a2b146c35f8514a48b16fc38752438b6a1c3a920c48f0b4b01bc1fb84348b43169406a85a0a47f123c257523d80d203d403f523b83c616ec91cc4910b4d48de034848f086948d62478432a4671934918c6b9245f15ac387522d8dfa177c915c869104f21e441352298d72489e32692258ac61c3a911c6fd0e2e219c910c87d10f5487e08c819ca43b1b5c37f521b9b0e0e6461244c1897e130401a521986121a5a90bc23105e209f290ac56f097214ea143c25f050d) (ReplayFast.packedGroup 6 0x5226a468a2d0c8e5222a46c089010e51baa45c64d29132464a43c39d129d521631594838df651ee435883c92f751ec38686ef13d21b9451786cf0d8202144bd899b24ee51fc5008195117a0e84326891892f71bbc4f486e5145e1bc44bd86c10d7e022490e8869101a4854500839b117a06542a994818e3e0e3aa3dc6ef13d21b9451786f112f61ad4044947b13364874434880d242a2804387855f073622f2a3dc6ef13d21b9451786cf0d6a1b04042947b140251fe9a6947da8ee203aa3dc9e924ee1c3c0ca855b117a275425986ff10d21fe426a8123129d51e60f883e4a8ef21ac37f5475876e1c92a39c491095a0362a38c089010e190c5118a2d28df1724315546d896a1502a35c0650fc64c549729469a62e519e0058268a8cb0224242882281d7022c07580d8a8c715742ab546187ee10ca9f5c1f527d60252a2fc05904a9502607c940880f710ac9c4807aa8bb078c07c9318a8b7018c27b886324de0512a2cc1ab0129515e16c83d5075551562e88638a8a70b641ea87670fa60eaaa16c0e12859514607080450eed513e2b281c4a89b00fc21e842b28974e2403c5449a3ae474e21e91d2a88f0bbc34f944589261a22a21c08d0b1e162406c8023033951062c984c30aa150fe326847ca87b152c90f543b8dde1c92a1cc2ed286f4f44193543581e601460289248a8670f540e69354a863075c1a8813ea85f0fdc28893e0a85b011404c53b78b7a1c3a304c5d9276d181e30386090d9150ae38885aa8bb7176c36454298ace509e366870ea84b15a4387542388061004364542185da0f649b7541f891e10d2a0ec6730e45506e1518250a8331e040c352e9843a4db49748266a6df03ec9b75417834607d2a0ac06b03d60362a09c6ef0b1a1c9aa08d34f012d503e322863ea81b190ca05c66b0c794e7e177939e8d4b1a9438754098b760862a03c3cf280b0ce41c954038c960b3aa00c3b501b14ffe17681ef26e54ff619393fb8c9248ba92fc1ef24bd4fe62e8863ea7ef0fb421453f58cda03629f9c647059d4fc60848152a77b07ac03593bca7df07dc9f6c09727d71d543c553df893e4f7a92fc2fb24bd4fa624d851108714f9e3b78756a7cb4bbc13553e38c8618fa9f0c49b08654f7e39093caa7bb1a4430a53db8ace139a9ecc03900ed4f5e0a093d5a5de09b29e9c14124da1cd2988d3d101d64c429e8c6a10e1d4f3e1a4838281d31b2c387404b809603a492453cd89ee0512978c82325e14f2e17d868ca7931ea414847718ee21cd2163c2c70e1d4f1e2b3870ea78b1bbc39153c38c8a1c3a9dac72105f60f3a404c8090d654e8e23a870ea72f04140e4937b8ea61dfc0c35375812a4c6c3ab537187ee106a3d1c087054a087c3d1536987fa00d29b3c56304314d461fe83fb0d914cbe03b92eb25ed4ca6377858d0e454c6e3a58076a62720842d75311a76a12ba97fc7950f4a0a421b7c36f0d820dda3b1c06d0ec54bb624592ec8f470b543d1477781061dda12bc06504ad4bee03292fea4d70b94997487d81be4c6a43bc06f24d51cbe033872e90eb072c97d486d85b24d9a226c08908992196033932890c7120c988486181064d4242fc1cb2745216e037939690af072c9ba484d83964da2425c08326f5211616e931280f7018403d407780c201da03cc06100f101f6030807c830f02140c3426780ca099a04cc08301310a3e043828e831302140c4418b810a062a215c06708550256041809488970224225442980ce10a2217c067085d10b6033842c84db0194136426980ca09a2135c06504d5051603181448283018c0a0414380c6050a09fc063027d11260448448812f020c04b4291810e0a4241fc86d10bd20d64368834900f21b440347c790da1f1a414c86d10511cce43287328edf21943b7482390ea4dc2396c8750e591fb643a88448faf21d43f647c38fae1f0a3d6c7d70f591e863eb87a09043208c41048139046204a404c82310111ffe41187fe8fd7208c3f5483990ae20fa41bc857106d1fa642b87e89057215c41547b790fa1eda418c87d1071205e43e88308fab1f5442648158faa205a39dc8150e75212640a884a866f212419b478f90921e3a398c8770e611f6643b87d88f2321dc3c846b390c61aca3dcc8610d651ede42d86b2866f1edc19b473b8f720cda00ac73b00291cd639a80148e671ccc00a47318e620052396c72d00294d56071806126a94f060e982df07554b8603292e0a5ef041403192f6a77307249dc5377891e4dda99fc06d267d4b4637492d0a527023c949528d811e4a3291ac06f2469494607c925084eb01b413a427d80da09f213cc06d04f109de036827684f701b413d42a1811e0a82273c6cd09cd10d6037843482a701ac0a940ab811602aa276c6cd09d913a636684e889cb1b3427244eb8d9a13aa383c6cb0e0d487e046921e833b02340ce443780de10da21cc06f087110ce0378432a4cb0ffc932524b809e492a9dfc0f52619485e0369216a77b0bec99947a38f460a3a9aad35500ed4eee151824ea773021408081a1030d4ede2eb8034a643039499053b588ee49129d9c2d901ce0f54186525b8b76496a9d8c5c1095d10ee037843aa75f169c2d493ad8986155a9d5c64705994ea633587288fa720543e953a78aea30aa3fac7d50fe91dfe43a877ea74b020c07082b1008602529d1c0ff027d)) (q (ReplayFast.packedGroup 6 0x56b62b8853aab57172441288310c4956a632885cf0c49569e32680a90599253e296894ea7f3024404793f8ab4b0bfc34a55a3a3da401421e91f4ab433f4c8ce843d233d567e8c891a10c42469aacec23d0bbd566e4148852ab3314bc3835597900613eaac2c0cb0192024404786bd0dce1b94ac247cb8dda1f2aacac2b120e1564e12285e4ab231a6c257558f8a4a556aac6c21502f9562e25d858d0dde145aac4d2210e2d55fe048808b005a0064322957ea817190ca0555878ffe134aac2c63f0c82190c34655838dde168aac0c64f0e2d55ce2ac9572aaff106c23e557d8c9e1c92ab5c08b0032023c015956aaaf71b5c91655698116023c18e9568aae3022c0469570aaf3158428f8ec0aaef12144a6c66510921d9a474c2492459234e4698243049223a2469c8d3048a2532abac5c90bbd55ce048808d0b121552ab8c565041e0702ab7c091011a156c25e8556aadb1c340e0556b84aa0b3aab4c64b0599559e00c802b04a9502e048808f281521ce36b83570e871bfc3a18872aacb16342e155638ae214f29d6c091011a4eb2ab0c20707c9557e10481c0aabb1d0426a555b8dd21c1aaacc83f1101555e37485290e0d41860d39060aaab0bc41188276aaa74bac09f555185d6552211bc23704721b22aa7c6c904720e4aaa6d2150ade203440d85b0aa97021c16a8766aa9308a413b55478b7216a2396c065043a1cb2aa2c48507e217b42175543820a1f7aa4bc45f0aba525aaa0c0890906208aa9fc0e101ce3dcaa9ec61d054154ee36c8716aa73078406c55378d4e0f7c19240f781ee078c06c5535893a10e243dc87b10cd54ce2e4922caa6312d429e552fa4561bf2a96c4c50a1e100c364551f80d6547aa54c4c3295154ae2e485e2aa53545c06c808d0725549e34a95258e7e21baa25d44b0851548e99d853caa431fd400a551f80de1452859c2d705b642caa8ec5390891546e3c28759012d54660e88105030d11ee23d870e8cc718843315517811e0bcc06c55158c8a18eaa89c0ff020a40aaa88c4770e1d543e39887488fbf018c3ef550d85520884146550b80ba0952a84c05d0069541e2e986f50d91541618d864d01420b32a81c2d5043e0a94147550181ae0314a7fc07f04ed53f60f2811102a553ee28094f9893610e248cc49512314c160e593050285529ea5385aea9ef189ca7ac3a329e70a2c1c654f19026221440888390ca61894196c6a90e290c9619680c3064953be1d894ed86720e32a75c56b01520712a74d3ff07d1539e1d19478a9cb53542ba94df07461fe41f2881b29c707c42d854e18b8e177aa6fc4b309a9537640b8824a9ab12cca6a54db8aea4cd4a6cc5b129af208444254d5a66a13543fd8880a97314c42b285c2a963158438754978986154aa4ac6530e2d521e1d19334a8e315940744efd85e60f3a517c4bd09c92806321870e93ab127c34649bb87021c1a48cc3ff0869223e4dd888f1402159c4ea488f911e28bc365948712321c3c325861494671b2c92a4a2d905220f2511c6470e1d284e39f8696940302140448a1328da2802509ca13140315745004a13901e1fec25a84d3081e288a4bdc5710b61253e2ad84bd09cd22f643492be911f223c43494b8911f288c41d888f291a28b2447c83b29aa51c44068085011222f450994970e1e1ae4366888f292922f641d94d528e252c4406897b1466021404494af1402521c48c870f010a021c4a7839f117a0a640ca8efca96320344bd8a33010a02242ae94b0a9ab1be430854d38ff2209c2ee86ad09a5150e2be8542a9a312cc3fc84d2a99f12f4275549181525242a66c55d015206540e154cb829a532637b851ca9871bdc1b94eff907218aa760c4bb09cd266e37b814d06e5223e2ac888f01020214041894f072e0e7c1ce899b117a2464a6181951dfe154c76083b50766161c04e80d8a98f0a641c954c58ca618a2a61c3a30ab206541c794c18d761c3aa5fc20f07c952f61d1838ea977157422c8550a97325ec95f8a32a96f1fe42ba94b5903616baa59c6f7029a148c28b54b1940252be2b8853ea56f12d495b880ea95b21a437f54ab8abe52a60ca8552a94f206c40e87f910d6135435586fea93704dc275549389aa0474a48c1c5291307c42d949e9897a15424bdc9e9102220e44bd948929365244516548993d2204441c9489144525ee4bd8a130aca524aa52c089010e18a2980c3172601528e39194a18d6a1c3a4f4c9e912f6129c509549f8cea0362a4ec20d03fe0362a22c13309cd27a64bd8a13292e27a4500897b14261624a228551293e5274391549f92f6284c2c494450aa21164228868905f65274393544592f6284c2c486bf0e4e1c8c17d94450d724f0aa4ec6cf0dca28bc22c8a2d290652424f4c97b1426525c042808928da14fc2a089d50ada12c425c89e90dde147c289924109c9525e04280890ab21584a4aca0128da2752a47c31d07cd522e14c863a92f7522c0428089292a28b44bd870f0d9a1aec4a789d514460e7c1cb948d117a266c420927710260654a368a0092f725ec0428089292e2104409855d140214fca36856d13aa1c9c2b488bd0736523aa4bd495145a25ec04480870c52193ca4b8724a92b5254a45949ba92e1c3c35d894f073a2464a4cc2990719525e4a78397291d52562b59493917a0e7c4a75491a91a288aa47c3b71335) (q (ReplayFast.packedGroup 6 0x4662b23d16905061a9c8bb5645873e231296fcfa70e1d4a1613280d1017e4b7c94284aeac87159c760564188ce40f2942c06d00de42bc35390bd05064a1296fc43d216b432485a528591e2433e9428700a193009c00b86cd08363b8285ac0d1017e12bc353959100da58dc85690cf2176039414190b52c7e432285ac06d215a17b4172848900d6423c06880bf095e1a447d380cf019a017c011802501120fc4aea861d0c4242d415082a325be1c3c80781d10ad6067484a563f88c64f42b1dc03925b9211e06880bf00de211c8608edd095e10f485f963788de4f42423c84702d201bc7a391f1087a3e9cb0091e8908f01ac03481812c6e211aa33d3d1095d211e132853309c2034405f84af00da1a9c42395ff087a58ea423c06900de5644ad180d1017e12bc3538691019a01b4035805f2c7a47948f5919d21fa452424485ed0b520b9407181cb0e22199442387d50f2e519c3b4563d80de01b4035805f087a00fc8cf90ff2296471c17280e3039601dc3a387490e9e51943aa87b523de0c4c23381f3012e41fab1bc5232c6a10f406880bf00da12bcb1b86a7241a58ee8ce963985064712b1bc265294f23c4a5388deabd757ac006842eac6b13bc06880bf00de01ac87f914b095e038cb1a9121020a215c936874d2bfe01dc01c803f20fe11cc8f255ff80de01b48cf86a72bfd58d67d3806f1e863ea40378f43201d58ce270841aa7cf020c01c80970eae1d4c3a59303104601dc12e813ea22f06ac9f3504fa09e445c0d3905ca09f06ac0d0904eac6315747d4562f8da21c52b16c4590c711ce639c842eac57136c299562787e21122b12c5ed0cc9588e0e895429f5303340118f89a45e06727b9cf711f163db40d18f889ee33dc47b981a71f513dc60d581a11ee1588612485e4a7cf025c9f38128ac3f0b9416b90050d3a3fb2b0ec013000a01eab0bc3a329a9584e2e385dcac1f12cc962560d863a0fa2b05c96d04be2372ae4d60b13555136b0f88dea41b009c00b841aa36b0cc4b11502587da51324b4c6e92c410dde1cb896884cb583c1bf961706ee587413248d584fe0a047fb4265819e01b40348017004a584c348825504ca3f748b4936f0d3600f4ae49199236a0a1407282db2c5601da132c017004a5834b0982550c1e099446a82812c4d23560348fcd05065892132c691019e01bc46a88eb04ca1a6c812936f241a58b48eb502580de01a481285ed203558b600b802504aa01bc072920d231657249b6962ba6d60c3a906c8dd004e005c21e85ed084e48344709621083558a62b39254ac230344066806f00d616a4b0885a6ac4f01b40348fdd019e005c012936f1fee095413f8fccac4b033c00b802526de09548bb56238b8e538437092e6ac4301bc03584bb0a31587e4e9825f12dd583606880cd0dd25832b0bd60f07020ddc03691b32c32033cb0f837700de4844b0b96130c1e237421388eaac3f0a0c9b791d8ac3b0e04b07561b8ace4f0ab0cc0692045585eb07838100d60ddc03785152c2b26341cb893aac1f0ddcb0791f6ac27034405f84ae93cf279c4b8825f11c158462618518ac1f034406687072ab6583637285a8a01f4a9c7d3c0d1017e19242574a2180d601a47d38351201d0dde294870506ee0344066806d0b5246941bb8a21019a03442d4870500de56448f985ed23f52886382837701a2033429785290b52034405f8027002e12bc30789b913a6288420d840f23d5582e45181231261582638c9607a6262212b02c55f032a06fab01c7f909b15806237870eabfb0edc1f355fb8abe1c3aaf9c06d00d60f1419c8378a78f1a849e348e785060a048b843778dca14bc29487052be6034405f84af2bf61b9430788e72bf2009c00b841b00d258041bb89b913a628842078ffb050245ea1bbc027002e106c12f83772bf9580603780691ffa0a048be43778bda01bc036806b00d2568c213872106ee25c2473c027002e106c03788e111ba237c47588e7084e103c8f255ff80de01a47fe8283238d57f6036806b135a26ac4d989b9136e1b7c259825f0b8e25b41ba832f10ba52d2afdc0d1017e01bc0368069004e005c8cf8fd3095e1a9c8c9841b233a57e421e9167050a2372afcc0172bef009412a55f5ab6652d2404c6df10124b12af9c7232b23034405f9590abe301b403583bb06dd57be32692a6a8af0734a2b55ed8dee508aaf5c2d728d557a616b82568e5f1cbc13455e786720e3aaf2c21d2bc70b9413455e1a4d210d2aefc49d0869577630295488d1f031406187210d1d576e3788724abb30b6c0709316abaf4b3c13a55d58896198442487f2aba714e40c555d183a204140a255cd880e1b22ac5c2dd04d951062ae8451288127be4f786d728260edc1e28d1b1cab0e5c64141558a3e55e4ab281552b1527be36a86d71a820f1436a86cf0da6395439387250b22163c34189ef13da5732ae7c8391021573625480d8ab970dec1f255c9ab92239c1218948ab93092412288ceab8f01b413b802b01b1571643488270bb9570e33895c18dda1c8aadfc4bb0dee1b22400c40f09b21ff4400882b0f86178cadec6af068d56ee20795b98b921772adbc6f107761c9aa78c57129e21ab4355862525c61c52a78c57129e256b2adac247068e1efc3e0882b0ffe177c35684d4ab67103ca6944d18d5a13442f155b190a21a5aad7c45908f9) (ReplayFast.packedGroup 6 0x129c2e091490a4e14c407189ed111647fc4f8834f2a4e1c02856c22506a63f1421e908f00da05bc86490ad216a1c142b18527250a47fc85d508f80d643f40b7908ea19717048a450c5894e186a23dc47908f54246348861aa09308741334f8d80da01bc85782d705c60b9485e90c521ae0f6434e8f8c9f8b11bc7e24f978d8e1b0428e48e5884e46ba212c6d50dfd0d4e1a9846f084a01bc0348f9721a610f48654425a94e0d4e1a9822500d6017c01288e52486436421e901525d2475484890fb22120394141847128be491487590e5007a11cc0e784252091475611290d906a6239421e92e909ee15b4a8f8fc523aa474a974c06d1f8a46aa904c2a92381436647282252412490c2b6806f21b2434a921c0d1017e01bc25792431eba4f42921c0d1017e12bc21e901527a1484e072828305ae208c3ef8747000601da907c74700ed4826472806f06a608942b6951f00da01ac8f89101234647248ffc4f723ab0a0c47048e580d240044728069224b3adc96f48e5844a23942b690d982ce170a7e2cf9b1f290d4e03483531f2e0d4c7e2843d21923e548654fc5819e01bc0358069218205ec7ccc3df26dd23960348f9686a701a41a9900101a202fc03786a7095e47c40358069087a40548f48471248a06021a9c353044921e61cf88aa86a715b406880bf02ce170c43c422586a623947e282250ac63e6421e8563219b405406780bf0d4e426a7cccfc5044a0d4c4728f98a113088412b4f99887a3e6480acf9b1ea93e6621e80cf00da01ac02f80250e1e11c490591092356474c2dd846501ca0b5c8ac920903961934322847709020a848448f99237d211e16e931c844b3f14472806f06a6089480a85bb22c2038c03691af108e0094866936d28be462a866c06b00de44342dd91610396038c03691af019e033405f805f0e8e1d343c781f703f2067c1e8936f23ae0b5c42683d5069248041e793b52886484c89294650346483c233908aa1670a04974509ba4aa0c9a7ccc0391f314056037921090f721ec95f4fcf8c961c3a7e2c35311ca586484d8fcf1f89109616b821d05621ddc04c84250eae1e5c1344fcf80d23ada7e2d5f9094e16ec2da80cf017e01bc035806900be009480d8fa51f863f3480a81cb00921c3c232864d0c8a11dc80f832705423e042408ff71f9e037c7e28776a14709fcaf4509b86a62394b0c84711f36490a7e7c06d00d20b5c16a8fcea1271fa42224fc585520ac47e24f9b804e005c366841a9f2b11c438748e586a6089403488e50b6e3e527ccc2a90eed3e560b790029f1b033c05f832a94330654af34a0d8de257ca472c353044a28344724a1188ca1c3a506c43d00de16dc50648e586a608942db88e4941b05bc8f948e58a5a23924e6d1ff28424752472d20d02de47aa459c5b723d50d4e423822514220d4c45980d1017e01b403489cd1fa612bc3538fed11ca09fcb2749cd844a05bc1a948b3804e005cb19843d01a202fc257806d11ca05bc8ce86a72c710d4e459884700d227347c68353202a103c5064353908e099450c89cd08120d4c3804f8d908e28449068671887a034405f806d235612bc353867123a52846423822501a202fc037806d00d222cc508901b235e12bc353867123ad2846132806f00d214cc0b4816f2c6a3ff2459c847044a04cc444c8b3073e251226dc06f00da46ba1a9d60310d10896034806f044a43540358353108e0894034806f1f2601b485780d1017e12bc353867121790896112843d09b642d2338c28311c9136e112843d0ce24324036806b00be436c8589093219a17042de90a308e21184444909b1f52154426d920c911304140e580e308c211cc86c90430902068c9f3467180d201ac1a9c5b70b7605ea112c84700d23e643388353044a3e421a9c06b00d22224293817a844b13bc034806d1f1a01bc03595912ca23e6c7c585ed02ea2844379860d0d861462111c22504461eda1a7c5ed05ca4c5c98a842f00220fd41f9932306a60d3c7c7c6fb13c71edc43348898b723e5a338c0691f2219c47c581751f2d19c60348f9900d607c40bd85b700d23e6442380d1019a099444689e30b52168c2998427097a156c50884eb0e2201ac0348f87039601b47c680d1017e017c25786910ce211842398f9b1f2a3db417280df2aed211e06880cd017e01bc036806b00d2017c2d6884704ca22247c98f911f0e3e647cb84af02ea3e2c0e596530a66168c2b38535097a13ac23084731f2a3db4044848107e2112406f86a72b221fd47c790b30ed1594e2d684ef2ca301ac0348f870396034405f84af00da3e340378f9300be1a9cac88f8f1f3642cc07384890bda5934217800d00221f7ab26c7e1262a49b498b8009028122262d6884700de01a44448ffd02de406a444c847111201a4b26964fabf23f22b26c16f1112211c03495f91f992226423888900d2593480081691f7159360b781671f85529e01180170ace15ac09c488981a202fc42384af2b221a9ca53816f00da01ac0348fd31f4240147f6821d039612242f6827f01ce2224af454a781a202fc42384af0d4e0994b26806d00d23f747fb827f294d59362b38fa7284d4a1638790cf8d46186a423c847250a05bc8675647810a21f2867d0cf2c8d592e3f78794ac930b8c3cd564781a202fc257928504ca01b4012945f11e2591c14082850d4e)))) (q (q (ReplayFast.packedGroup 6 0x45440eb82e306a250c43cd877b05021f4c89883ab07a20c8c15182b70eb644fa7d1c0cf017e01bc1ec8389227e4d843adc06d00de44e411082dd01ba0a343d4875b1095102e112806f00d60d3c87180ff00da44e415e932105ae1d1c9968773286245442058fa320ba413c1c4950d227d3e8e11282bd069e01bc205819f00da44e4990874f0f6a0b5c14180e5017e005c05582a307360c32205c06f00d6438c07f806d22724c843a387490eda1d54072803b00be04a47d191570816025c7c5905d227e4d64898872d0112119c8af4fa380de11cc04b905c9f27089408e88af80d601a40bc434f869e072c035806f039e443c0e490df044a01a408e88af134716dc0bd48af80d601bc77a80d1017e3e9c2578887ac624f421a7c2bd044a038c01d80d1019a02fc0378023069e3e9c25788af13463e4c38785670ad61574237819d209e221c4548fa308163f2c3ab8a3d0d4e41e414188909f97038c01d806f00d6017c3a5807726423efc35390f89f7f4c0c07f885f04b61cca7d1c06f00d6421c8829123272e28f27c9c11d00de01ac3858f9b1dea3d4c76681c501fe06ac88b8f03881e22d24d1c0d1017e12bc7d3806f00d6017c23384750e1e1b343658ef51eb602247ae85330d4e1a6c2778f371ec2121490948af81a202fc25782bd00de08940368f29115e42d483748af80d601bc03690f101fe3ca47d380e3007606ac51e91170eae1d6426793030f1e215c8d781f709de14cc132856f0e1e403c2b588ae869f0af411289a30f1a0d3c3a5806f00da3c0c7948f7d235d3c0e0718069023a01ac9b68f0302f63df62de95109e0701bc00b802504aa3c721a7c2bd044a00ec3c58755023a01bc036806b00d2017ca27834f110e05ec29685270a6222a445588c509661b5437d886f10ce1fa4401843f09fa102c07f8a3d0e62088c83749a38b5a0af407181f7069f03340cf802300de08941a7904f033a15640d5907f1346431c84549a380de3b34387434f8342067c06680230ac60d3c0ce84670ac601bc4d186b91eba16dc2a849a38ac654421a7c06f1e06544215ec06f00d208940358eb31ffa3e8c07f834f2036268c7df81cb02824c0c3c682bd0b7a3df406f90d89efb16f42d6806900de01ac7d181cb1d6607dc0d590d8857b01a4037806b1f4608947fe834f13463efc0e580ff02821dec3da877500d201bc7df80d1017e12bc3488f93057a01040238f7d08e6404215ec75500d201bc0358fa301fe01b47ec805f147a3df4239901108ce0af480c8fe707de3e2a15ec0bf002e02ac151806d00de01a47ec82bd05723f2c7f9827f05ae039c1874a3d835628f215ec0bf002e0af40554f9380d201bc75993fa9f17021c11087309f0f010451ec0df012d268e037806902ea406a3b7c6f706f1160e3b787828887158c9e8435383564fba1a7c22500d201bc035834f06a63efc08e8583088605ea446c04101be445a221c22500d201bc7fe80cf0e0a110c3f4886f0e0228f4446837b11e24dbc4d1830b1fe52236034806f0b6e4074382856300d63e8c0e5806d1fb23acc4c08351201250847f980e72a221c3c7be804121ad160e112806900de0d3c759811d0b0616f49e8458386a601a4035817a86a701a403785c120350d3e277806900de3ff475980d1017e406c2578705278e14ca112c06f00d208941a9834f0b0622347c3816f1f253e1e035806902ea05bc7c38f8b09ee5942446c0d10b0602fc257834f1f8a0894037806d00d601a402f8ead1ffa3f4c7d08ffb090e076427b83ed2b221a9cad18fed0bda10bc3f2888d1ef242d623a93d08b070d3c1a985830e0a16f486889ec911b020c16b80e10ed1160e2c1834f06a601a42e08fb88b0722342d6834f1f8a0d4c112806f00d2073c85a8ead1ffa3fec24383ed0b7a160c85d95111ef142ee3ae806900be020c06f80450ed20b8c16e8ff91fca025c0d183891f55160e034806f1ffa01ac7d084f7090e034406787e5102a10bc2c185e70bda1c4485d9004a1b354447be50d7819e02fc037806900be0094326864508ca0a8480c8fe709060b743bb82a9064e3fca85ac3530b7a435c29890b4a1af0d4c1a7870f21a301a40b78e9ea17b549434950bb8d361a327c6c06b00d23a842de870513d922361a7835300da01a47e985bd0e0a01a40368ea913d90d3e1a9806f00da0d3c446919f02de42ba4f6d0b50e1d22361a7835300de42ec44685bd13da3d0c38749ed8b7a01bc0b78ee30e1d22361a78353111a27b4037817502de427a4f6c34f06a601bc86081692295223606880bf095e1a444f6803f069e0d4c112806f00be07c407181cf1f1a57fcac886a700ee47d4b1e874709160b9444688229f1b073c07180d1017e12bc037805f02de3e34ac886a721ae42f4245828300ee1d1caa0882321a2020cb2050d386a22132864c6f30a3942ee1a990bb218f1c1485a50bb93da00fc1a78353044a033c05f806f00d6017c01290ff0d42119484781d923de452c326864508ee120c07182a120fe46f416e877705520c9c8e350b58d42186a856c2b10131423e2e08fa693db0d3c7e2835300de47940b790c6911721bc380487d85ae21f21a7c43d044a121c7e2835301a202fc037806d00d2017c84781d909ee42b48ce834f095e564435395a3238a17b407282832bd6484a1a7c06d233a13dc0ec848700be) (q (ReplayFast.packedGroup 6 0x186a094c0ff0fbe208c277876b02511fb63c687892606208c3adc42302811cb606f93ea8ce30b1405a834e8b0349bc21744db8b7a495205ac7050d4e186a04ac34f058a05d415e822501a202fc21e8095016a11cc7858581228611dc35384da8b0301b423991371e1603fc06880bf26421d1c3b983ab22b616dc210d0b5095d02d604a82bd087a0d3c162817500da02d47e29136816b025415e843d069e0b140ba80d1017e02d47e28f0b0e0a1a9c86784da816b02541a782c502ea0af41128421016a03740729056816b11840ba80ff01a202fc05a93210e8e1dcc1d585810ce2418c34885b7095d160699087490eaa00ec2c08098816b00ec07f805f20ae02d4afc912a8ce300ec07f932105060b5c3a3874f0f6a0c3c2c0905f2bf202241f8872d20a9160607f93210e8e1dcca1887490eaa00ec02f80b5012e0aa40d395f9225e44a41c491128843025415e843d044a0d3c162817501fe034405f91430e0a4c8414182d70e8e1dcc3f688f1075650c443d915b229e23d42db8721095e457434884892c49025615e843d044a00ec1a780ff01a202fc02f80e3039602542de84af08de11d4231867108421a9c83b91d1035612049f34095857a10f4112834f058a034405f805f0b02108444884af012a1a9c06880bf08e612bc79a93d0812b034405f84af00be1084071843d007603fc3ad86a720ee025405a91729123038c07f80cf0b5a16dc29688b3241a072c07f889126061e340fb81f903560f449b79076916716b40e580e3019e02fc00b847311224c0c936878d0e9a07dc0fc936d033e0f4405584a706563cd4163917291230eaca1889cc8b030af421e8225069e160440ac531218916060e580e300761604338875b81a202fc7cd94668ce3034405f84af00da017c83695910d4e020c51e91ad232a1d4c24482db1045160606880bf095e01b42398f2727a104a62c081288843072c07180ff26420a0c16b87470e961dcc97a8857084e108ca3440958356020c071803b00be005c012842100ee19c43ba875527760252338c1cb01c600ec07f885f10ae097412d841f08464bca2c0c4cf0a6510860d581cb01c600ec3a4874d0eaa1e3c04a839903e902d6041821d016a4db420f950e816b0874140808301ba4db43a3877325ea1cb40a08421016a09a223dc8df1122048c467434f844a04740358069069e05ea1edc1ab034241421a7c3db069e16eca8f85bf08f60af421e806d2356482c86691ff23a50f6e1a785bf057a11ec21e90151f290d3e15e82c50b020d3c2b684f72a3e27c41c09614869f0af42c0847b044a0b1408e806b00d205ec132843d202a3e9c387806d069e11bc1ed837b235647f41a889808b030af423d843d202a034405f84af0b0258dc33845818e0221c44108225023a01ac034948902f511ee112811d00d601a40bd80691d6e01b47ee82c5057a089423d8fa70b020f6c806870f06a20dec103856712de227409189288b0301a415e822508f60d3c892447b81fe033403480230b5a16eca8f902303b2121c27b83ab0efa082440a88ab0b0214d40ce8faf034e14e47c08467203d0b1603482c520023e4c2e080d1017e12bc7568f991ef258fc15e8069058a3ffc2408089044a11ec7fd804707da40040358fa101fe01b47e98ead01a202fc02f82610eb63ee484785c1095e587c35388871fda3eac07081d10ec11d6e041806d00d23f4c067805f004a1fbc3aa87311f16112c10e8fe50c3a3f2415082a3056e02640708fec84c3010404180ff039628f406f87570ea64c0c399882304c204fa162c2c501c6039406e82bd087a1d6c8e290751f4645023adc2c501c6037415e843d01a202fc35384af0eb611cc86591e88eb741642e09080858b089416282bd087a034406780bf00da3f148f48f41233a4db4990917b238a4d8c35386618586136e9db84ae858b0b1423dcf931f36034405f847b0b8258dc257447b80d2089408e806b02fd0eae0ec84f702810b163a38773057a10f4112806b23d243f407f82c50b8222cc8a484f710ad0b1615e843d00da46743a787b50e8e1fb497a80d1019e02fc0378069004a12bcac886910d4e568c8e284890bda0b6c141830f263a1984151953d23750af611280d1017e01bc03682bd058a0eac7a1919f08f6170425795910d2257fc35391f5238e0b6c07293210e9e1ed418983d1069e4f4223dc22500d60eac034811d02fd0eae162806f0eb624548eb891507563e6c11282bd08f6039401d806f09b64c843a387490ee61d54afc908b00de025c04c81a7215a0aa4484911b071245b27d1cf9b1f33034423a9310922b05d4162490980de01ac874918501fe50c21d5c2c5057a08943ad806f023a033c012817528920eac2df84ed1f3211dc326864505423e8c48a8909081e481a7d1c06f2412422a7ccc3ab0b7e01bc7d1870e87571d6c7d383ab07b63e627d1c1751eb93e66037817528920394037806d00d644348d7920105060b5c9c843ab80de05d47ae83aa8eb7033c7cc440b8c92193419443ab8e1e0d3e06680bf0ad64d9a162c2bd044a01bc1a7914b081645141d5875b058a01bc78693a28eb701bc78680cf017e005c9fe80aa875701bc01d905d01ba0eac3ad8757012d1d6e037806b21c603fc0369139260650c4a109150875701bc82e80dd00d6438c07f806d2272033c05f904f1f46) (ReplayFast.packedGroup 6 0x7a44c0412983d204a251ec04114793f9e2b1957e9fc70e04acc4fe1874e4ad27edc1ef27693f562af94a89fa3078ca04485f80c6217a425c0dd109525a629089689f970e04aab4fc783d250f27e2c63325253f062f6872e9f7f06542aa4fbd832a3eee2a986c707253ede24f82f501b13ed624d850128c1232e09984ea856b232c15a4fb3872e0e7448149eb811227ac90a8a049f631b041c64faf85fe0f9a7d6c2150b8523061cf88c09f4b245c3238a249d6b065475a4f9d845209d2465c8cb0c9a0e7448b48cb873a1934322891f291a172441e88291086232a4adc33906e1210e12385de856b19244ad82b50c9a210a468c8290bbd210e47e830711a11eb636d8714856b3e947ce88430f5a0ad27d4c6530d290ad615a864d11f90ad64688083010e0ad27d3c6ed28e93e963228956856b252c12282b49f47193c7cfc3bb2bb53e76a46894a9f370914a70479f85d609ea144c24505125384413879e9f3300bc00d82548ebf1d7c000800d28953e561ad82789f2708a413c4f8d8d2e54943804f8b8d8e0dd27c3d2eb00f13e169f881829f070a949d94f8189320bd431a86888e5f58743974f7f893e07bc39085a69ef70884ac54f7780b204e27bac39f07422f5a1edc3db20c244626fbcdf31bee19446fe4df38caa194c6f949cd807227327b8c50b25a53dbeacd86949e07087417182669d6b12f42a94ea38d924d4474ec5d500691fb636887ec94430fdc91a4a118bfa577a4f6c635292d0afe118928c84a7017412982bf2c01273606e93749303125c2a685a692df19142eb84570c71245648a896f14c2091c537496f848609145444915948a295c1248a46921315947e7487d8076039403b468783d60f3a342c68501ae1a1a210c29905950d4e32a871711021f1c41a83550d5e17c2162c2eb04ed0af69af818a844b1b4c2e395c50df902d62f695e2812b01ac15e8095016a089421e8fc52211089603580691f4902d60358069012a0b1415e8353016a08940ba8f9e844b10f448a806b02ea11bc87040b586a6025416282bd044a108401d843d121225bc96f890900d601b402f870d0aba3ea4237846321de411c86e9107016a020c240887d21ed25be23a8915887a242496f4421844a0254035806908423dbc0d580411d420d4c51e87530efe3e9c48a855d1f523e7408081c9030d2456034806b1d421c3a478c56b0389108604a835300d201ac75080d1017e10821a9c095057a0894478843d121200ec2de85b70b8216b4035870f1efa11c4870910b208e038c0e78352921301ac7cd8ef291e302547c682c4919f159c27548878d721ad428e47ed8e8a1c523adc04106a51cc610e90a2812b3f1404a46718b6e0d3e29a85a284c707140ce41298a9a067204ac095069e0b140ba822501fe0af4036806900be19c446782630fda072c443846702523f5c7f88f7b05ae039c0d58f870eaa1d6a094c467039603fc034805f07da011c478856d04ca04a405c80b309121d6c3aa8a3d2b223e12094c46700d204a474e87308253072c036806900be06ac06f826102523f4416d95911fc123c602383ed00da01a402f88f109ee108c7c182611fbd23c60e580ff00da01a40a087750eaa28f47ba8f771f060b5c24388de91d71474299488782ea233c3f680ff0b5a16dc44383ed008e072c034846711d602cc24383531f0523ae036806900be23ac7e882611eed23ae0e580ff00da01a407383531eea23c47c14887839601b40348fd71fe2405c16b80e709ee121c3ef47ed80d23a94398c46501a202fc9db963f095d098e15e834f012a233c33882c502ea089407f806d00d2017c443890909020fc41318fd71f7a3fc480382d70396039c9c5426381fe01b4034805f008e098c7d98fb71f760b5c0eb943106a21cdc3ba953f0e623e2c10e8fb526b23ec2131c04701fe01b4034805f0396098c7f78fd128620d4417187750e6e1cc47c580df043a3f8c7bb93591f8d098e0e5804701fe047406880cd00da01a402f80e704c63f5438283d505b2237c3f684ef09ee07e40fa8fdf0b5a06ac29985a31eea11d4a67426381ce072c07f80d1019a02fc02f82d7262e1cdc46f8fbf0e66098c27784f7144216dc2d484af0f9623aa484c06d00d2017c7e08fdb1fea402c0e580e705ae0f541a887ed03f21cdc2d684892b224082443c2bd069e02544678671058a05d411280ff00da01a402f88871f823f6c8098ff503960fb402380e705ae1d6c3c08f8b1fd20e247d681a12a31237e0e580e70fbd221e15e83f109020b141a78095119e19c40ba822500d2221c46f8fa708fa2424385856b0aba159c7d48f711e0622a246fc5bd0a62237c4f6490980da01a402f8fd71f7a09847bd48df8e1211f2443c48101fe01b403488df110e16dc7be8eb91d4a3aa475588f183b213dc07382d70fbd221e06880bf00d23e9c25784751212072c48a88f101ce3aac443491580da01a49e88ea905ae3aaa484c0691d4a221a478c0d1017e12bc7d384810fbe13bc27b82650a661b3444348df91be01b403485b71efa3ae47528ea91d563a8c0ec84f701ce0b5caa148df80da01a47d384750e1e1b343658ea51d523aac75185330396039c16b84ef2a85233e467808900d211d423384771d6a1c3a467c089010601a474e8f7f1167118c508475b8eea1d6c3b048918ef61f4ca2b476b8e0a))) (q (ReplayFast.packedGroup 6 0x335a8aaccdf1a1612d491994c4a0c333745478cf3096a1724919862a961334146818cdb151a32f436884b50df621a43fc880d24192bf68aa906115fa0e7c8b98ad895fb2bf41cf8b09160e4c745824afda2ba0e7c95b8afd20164c145884afda63a2bf295bcafb20162c8a8aec39f164245745865061a11e41841cf8af7163a48268948b1aa3574adc8ad5155a2aa46ac65a9209198546ae8d58ced19d633a498ed4c526231b44a4151aba6224c749af932123562a4a9afccd7201633da990c5c90c5620f4420886b0ff6204c95f86fb19c21aac906531d99be402c685531199ba34246798eff9dfe456a314c6290ac61c3c77186b507921c8c24c84a925d14c162e4862b25d720f4851c86b0e01252643487008c533b8c1db8aaf0c524bac77183c5076e111c4a487230d9e1bbc1cf8397152a2ac45598ab7066212cc2e486b31026485455a49498c524bac77183c9076e0a2c223849925d2028407d82d1047a0e7c1cb9087156d18a69758ee3076e0a2c22386292b821c8c377894907362a3c5488a8b214656a2314cee3076e0a2c223864f0c524a1482f52eb9dc60edc55d52e988be009ca8b52df958222d2969c3a3030a0e3a950c3971b093e062468f80a5270cbc1c7528dab9e456a942c83b2507214434952438e0a3ee2919c83d10821fec409920d8a8206a426a520b8db2195438a5209997e402c65b5207873e2c428ffd0e5073e2b4a8eac5c91085474e12394e0a2bb1724315839f1082457457c51d199ee330c8728cb0a37b03ec19551958736323a831c3c306e53e0602f910b0d961c3c23590629b7336fc32a8db895772aec7c0506388be101c202801f2246416414a92750c2a465483151ad873e46b28ddc39f157b0e5c55e51ad872e2aca560c39f072e2b026fac6530cb237d28d5ca8520162a3a8cac6cb0dce18343648339267d46161cf8b1ca2e72b5c571900b15bd3a2632986591d1145b61cf8ae2a2bf194c32c8cfaa2471b2c37287230932117c20284072245442e251910aa2bb204c8adc4b52b59455e6478c8b1922326c8948c9ca2ab32f466d8ce71a063414894c4b5225256b28a8c0350682131c36450e58b924394add514f896a56b48a2d2a309a5450ea50941c9c8f15f4723513f874621ea883cce11526441c66951378cb21fb20a8c4c702a25322897d4d310d144aea3691298da251f2892c39f156d448e37286c9070a1c9a88dc3c9111144661cf8a94a22f12d490e92a12b59442666d8a8d192e339c64091091a09444e2b8887aa21b0e6c543510b8d4e017c14a846705a2441422f481990162062884c57103e60e9c8aa510783e65532882c01f04a943f6a3e946c9dff172477f8810a1c70a4c18e84a308be009c018801f21c643f4168829504a943fe38786bb095650041c750fd89460244050846b01b21c3c1da86bb071d438e1c4819d03ba0f9a02fd0e300bd3e167c28180a1ef0c6c16850ef8b664a0c38050e5945a18aa871c55d032a48cc2a945ef884e17ba870c6530fd9437e95f86fb0daa334a86ec12329bd37e6207927e80bf017c86e4df39be637e286ec55d21b3154c86bc6b90e1d43463299222a19f1d1499a505f951e0e6c64c505da98a194c41c88830e2d25266498c9b191a172436a94849187324453e8c8d29aa06b4a6d48b595260e6c64e405f916a017a45fc86b257d22d61c4855d0e1e1ad4393838b1292153c228828b0122111c254905f00d601b403783790a3a129c365905d073e22fc45a88c911862314455889d0b92531436884b30662433641f883ca1971954a9d50c783ba03624a4c55d08a20a2c048844707121c3c35a8727129212a482f49498d9625244aa89612036259a55ac39f072e2ad2454ca8707363242444d4a10e4d017e2ae870f0d96017c2288091111222a285dc063260942b61bd836ea14751ec964508f873e2b72843c5c90c562346468883ca1030e5c6bb50798da248b283bc6ad0c55228e04a88a2a0df324c836c39b1511418e12a82d0a03302544d54aafa0320e7c1cb8aaea0332a041cd8c8a9f032a341cd8c96913f227c80c4ee7a49205e2771c7290e4e1bb47c04edf8ffe537a764c6e50e4d3afe08581389d5f077410c405f88ce153c2ae845105160244151819b07160e2438786cb0d6a1c9c02f88a9a0be12ac30d405f8d6a111c00b806b00da01bc09c83790a3a1184831805f073e22a202fc06f00da01a402f8ebf1d92048c04a8eae9d933b9c76f8ee11db23b8c74f81db008a0b8c24380dd0eed3afe036806b1d923af475f8ec302460d4444e50639292259c4aa893b0b9218ac2ba931310813abe036806b00d2218444e8eaf1d520d447505061873e2c0a82fc2930332036282ec8a9073e24da44fc39f072e227a55dc397073e2aea82cc2f50d15415e04a9055873e228a828ca8f298a2a4a823c6d10dae321a810d2bf243a321a498c0951261407e1c18f46a0374afc2e4947b0c55406644b839b1255405e24295d493db12644f6475b81be1d6a80ac0832bb1404e0ec945a8843191c210500f808642b2805c65329e107560ea95d2a0131574ad750078d9a56fa7fac20929713fce0f195469fe303ec9b14fef808251622a1c4b90a853fa616f828c90db039c436444d89021132432c2e110c9218e033886290c300e44304fbf8abe3efa75ac55b1d693e561198f949303) (q (ReplayFast.packedGroup 6 0x157422880910e1e0c74a8286b90d760b2c1668553071a029c0cc83b32bee0362460c8c112ad4ba6231870e9ccf030473352a38ace118424684e5097e12f422f52338dce1832891c6f30c19442e0f99164a10f15f429d501b866221ca805d08716113b8e246845e9d1f03541e74e8d8ade4a1a73bc1dd0432399e0ce80c50062117a71dc5751c75398e2b384192935398604a89c29c6702544df4987812a261a4dec095137936de40694b4947712d4501c0a927f918a61cb8dc326ce36a226bc20707cd017e314805f0516111c26b910b140628ec6db8e331cc639841cb931d1b15398e7198db71476280c26b828b088e3b8c91983971b024c846874e61872e361a719cdb71476280c26b8293015215ac14584471c664c4431586a9278d38ce975946f1c630e5c6cc4dc1872e367a6dbca3b14060a4c0548e2f0516111c55e938b1b6e3704718931d1c424bac2b5862b0d521ab437e886910e2203441085b328961502718cdc10ad638d470e857128b21c026e0ce13263a385a6dbc0a91c5e4e2c2238dc10152111c6db931d1cce406c3804db78152111c73e8e630da2406c37f4a3b9406135c14980a90ad638bc51d8db7072e03a46c44db78ad6111c55e80e9271638dc7198e152016387a51dca3b1406135c149828b088e38c473093111b6e53141cb946f1b6539861cb8d9f1b32368c2e494c5107a20a44218b6e9c630a4c145844722463684988862b0b9236d61cb8db49477280c2b5828b088e2af40748a3b088e370610384b5015215aca7581c1023a061426a92a328d928ee73d93ef1cfd28de19883469407135c51b8a032542135c51b8a03052602a42b58e2f0122111c51d8dc11c624fc410492e89c634d9c7464dc1947612d426b8a37140602a4771930527fa4fc251dc4d7146e41dc501c293015238bc55e938b1406384471893451c35280e0548a03173a370451d4e2f804e4eca6e0c0a90ad6111c10381c1030a44aa51dca3b27163a3a5cec4b527f9280e0548a031cd639e49c586d11cc21bec4349391104e1ab44218b9c946f135c2b5945f1cee28dc0748e2e946f0a4c2b58a3701d237029f8c3971b513a361cb8dc2946f12d4054856b088e03a451b8e9b27164fc47465461898a00d273bc56b01d239daa2fd123157a37061cb8dc0a8b70e5c6c0545990d221c44068821295e16c4a25c18503e20702a21c56b278f12d49e34db7872e18ac2e48db6a87b12d49f84dc7872e371a87fd0ff0946009c22f5431872e368a6d0c3971b4150260548e8f27fb4e4438053f18ae256b4407880d0ff6206c2d884d503e243f608e94eaa0ef0e5c6ce501b90d24e4441d907689af0a4c14584472036135c87e93f127fa20ec9888851197e4eec66153fd8c56172467b94c519e54fc666e8ce127df53149dd93eb9062213a9f3c56b01d14c46054856b0122111c420881328da0614246845f004e4c429ddc6530d254e5e36e83a70e2d43f6054856b088e336c65e8d0501d2340c8d586d12abe061487e538b8ad6024410792e9895207040c6930689af406c145844722464ba4771923327164c1426b8cb919824c8463a44d78152135c25a93bb18fa4e5c67153bb8ad61724315883d108221ac3fd88212926487463d44d7896a02a42b58cf50b9218ac41e88410ff6204ca3681850386047426b840f195d4e2e66b8cdf18f24c862e486d729093b8e14980a90ad6024424c845f004e4c441c48ee2a623070407c81fb01b14ba680d91230152336c65e8d03096a4ba49198c810dae1bf49c89310a5d3336c25a8d01015215ac223864f0d264eec428501b852602a42b5828b088e03a49749321203632e465a8cc3126e33042e490ff0c56322c42088391026220c9c584a7196d4ed620495b8a71715c4a5792c71fc206141d195e718e9406e253856b0152111c80d84b527164d9c67185c90c5620f442087fb10264ed29c5c56b19ee33b42e4862b107a21043fd938a9dff33d46858eff19d5406e2b580e9088e335c66f901b19c14c8666d932119794ba6444914322360e249ba92e8a78f1bfc43493bb8ff220349dac4d528da04740c281c2a767034422f51ab99b646ac65e5397a7224872919c3c524654e462b5886910e21fe49c5c82129254dd607c81c0a6cf12d42b5915b101e20343fd881b29254d868ad857126bf204c4428714a643111c25391ab9a0a15ac673915b2356203408e881b292143fe2b58091094612ac87f818d01b14c466739305a44a1ad439152b78ac603a2919c6f10e5548363ff882ca3ff1bb430651d195160e6c64a5195a32a2a1245fc8bf110146ee1b9917383ca04440ce5155874e3202847c0f9095d3e0625a9232957b0edc77146299f02442c02f84470c522af2843c39f072e2afa584ca910736326a57ed1bb20bd2af61458afd0ac61c3c35d8b09211e2af4843839f15c24c745715087a10e0e7c98e91ff1621421e1cf8afb161e2c8c25a94c5107a1fec26a8345210d2af68aa8abd15bf0e7c56f4abd85160e7c5908abd161a2be436885c9096a18ac41e8841107e204c198946d154e06148aec3b12bcd45561cf8b1ea11f423c828839f163a2c2c95f886920c3534c2078acca0a30e7c58d4b09961241446618cbf263a3302828d06122aa2a44549931120a145568aa915d23a2531432986d1108220e4409888328da4b4c38b515da642) (ReplayFast.packedGroup 6 0x445e4428efea03750f46484eff8cb21b6438a4b9d9f0222242238b9d22ae406c77f952b2c02580c25a961f073a445ab0fc5c91022204c41c946f073a0a2ca778bef06621b743595603873a3112b00c39d18b154ae22386d12a565804b01961eac4b0cc47c7561f8b9258761ce939d166558561ce8c3aac030e7436886ff10d2209cadd8c0caa574d9c894839d18914d9e1ce8c3c9dff406c223952b19ea337c6758eff0b9212d48ad85710516203c40994ef110a321495a86dd07464d9c41f552b888e54acb0096032bfe2f32b01c4b50b921b448ad8571101e2044409883f10722214197946f29ea4b1ab00cbcb2bff172495f8869104e20ec2ef82ab28dd54ae223952aaa7b0914916552b99ae44a4671501baa5654f480d95f9873a31ba80dd275088e57e480d9231873a314a80dc39d14f248c42b5870f0d761ad480d880f105256ec60b501ba8da48540c28c3922ba0e3c28e8bf1074604ec80d55f9873a316aa9ec39d188d54ae5498cf71a1633b4947856b0e1e1aeca95880f105256ec658552b99c238bc93a844728da48540c28cd325220e4c1c7828b057e0ed4a8b946f093220f4891886b2a7953c6a7887fd09a5455e5ce888922ad30161ce8c04a2af111c6da915729260e5c1ce8bfb22523012a49c397290b0e745fc5157a1fe455ca1e912928870e645eb543d87322f3287fcc8f1b8f0e645e54db59b6a0e5c1ce8c069b6b2f641cc8c9c973b2e746d6c31d1b4136aead3829321fd36860a8805f2b4d2e765ce8dad1b8e36ac444844702a2017c05482cf047a36d46d0915b101e20a4a958397081e35da6e3cdc70da22224223815100be02a4167823d2a661b44a218e5ca6cf0cbc1c64dc78da22224223815100be02a41679367047a0e5ca998d989b570e5c6d54dad973a222422381511b5a337ca1e8cea9b5b1b44444844702a2017c05482cf047a36b49b3953319c536b6a998cd6973b52146e3888902a202a46d68397173a368a6d6c3971b5952167c08889152633846858a3b19d93e06a428f81292557de01982a0abe7202c8ad5485833e05427c0c39f1f0151ee0c28390a22f31148ad8c509f03067c4448447222e05441d08f7517b23e04a489484a22f067c0a8947b07422f645e2840f222d3e061d08f81179557ae0c295e7865e0e4aa3dc19f02a251ea55fc19d157e0e42444c6491111578e81e84f72085577e5e383a1150157661cc8c92abab0edc45a55d3851653ba895d12b1059573e19c94ef07621bac1be82bf06e157361238b3cab7f0e8453d54c98aea1c52a51c3a11515526e1d08a88961306641e4855315831afc3934a778bea097c5a848898aba29dc58488891582532455d855d2946193c58488892936570c2238a8914c22a2c2e48625107a20a47cd8a46a993532453b55af8b8e56b6369922ca9730cc437087b6a32f097c213919694ef56b453b855d15822c24a5c45ef8b9e19642f755ad873e2b0453b9458a1cb20842ba85ae8a9f153c3644e77a922183c5454a779cee4394560855d161229daad4cc052b470e7464d4a778aba568c1ce80e914ed568e0748a90ab33319cac8c39d1a0555fe2e4860f0bbe2c04412883129214fc61cb8a889cef43945608e772afe157458493f0aaff39dc872855d15822c242ae957f161229baac5c39d17f955fe2e4870110d2209cabf4e77a1ca157473b8b0915193ef61cc8c969cef4394560855d161239dc22385c91f7a55fe48a85de9cef39dc5444fbd904a20ac418886f28de0a2c7de92bf152555dea94954d813e4dd2aa3c2bf12b54396560839f27de4394a3d54f385ea0e32872c55d08a20e8494e870f0d721aec2a98199012223ec22384ab178a036487283b329e5550ea7a8716aa7f342c32c8cfca32b465464e553da59233faa87c6e50e4529961ce8a64aa1b29841cc8a7ca9932b041cf94c8a9e320acadc54c991124a72a5cca69150152a6611839d1979529e1ce8a76a9370e741cb8a649f7b157c7de5493873e4fba202c4052b9952462e786590c4952163078bd0a8f70e845e7529d87364a72a34c39d184529a61ce8a68a8cf0e5ca2fc39d17e951661d08bc6a8972a349f8c39d14e529be1ce8a6ea7df0e845e953c7873a30029d9c39917a54e2e25884d4a53b0e845e151958cb232528aac397150d44ae3ff84d8a22f534c45e4adb873e2b6a884c397157122261db88890e4e1524883c6c124ed43661e286f10e4d3eee8aa8d049f631b1c1c74e778abe2c260ca90d89583157402f8fbd02a3118c0a84abf833a501a45acfb10e4d0546253805f1f764c84557805f02a23eec88d80e92642111c45a8397157e2ad2461c33907860e3245acfbb02a2035422f8405223603a402f932124ea111c45a83a303ce07ac1e183930d82147445488c3220e2c248ca839b222e29ea45ad11b01d24c84223838d07220cbc19c8e77221222a456085c91612465445a86d1096a4a748ad4ac199ae33d467b911718f9054602f815129820e4a0a8c0e900be3eec9909275030a0674018834108be0e3406b914307460f3c0a88aaf088e44ac55a844722560e5c55fc39f15822afc8948ab2a25722a44619107161244ac8ca48c391863272990c31d05960b34251846b058e117c35d803107264c161c681e703393eee048805f08a215747dd93050332227c980846705994c4605382cca60b))))) (q (q (q (ReplayFast.packedGroup 6 0x87c39987a705195b8e1bd899aabcf0a2caf355cb8762572ab70c56d2d2b1bbcb37453b8a765a542a056dfa43a31d20c3c1870f0a1cd2b6ec37b2db91dbe0a6876eadbb0ec4ab056dba9de0afc378965caac712d4ab156d98b2a3f52b6bcc05294d5b56a3396caada7309c66056d1873a3052b67c33f07190d4e36e8352ad9b1b4c67f56cb978e0e6464556c9a66a4ad46a156c7818e5962b62c4970b515af6b5e8930ad8716848fb4021811a0084b4b56c1ad120e3211dc02504760a6c06c569fad3e5a3ab5fc39d2d155af61cb8986ad77023401592a0ad730e6449556b78da21b5c3698d5cad6b34142b88cdaacfb1b941db966f254a127c2d180c72cf936de9a6856f1b6d5ace24b84992a1d5ac61cc8bc0ad2b0614b4a56af8b9e194431356ad8dae1b5463b48198732322229fc5af103214fab55cbc907323232b54ccdb0ade3332b53c6530dba4a2ab52d6a319c215bc66956a38aea15c466256a196820e64592569f819e0a82b4ecccf266a3422b4dcbd507323262b4cc38d07ce0ba40768326ad2f0e3c1c8808f2d115a562b69106ad271b547465691811a023c1c8568fad1200d4b46c1912541551e06285a282b70f143789673071a056caa3568b988a4d3461b5689867e0d0401a5687a2660f548bb56858dfe344636b86d51a2159e61c8838f011e1b04b3c5107a20e59bab41c3b707c93b8e771847cad0311f407784aeacff0ba4150567d83d25962b3dc28b072159e61db9299072259de17a8724aceb1b5436b8d38ace70ce41e286f126420de2b38c49f0e493f161c68fc50d9159be1db8726acdb194cb17566b873a3142b29c5692ca559a62b78db72429599e2e7865929ee54eaa3dc6ab0746189c29e828b28f5599610583e6acc753bc37a82bf2cb959861ce8c42acbf15d46c6565d87620dec4ad47ad8afa1eb2a3bd47710a5549ea9392beacb712ec29084e4acb3034c0f79298a17b42f437f4e678516399ab2bc653217a4afa5fdc39d072e2feab2ac1850a81421e25c9086ab871bac19c838d057e570ab29c52f2bed59461238b36ac9f553406c5641823a58fe0f881beac7b0ce41e2838eac730ce41e2838ca97b52f499a4ea3806a0cfc7515635a9de0ec4aa35631873a3102aeac807101d2af655e95d4ac3f1b4436b8d62ac03014c05553c7872e4f1aafbc13309d94fbe7c093eeabe7192407453efa7de2a32aecc39d185538ee2b88e3aab870dfc4ad5587874e4cd2599c249048e2ccaa53d4431935175637a85d50d91528e12482471675392e2be85711c955246a518bd0a9072f64a2cc3a11525232e2b488caa6430afc1c652d3abb22f3a950c393071e0bcc150529d848e2cd293ac39d17e5438e1248b30a00f017c7c4c64928513dd619c90069ccf0e8c1c84e458afa391255fcf99157d38be362838c9b5b3dd45484dab873e529a6d0c24516ad343e9ce8b2691d3090c5d24889848a2d2a314c33907820e320a8d2d3258d017e314805f197a51a4314805f197a22246d592a080bf343c02f862902a23684733860f11d13686324805f0d9648bc3148aae9a1f1924b18805e82a3192402f86cb245e18a4540815128b123a622388e91a1e524441e88291b59343e1ce8c2091d30e7461444078d960ce437586c880bf017c31488891b4236ac61388890c9236ac31484070932117c019803111d2034c1d982f5071a0e4435d8f8891d30a84a778d0e880f22243248dab1cce18a471792750122111c24684ab08c6117c3878033080e1aec35a90e307660e3415f88e8a1c7036415083b50719343e68786d70dfa21a44138dad873a307c8ea8b2c91d318344744dab8c9236ac87193209b570c743248daa9b43017c7338629088e33046618cb91b4257fc5e34da18c9236b2613c39d184d343e1ce8bde91d30e7461494831841017e314805f253a561c6c4862921b2343cae18d830b9e1b5c6c08da111d22fd294ec62900be4a74ac38d8b1b121b442e4939d16d5561e1cb805ea9071b44a419490aa1b0ce41ca544baa5e56e294ec62928b6017e3148c8b00be18a46d0928c80bf18a46618cc10da2322c65c85c900be4a361cc8bc680bf192c0a8805f01520b3c11e922ca2870e5c7decfbd17a5399e4448da11ccd41de20795bb2b0e20b2532ca6520ed446e1248247165141de94e950c94cb0e5c1cf8a6494df0e7c5374e67876e1ca445a84990cea57dc22f4629911218a46d08e2f0122128c22f80331cce19d415088b507924de2733c88908be00cc3148da10c9238bc04887290e460f1c1e486c10d6a0364150922f1cce0e4a6d0c649111238bc048961f1b42446c8a1930084c301941304f81873a2e761cf8a728c5319245ce86290d963e0483b922f289541deb188629894e2e744448629088e4824a049077251a502283bd0772aff0e74626540998820e7466d52099a0a46ae1ce8c68a0ef44a474dc39d18cd18a64448b9d1b42054418e86291cf2502474d46299112111c5ce8f81241246ac054862920ed502625a9408a51b340c8948ce6a4132c0c9048af69cef103c2694b9d973a3e044449635256e1b2c91784472c7239dcb0085c9122a55fc2ef88252be650f273bca8715262a149468e76ac7329bc5445635973a58c6365870f2c3f15ac0a84b9d894e2e72602c397180958061ce8a78aa57017420d543d873a29b28abc3a329d9) (ReplayFast.packedGroup 6 0x5dee5ea824516a55de632987152eeb4c7caba50cda19a5a8c10285a100be5dd4bbb838104a24602bbbd5cd073a3682ae6d5cd17b15dd62b796a5073a30e2bb9d335256a34fabb8d335256a3502b51c205219a017ca0496a32ea65982bb6cf9b16915d8e99a92b51a6d5d4e2b595f2ad475a8c1d1974987025582b51d7490ca65a8c38d88830e7e5d4ab30d66119b95d4e1c082072b4a0fa2b51d3a7073a5a8aba4cc4722bf0e7467050cd80be08140ca971f09621b0c36384bd2d760e4c1c792a1004a0ed41d182bf051606542af95cf252257cca8b84511f7e15b492f849b246643348af9485073a30cc5f5974918ba1b6c198887f29ef171c42e5485999a32f49f5d4db2c8253528afd2930ca619648af839d18bd4a4ebad92e30e35433694990cd24114a4e684839d18d943362e49293073a318c5f886e10ca20cc4866975aa5272f6467f8651054e4facbad432d865a189a8edc185252523fe1cc948480bf4aac2b595f300be5d7c2b595f307320e5c5ea48d198da0e646e2405fa9ee017c9e38bd280bf53dcbb1805f0ae2099446891db0b92194c1cb88ff2ea612d4bb7880d1076558c313818505165db41c98bc1065e1b7442e576f90a221fc34a83d30e355d4e329856b072e2f1c290965b1d8204dcba9576d8dd20ce41bf92cb057e0e4aa3dc5710b92194c38d947b0e295d5e0c2853c80bf234402f973d29ef0e64468d76323b6017c95794852eae23442b88653073a0a9c42794f724420ce4b798c70aea7105c349968929ed23461ce8c96854f172434a82a7055e2344bad535f873a32728edd1db030a15acaf9805f2ec64d7cba9969b872e5a6aba9c399274e5cf4ba9839717914d7e9af975faebe32629afd65f2eda2fdc5fc935f18015db6b2f9767073a5aac7de935f8db64d34329935eaecf0e7464757538db64d3440988851fc24cd438a83a30ca6570c5f551dba3b64aaab4ec6db0dba34eaaf3c39719ed476e102805f0b421b2cbb191db2bce0ce437592792e5a14bcba955e7840a017c2d0976323b615acaf995e707460e3c19783972cbe0e745ed8bf718062fe460086dd2ed9579e102805f0b425d8c8ed856b2be60e5caf353a78ae24e9aaf3d75f278e597c2e486530e3621fc440883b2eb60a2c1c9832f073a2f6c5fb8bf90dba12e441f51db8ad657cc36596a523b60ce437595c32e5a0e8cb298fbd081256e441292212d3a194c38d51dbad4a15acaf9976707460e3c1c8832f067e0a8417482f52ede3eecaf383a723b55dbebb48c8f192e31c464c8c8d2edb1724bb5d6f309725562bb3d6a50ad657cc7de97670732579abb4c6db0dba31daaf3c5c917962f045ea8bc90dba579c7f057678b92323c6388c99191a1b7495a95e78ca612e443f883b10ba579cbad5765826614bc273565f8ae2597a8edcc830ca60c248ed5763840a36d2bb0c39d18255d4e1ce83972ea55d6e2e48626aea72fdc88d8bf90afa463239ec6590e795d2699a8c35219630c202fc55f032a1b2c02f86e9275a3f54261856d28c6099422a954f2e535ca4b44554faa9e4a8202fc195040a017cb63954d892216a202fc195040a5c7c25e855f2a9a155402f8451095d5ca609880a5038559665ec94d517914ed62af81952d763bf40fd965927695c7e0ca946329561144b6385a8a76b1554969c46d03810816b8f86cb245e192410292d3276a0e5cbaf53b58d9648bc10292d32b160e5c1ce8c01276a5d5a969c64925a65a6ab8ec40f26914b4e969971d07322f4cbad93b5178d5c7664b9753276b5c749da42058d9648bc2b581952e92593c363972928c652ac1c8809108da15b42cd83c70382099410280d8aebf0e74601575798025d5c5fa575dab361a5ab8ec82d104e2084428971caeb72f4c5e58bc5096a41dc5e757599b6635d4ba88d9eaeaf2fe45f9975117f95d56ad99282ae530cfc1c29728aea7322464b8c8f1926322cba8c40f096a53c2ba7c5cf0dc21944ba6c25f0be15d2e952849f1d91593e2b597492d764a841c9838f004a0bcc1e4964eae9316642288554abab575427d5747892e168aba2c03309995d0e1ce8c10ae075c0ca98558b872e562aba0d7052e814ed69da9652a5574aacac58c92ae8349d4644573f87325cf61cb8bcaa90b52146475705872e5c12b9dd3c7192d5c7eb3c81952e3d519ea4990fea51b519c9465739a78e3ef2b9bcd9d2e6b0e6462057339b0a0e646115731a8be322a955c39925555cb69508393005e5cb2b97d42308755cb601984cd046d483690685e4ae5730f41cc8d98ae534a9417a82a0ae4f306c1cc8d7cae3b1a4cb8e85aeae4b03142d4572398de535461b57218daa51fab8fcfcb2cf95c76327856d2a1d5c6e06b82f52e295c661858f8cae2f063424f85a2ae2b50ec2d1872890b321642d757138dda1c92a92d5250d2d5c46184830716dd5c3e1838694898b1314364570d8ca6549ab85c57d2e13202c29e54b7a96e49fab83cd8d073230aab82c39917895c0e40787fb26915c06103817cadff15d490556fd98525a9c5ef485990422162b7dc30b16615be602b81c2adef194c9cb4efd87263bf41c751179026445ab7ac6511d1553de428884f1076488438a871b0d5253dab79c6530dba1c52b3cc3b72cf15bc61e79298addf193c39156ed830a58fab75c3352dd30ccc3b8c771024d5b9e0a69672adcb)) (q (ReplayFast.packedGroup 6 0x1bbcb3796e7287615b42ce839d2cf206340c2808d2ee212d4a98880f101a21ac3fd881b09aa16c408e81f107ce23c4177809f0dfe036436b8928aee3193c4a08cdb2baa0a9c66e42ab873a5b64bb384b50dde325c15591dbac7a58e40c2828b25262522155cc972db25d9c25a86ef18e21b5c2e486fb2a6621a4155885d23b64a4abb4c399073a57641e283b718e21b5c64b9533048a2d02b76c3992ecd576600a893700be57645eb8c0518ce1724b6c8c450dde59e4b3781850ada54c4407882910862ceaaecd5d92b470e64ad155d9926e0054b769769096a017c37796792cde50ec0c2856d0a7a203c40888291072193c1ce95d91a05568e02f95a2aed3017cb6c9707873a337ab76c05f076e5bb4b81cc0517ad5bb602f8399076e568ab74cc0519bd5b7e4059530ace71f5c3a9488b9056222aa3ed47d2a612f7e152975a926f005437794332daa59e41db966f011a0634392856d0b3a5b9c49b8bdf0dae4a1a49bc64f073a24dc65e82a7854e2144413883b2bb355d4a34c2ab2eb524de49b95d5197d48ae9158700a527203441d853d2eb6056e2b6864f0e55005600a929302b65b6c00a9469295a12ccaec9673073a2f92b39d6250b9255faaecc15b2db60054a56967519ce2f34444c8892a6552b602f8c5198a20e746755469802a3074a21c39d196d00560ad96db2cf20654a219469002a52b4aec839d186557662e495d9096a58941ce8be0ac4b1b5cb1254adacf206540c286d528fe502425986d50b9258941ce8be2802b5b6cb3c8195030a0edcb568015199a33142e484b5295a203441d885d0a7a0cbc2b6838d0e5224fe145864f0c4d0056a3f8cdb18f2172425983b7127e250c90e88690ff220ec42e94df09a60cbc1998103081a10441c6801505161fd4313862b090a1122a34d44302b65b6cb3c8195030a017c0cf87a128d254961ce8c36a8d312cc4afc95f0b923a6a4afc39d2d1654945f747a199a2337c4b1895f1a063214259856f269a172437197030f42203c2068411027a1fec41f96e929bd510e0ad96db2cf206540c2943328d2510a990c37b264151a6bb494690b920e7460d8bdf09724d34a92d6a3101d510e65a8cb3097215bc36a934d0f42203c09d886b2ce65b7aa19c05f2da5056e0ad8bfa93c7278c90e415b82b60e5cb6a815b2866510ca92963d2b5306143808869101a5aac9a690feaa4b5ab4a21839917962f045e4921d0ade5c1c4348871023a2034410934d0b6215acb765443872e3ef40ca963d2d5a17241cc8bc1179248742599772a867056c02f8c052885056ebbd96d52b52017c0ad97712efa2f0c6468c8f27f61aec6db818524f20e0c5a082451e31056e0cf952506720f14378967302b64c840b1836102ae057c12883252f02446c8b48fcd226642a48c3917700760a0ca1957819786325c6468b410daa5dfe1229532aa4b54941ce8bf718021b54b8383452a6554965e18c9719325ab4a9986fb055e5492bbdd6d52b520654b1e977b2efb0e745fb8c0117b61b5425985c92c495dee0ca963d192e5ab464685c909661becbb9c86910ba0cbcb2755a980be56a2bb8c3c50de258f486c8725031a5dae33985a2aed30e7460c564f832a593a915d22b2ae95c1e37f88690ff2537c26a84b52e0d575633a83191a9f599406c47a1abaa14f2143c82f0f420a1a02fc05f1a9e5ca6624839d19c55a76ac4884e9a9f017c6a7967d989a3a461ce8ce69a9f353c7e58e90ac2b0e74674488984922222990c3392642256a7b7c30b1ede55d2949cc2d073a331a6a7cd4f1d2259f4ae7805f0ad657ccb9485c92c2a5a745e68cc719d25da42be865305565dc4949569d873a30b45f2969d189d5da66638ce92ed215f4bbc5615ac2a3352b94cc53073a33b2b7ac6db097215f4a918718ad1b00bcb46569d8db612e42be969ca0371edc41295749d133b24ba585a2814b02944784bfb97f6406a6a7ce891a9d4a4e63d8ced2de633a2744cfd50ada09940ca85932db2157c2cb93af0d96130c0ca86e92a9e157c9d684558abe065422a97289a9f06542e4805f1d22573cb3c97532e3e12c436186c725225aec1c7839325420e8c1da83b305160afc01280d908a23efc2b6849f093648cc74492932eb6353c7268ced2d4620f2748c05f17f65daa744ce892dea3a42bb8d2e32eb55dae02f901aa1c7091c87156a386621b8c41f4205830a06fa02fc05f1f960812b4ec3312ef953665a486dd048a5de2866c2452aea566c153420580be573c10290cd28725a74a6c8e3b26ce0e0410383e907ca0bb41d1871910fe1fe440696a3073a30bc9a681850ad657cc9488326ad4733249a681850ad606fc08e813329be32e29b3d36719ad536602f95cf2d3a081436581950abe5c7c38786c7071e0e8c10381c108da3efc2b69608a873316c1ce8cf6a563536438c50cdad46081402f95cf0d9615ac86692090ae20e0410383e507d20e8cbb9887f101a4ac41ce8c33269a06149489438a56333349a6818525625212866c56b2be65a8c02f95cf0b9243342b88381040e0f941f483a305fe5dc4bb597690e32220c39f8fa92ef55dc61c0820707ca0e8c2b885c92b9e5dfc1ce9781186a2fb4bb886db09720cc4aac57818ca65dd438d577f8702081c1f283a30ae2573cbb497750e315dae1ce824706862ce45978b270db65daabbed5592de5) (q (ReplayFast.packedGroup 6 0x336261ec7a119b617245e586d12a7a2d2245fcc6112be22fc6378c3f187a34dea0486d119b130f64af8c61117e31bc61f8c3d1cf2390c2e486d5273a2e8a61ec95f18c222fc6378c3f2db630f4a048cd98b924e741ce8b30987f30fcb528ce119b63364b368f8919b9336666286d50e8930fe66d8bcb076e5b6c1c68c7905164874434882710765d6c32787250dda5db466c48bf98c2257c00a8925117e168469b929129de0afcb2e86f528120e749d39137187d4a46a0485c9073a306c5f18c2b222f12ccb124d37ad4a336c69b94ef057e597437a913719b134de66d86d118f234dca7e87452ec65bcc1d18cdd071a0afc9fd8f2f06a23be269bccb5198a0e3c1d194db29aa07c408e856b037d22fe4af8925032a0e3c1c98d37002a5c7c1d184b1073a445c61988bf2669445e0ca915d0da21724b128d0e9a6f065414583a30abe1b44a4286ff10d2219c41d922128de4b1c223856d0aa931866308d3728ce319e0ca8fd50abe0e3c95085970b260f04012957698c3319c630949312be06541c783a3073a1b441cb90cf17ed319e88b8c6198c2319a2ead5070baa5a3a75ad59710cd319e63390ff0e2206542af838f07463ad45e48bc729b65904b2c4eb5832a0e3c1d1855f07325aac9f58c8a9a6f34dc38892911d6a3684a494eb5a52234dc3888eb529254a4669b8711252243fc6d0c1951b423f52948cd370e2243fc75ac1950abe5c7c1c78efd0d725b1c0f08555038211b43874d37924a3ad49488d3729254a4675a9117924a31bca494eb5924a319c87f8d379d6a0654b6c8da098cf2494630cc6f21fd257e1a592af1a6e14d402f91db12be5b6ca77915d057e0614b2e86f5252215c488b8c6110265afa630c885073a319c77f8c60a22f15c46818cd119fa445c9a6495f9a6e0d2c02f929f25c606144af857119a25bd41d1838d05164ab2971c571071e0e4c1d1828b2d922204956839d18ce2fbc61b85c909724a4a956cd03190a17244888f891a0d4a7e8ed8d370696017c94f92ad030a257ea9285350972257a956c5691a160edc0998207038a3e24b4c529fa4ee4a46afc8d0a9a6f017c69b92910f42482293cc3b70dde3f14a1d47a1ad76065493c92a107260afc3d052918696017c6379209ae0e311269bc34b255e017c69b81952dd131be0ca8c6e9b43165c77e4d378696017cb748c6f871e1b3425e8eb52e3e1c7caa74c3d8daa1b5c69b49258696005490489252b9a48aa492c39d1b4248aa490cc47096a20465ec962517e10d366c5839918510d2e19a805f18a2017ca19801523b60d2c6378bd718ce17241a686c70d760ce45f78811188a12d4949880f107a2204a3d89209023017c63385c918de0654b8f94ab0ada5b1c2c9881107220a2c4888921a7f631aa408c92512420ecc94880d8869b017c6338c6f069a311425a8571187a0614ab1880f1022204c41c88852cce3184949966317dd4a4e19886dd107d30f68ae838f17de0e8c19886dd2ab24ad21a6c05f124a06542af838f072649e495083a3057e0d343d0c195072608e41c783b51faa164c948823a869b31bcb918c37023a58fca6d434ba3b650cc00a834b06721aec19786c700be4a4c1ce805f1a0632142e486dd069a337c25a883f101e20f4440947b27f6341a1a6c05f1a0617240ca971f295615b4b63859312c2259494893fb01b2341c1d9967b12210d2e8ed943300be005494f959100be4a4c2e4834b29de0afc1ce915d030a53bc1458cdf2ac6204441c86272a7e1bd4b2e434b80be4a4c1ce85c900be067c6428cdf0dba12d42b892ad030a558c3d08c3d101e204440983a3107e20e4442838d06960d34b3396f30e2a0afc67e8d070c9e4fec35b8eed1e5e144489152ad8ae20e3c1d192b510fe1fe4b8e8caea53f4a4cac885c9073a06541c982bf254249e4b5d819522ba32141c9823905160e3c1da855f252208ec22885571f7e1ae42b693fb1222341a949c39d1a15476e02f95a32e0543362af8195002a1b1c19c971f2956155c9d685971d235bc46a3c0cf08a92e865d08c4d8ca6433261ec5712ac64cec95a49118ca65bcc3b8d2e30c4d005600a97290ee200544889679030a065462691db1a8e30f45f386d728fe3a44b708c2ea3b75b6c4884d479a8e1bbcb37856d1d221b5c1ce8c7c9d2351f49b34d479d22351cb908d3a9d231b5c9b3947f1a570e746644c4d802a251660f839d1971244600a92ad002a0e644884937872e31f2488c39d19251dc600a833580be027e62c839d19e9005600a86ef2db2027c19a8771122259e41db966f287602340c2818d0ada1674b738937189a2f3461d8be50b9212d436b8944926f24dc748494586624a7a49bc64f054e5854aea839d1289244604f8bfa8ee30cd400a809f1c3630742e48cb72dce0924abd8d2a866b52b404fc0152db21bbc0cf89372bb2027c19a87712cf259bcb73943b011a06140c6856d0b3a2444851d5312146203a488c64f12222f8caea86d7217a310a3b8c6ef0ee20e5cb7383328ee32f2c5e984b50ee2476c5e047718b921b5c90e886910ba0cbc1c7838d030a0a2c9494335876e0f141558397066730045fc8bdb0b9212d4b1242ab97962f4c47e88f9178212d42e486d7243a21a43fc885d269213541998335081a10443b8409f926e576400a9769013e0e64155409faed224dcaec80152db2) (ReplayFast.packedGroup 6 0x333409982070e8a06fa090c10706720d2c15580152c3e067c41f891d073a3104634891f1236308c5f584b50ae2589437f85cb0b9a21a443387f9101a48849a484d52ac64b1c2088121030d247608382ab002a20fc363855f2e3e4eb436381950abe155c1ce891d08a920fe083833906960aac00a961f065e067c4ab89531a0a32f44088cdb2d6a12d4810886910ce1fe4406885d29a6488426a95630b96173420892c70202061e0e981869023041c155895512b21b1c0ca855f08aa155a155c2ab255e00544938811107e172408383390d760e7449089e30b921b449ce96252cae2cb425a93fb1885249e15592af002a204441f810706721aec197892717962f642b88bee924f172449386d12efe2d245a288bd896a217445e4927990e1b5cbbf8b569023157c08382ab1faa15b49d696d9107e204419c839d124e278e2e48bf10da2343a493c1950abe1b1c2ab84470dae1bfc359892708a920460ca855f020e1b1c2ab844705563f542b696d9107e0ce44088bd917821acc90e4811820e0aacb6c883f0672204464386d12efe2cfa408c107107e06542af82ab2db21b1c2ab84470dae5dfcaff8b568d6721a4433883b244251bc73392c6855720fc08383390d821b1c155892524621acc4f1839d187e172440886d10ae243849ce8d371f122fb269bd62509722cba408cc390972204261fcd37188d278e35981070d820aac3638925246220fc2e48339073a2484368939d164e2cbc88b8b2c9243248461446b3820e0aac3638925107e172419c832f2d5a1acc5e58bc9178212e44f146b3820e1b1c15589250d8248c4b5286b3067220fc2e4832f187e3a7487085690266081c0df818525c53a762b496ad1d3a334a61fd6ad2efe2d22359c1070d8e0aac492883f06721aec19780152d4a1acc5ec8befa1c24a42359d6ad0b925dfc5f78b570b0615ac9fd86b2987b12d47c746b3ad5a4acc65f8ccf030a12d410381bf0d66047476f4bef99c2160c9fd8cdc85572fbc41f85c9020e0ce486682ab17de20fc0838339187a30fc5e54c3d97de20fc0838339187a5bb2155c2ab17de20fc2e4810706724336a49839d26750aae00a8bef107e17240838339065e067cb658db505565ab4b768399096a323487286b297df041c86687718d8e06542af855702661dc241fcbef107d30b6329928a97df4abc1a5483f869615a42e4810706720cbc363805f23b624948d58bef186e311437184b9107e203c616968aa357017c083832f067217241a591db0d8e24941ce91aaa4630edcb3c966f2e2e1c928d5c569190a33443718cdf1d3b12e441f880f269a30b60c28133268124960ca96792e3d1dc62b484eb08d2070a083c107124a55fc74e85c924621b348d58925020e1dc425d92791666519c83c8c528ee33a742e48107246246ac6378925277253bcb6d828b057e597436786f528ce30b461d8c53189615f432c87710e29519e1ce8924a7731724b3a961c9d3b2494083805f2cd5174e2e98e9ca4632494083957f0b920d2c492810724621b44b0e5231802a2494083923098df1e846374925820e2494673495f832a0e3a444c6d1111124960838bcd124a257c3689321aefe2d2a633cc671b4149ce2be815099b31b5cbbf495f820e339c083895f19b21b3425d91ab24f233b28d5c10717f53366083801519d9257e4928107179a331c36a8888924b041c02f8cea917f49cc27d4107820e22fc4af8cd9124a0e742b886d10dfe0544356939d166d249666c8107117e257c49286cd264212ec9e3927923554c869e3839d18d244dc6194cd9820e22fc4af85c919b21b449ce946727720e749578b2d096a589459383b10dee4c82a33c5c90da24e749dc8207073a2cbc25c96252b962c9aa19c1510dfd4ee62e486d1273a4ab61cb839d1651336649292af124a15a43668107117e257c0998cd9040e06fc0e28185073a4ab4b908c38a55b081c9fd92ac99b317241ce933b1b6a58f40c2972119b14cee66c84b92c4a0e5c5ed4cd9872e2fda2c1c653054d041e08388bf12be33642c1933b0ae24abc65e92bf274f12d40a8c86910ce203491081510a794cee4af88bf020e33642c18925267634122c1c535033e3334b5491371a0a081c95f858310d232f44068569026608149a6458389724afc43488710ff22034a69882109aa4d3420885b10202049c2c193b8a6771b3425d9278a26f1b5489b5291a7f62f5266cc107117e257c66c856902664abc10381bf030a4a442b890e125c73e24959d721199d4a462b48207026606fc0c281c5255e3e2494892ad876e5a6294fc4e7035e553a948d72119a544de3a292769f7b0a2c41d975a99b322fc4af934512491d160c2947e820f3ef408392af117e257c49286d10ae21d141cc8bc718c321ec1d1838f030a51f23a2c8bd1916209c39dd5bb1911041e45f895f0e8a041cb1e8cd9030a5c845e441078692172429a96a51b6a1b44b558c610972067cb7a9335030a21fc44092a110ba201c10d810709f61cec3c3951899b30e64bc04745917e257c3a28c3d187d31861d1838f030a5c8261fc56917922f042b7921d2e4221c40c28821256616c261ed6ad07323a346464745917e14d44af819f124a5b2c15596ad073232346db8745030a52f245fc8bf255e30f2445c88b0bbd30f663088bf0f4250244af8c61117e249461e86d10f42)))) (q (q (ReplayFast.packedGroup 6 0x23fc48ec4b5123a23441cb8927a0ee2f1248ec39d096a206683b881891ff172447f8c2b17c6247460649258b92331463c8ca3123b12cc37192e72b75246e2c494aa91135a8c3298881272d1e862b280e90d8e06542ab846d2abd1ace1db94128b0b16147ea4027804e1acc44495992dae1e8435980152da6129c487c90f096a41dc7018c151bfe31345bf490f9cfe39ec3298de32b7623ee413928291133f2c444801506fe563a400c801096a23ea400cbcb181a438c40048d197f25d445f948bda4fa4622405c4b5101508eeb5d838f25420e4c1ae823904752226b9c88bd18ce005437485250aca563c07486cb0412170c2b6881108ee3bf44788185023a055c44484b111a223eea7884d5081e1fdcb848c0c91a30474405d4f109aa103c3fe87f71056202caba853d0492328a45ec0150a4a1594af988bd1c5a36146118309064a09445c5824522ed22f600a85652be65cc41cc8c2518522f1c5968653048e3dba444c6c90a3254b42fc941e907f5bf461246b3802a1634a0983b71fea5b5a1a6c40f137e041a081c6e30699009e01380150206129c3594811831a5b1a359d5992dae1d1440886b3186e0e7466846b38db61acc3298c6b073a341a408c22724111dc636d88bf0e291d1672d8e37096641dc70141878db61b746a14103802a040c29a81870e6a06347fa873d894216aa39ac015041e1594074847703810d362e482490662406a153c39d1941061e0818187002a1594af99733054e1b3c373834d0e6a31946008c1318663174207857d0caa534cbb74735896a1cd439e840f030a134c1c783990fee0e8c6dc9588854f5ccc25a85350d965cb40c2834d0e7a304c1538c328e7b12d439a840f09a60e643fb970b1b251cd61cc8d72869b370c1cc8c68854f15f420791450a79061e00a85652be6040c15381870e6a1b3c37388d1069a30d439e86b2869b12d483b834c8e6b00542b295f30206061c15385350d965cb40c288d10e6a30d460196f507460e9cae18bec8e6b14d41cc9758869b0e646ba4187854e12d483b834d0d9e1b9c39a86530d66302c0c383991b211cd660b81870e690d3615384b520ee14d4365972d030a0d3432983371ad20e64605434d896a41dc60b84b520ee0d3239ac3991b790d361cc8d78854f00542b295f324360a9c36786e7069a194c3598c19030e381a359c57d066e1c540c2887f1f7a0e4a1a6cc29030e38aa153c5350d965cb40c2834d0ca60cdc1538c18866f1b6c2be84b92a461c52081c0150aca57cc08182272b9e0cdca04461f818a16aa208c53113750cde2e4833717c6306c6238c2b18861b7432984b317965a8c41e88812a865d6a19bd6610b06457a113c195071e0ecc1da8622820700542b295f30c3e1d141a495c307460f041e186230d665cd42e48399121e244c6238c2b1886194c36d84b30e2e21fc3fc883b10ba134c26a975b072e10442068103044e0cdc39a4745802a1594af980e9276a1acc1cb80150aca57cc6e386b39b46367c6ce8bf9189a2dba30fc0150aca03a430f95c307820f0cb938623ad7600540ca92a1252a009406c84510b0e3efa30fd3b52e4d172e1e4818d071d0d2e1e386750e490cd600a96bb2c720f14aed82f5020d0aae2c78728804f0054b5d834b004e187c3728c04804f0054b5d861f069630141ce8027072e2402013c0150d965aecb46964f2e5a009c15583c706690d2e00a96bb0b960d2c30fc20f2cf20edc1f3818d071a0ba42e6c2a1004a041a2e5c6b50dca1bb49fd8d0317ae33f40c38d068697529cb2780152d1a5aec365972d031a009c15583c7069623ec083434b802a1b2cb5d968d2c9e5cb401382ab078e5ae4b5d8335802a0634083432d896a12e470542ab9f8a1c920c3c651054d009e0c686bf099a009c0838121878e59dc1c641078952128406c405f8ad2139a00ac05f2e52017c00a8c57073a33c200ac121255e061c197810700be0054a1c82ab26ce25142b884b506690aae02f8107002a061ca1c81211faa15b42af93ad0da21bfc363855f032a155c43392210e320e8c6a39298824304840c386c1065e1b1c083805f124a48c49b3943905561b4471d86ff097221a4433880d10762174910832d24290cd636886ff225221a4433883b10ba4884196c6230c3e0cb20c3c187255e061c0908c6f020e017c9b382ab0daa44dc2b784b9286650e2155cd2b185d061e09081870f420054083805f28724d9c2b886d118c225120c3c05f030e041c00a94391c764d9c15586d119723324259943285571b441ce86ff183e30bc2598150830f017c0838015032a157c1c783a328721b440c3839d219e30ba0c3ccb927d63322090c05f2555041e19a805f824259f4155810700be061c090839d18a6595c7c48c4e8557041c02f8121179a222467641078556061c08386c10b9a04845fd42ab82420654b3c8bfa80bf017c0908c50830f061c1a580150242041c19c832f055617241ce8c1d17ca30ec62986d711790aae0c3839d0abe041c36381950aae111c00a94ab0ada0d2c0908c530d664afa0c3c34b0242041c19c8bcd18f61b5c9904121820e0aac09081870b961dc419c87452c3e0e74620934318d11d1608382ab0242061c3b886c1278e173695792308b97061c155805f1d35061e09082ab020e017c6818bd310220e6464b92af19b60ce464086d70ad2) (q (ReplayFast.packedGroup 6 0x472414191a28c3f030430f49bf85ee09da4dec49b0869269e27b962292d30e5c498418f831e154a19dc6f506761b224abcb69072e2d0a473ccb1072e35e241fc83f1f92239c8b34953854636d2295c52b17890cee19d8952921f07b40c0483f921e20fa4a9c33d0069251604a88dc924f0e5c658492580ca484a490c5751c81247668c86591a2d246e8ca8c96921f0a1413f8fd292032874504856f13e904be2b484c1006a04bc27348ff8ada1fb2468c6f7259522268f091c907aa453241fd19311ce3fb23afc0670ebd043e086810f0d91206632380e8902315aca1f480b872e269a3d0c25f25011d1604e81c08e7b1bf495f96cc8e6b0e5c5bb4623872e35aa2eacda3072e33822e6c3b32801160e0c683908537191c11dc5650e1d08e604e831b0599061eb9e8bf882070e745f540278206009c11c80150aca1b34387820f0b8611c423b881109ca070436384bd0976061c1db829a8207009c00a856502061b1c11d94448a570e5c5f9432d872e49d2081c103004e08ec19680150aca14ac27684090e0221a441395b90bca5884b28452b8266009a196c23b0206009c295832d2e7200542b285c902663b0427684092b8a437a196ca0d065914aeb9c823b0206009c00a856512620cb48108869104e56e420495f6865b5aec00a85cb05360f1c083423b804e08e62968014844f02541ce8904841b0a2c29541ff832a155a081c0270d9a4fec08196d6830f1cf41134103804e00542b281030d8e5d92081c0150aca0cb40818027030e09440ff95c307860f043118239002a159407481ff2b860f041e186230dd61c1c1ae86cd041a08ec2d5849f253e1b0c30a8f71246508ee00a8227094208ea0ffc0150d9a55e425d8969026e07fc30a42398e7a170a0c3c0150aca03a4013818708e2596a0c3c015004e1594074832d0d9a040c0c38227032a06342d580d7093e126c1e7838d057e0a8411c92330c2914ae223862a83ff5aec2ea4187802a159477e81ff030d129636693fa82070cb400a8565004e1b34387810305361b1c23884e4853700542b296bb0b960e342e6829b05ea1c9435f84e51cc6105cb4f42278aca089c0d785c2820700542b28027065a040c363944482070f241e383c5002a1594366870f2d76041c0aa847109ca12c44988095137a25b44d6810312090cd625284ad2a510cce2e48624865b0054013852b2dad089e23884ec804f0cb440c8227004e0ccca54961f0df621a4a69840f2ec232aa199c027044e52a41969679030a065419986c12cde15b485194088667005410783b707ce59e40c6838d05d20a840129571020d089e11386bb27f600542b2832d044e1aec38783390d820cbc36385c9041e009c40583350e8a0ccc49087350da230f2199c20f06660e7425a85c9107e1b447c743358b921acc1db83e70e4a0bfc327870110d221bc39f869513de217419a8e130972382219ac4b5096638fa113c335065a089c2e48015041e009c3d088190e8a160c39a84b5124e589483b8bdc8b07089c40c8745002a083c199888911a2160c1ce8c8291a30e7464348898dae0e7441f85830dfe21a441395bb195920fe25a907719610cce1ce8cdd066633823a2c5c90e8a3094b2b892090330054400c20f2b951d161ce8745197d1e8600a832d2ae2083c01385cb076e0e341f3828b05d20a84380802510d220ecbad864f26e61ca239acc43188e0cce868970d07463eba196d7392daa0cb419c832f004e0ccc3d083970b920e645e58bc1096a1cd23d0c32d0d8e1e8400a4333adaa0cb419c832f0d8e009c00a83330f43246c3d0433386665d9c25a839d0b9231c439ac6d71f1d0f4e17683ce865b0cd4196434d872e3202199c33317850cd62538014865b16141a68335004e0cb439a8399072e2f6486883d32e191d162c18cc2865b0cb4b9884b52e761d145e18c070da24afca9983452ab91d162c1935e866b0d3419a928d22860e5c1cc8bcb096a249a19ac027069a1d14b9d85cb10022f0c4808335066520061ce8c8f096a41dc6444745991636145fa824924550d3601381952c9e0e3c1d1834d0b0b5a6cbaf434d8b0a0d3439ac39727651616b9d834da1a236d2196cda31b3a367c3299223257e0e8c4348fbd0719061e19681c0804f009c35d93fb004e1cd400a81870b0a5b5cb69834d1d3600542c286b3121d0d366818cdf2ea232ba196c5652a21061e19c86c10d760cbc36380150aca5b5c107870f1002309c1a6880b1d36005410785c90e8a061c40c832d0f6e1fdc26a811d08ee23c240ccc45174239ea405c19525a6155a1a6c0152ae2083c48d9679076e59bc2c883e70e4a15b417781852c060cb429e880f0ff60d349a448019982340c6688c850b9212cc37187b7104a56ec65747a186721b1c00a8565032a52ac2ab858b01223a4239ac7a10e6a20047e593c690032f4c1cc8fcb192d1cd600a8339111214942c286bb27f615940748819041e1cd42e1818508ee15b4a27811d101620fc1ce8800907f0e7441f480b91a223fc25a880b124d23fe6708cdd1796536463c48d1997e31d4b538cc290335b5446890ff096a206449348898b1a3fd23d0c0150d821044b9c80150d82104435d801527f60ce419796d511fe1e8448e888891a30e741cb88d091131724492839d18562f8c4688c43188e12cc44448ff802a0ce419786c71236) (ReplayFast.packedGroup 6 0x135436887f70ff2488440d8719165a58ba1fac47b07ea24ea44bcfad234911ee23d890101a203342d48897113a0994518489d912e0e7c36d806d236601ac888806f242213d475a80cd004604cc0ce912703a2041497b94190ee9225e36d826500da25844a084b923663ad4494889d0266225a44ec9b3019a008c0cf819d22ba231223dc9b301a203342d4806f00da01ac25e88f504ca238c36d889d12c248448d9911109ea3ad449485f5112e11ec462d257221624aa44ec265097a049444e839f0bea231244ec6db00de01b403592112366444427a8eb5073e01b425e806b0bea227419c913f06f1238e25e88e291eb12f406880cd0b5226cc2ba88e389fa24ea464c6c10d7e0654a4094aa917701bc03591f109ee4402092c969024a261a43cc98d074e25c23a1c3971319049609287431f1921ce034902300da46cc2b991f710f6480c1ec8b6911e91d0e4d986cf250d17d62b494448aef04cc2bb457380da01ac8d98351222111ee1d883ad80da01ac856422580de01a480e85ed204d049649889b31f1a08941d685730bd61bb42b7856d024a27fc37686bf29560e7c45d41258d9e1bc437f886f106e21a427b856f03b215b4092809513620edc394864f0de21bb4367847b0ab651342fa447b8d6a1afc7f741258ff2537c09181250d7e25cca55889c824b133c04a83d10d7e01bc036874308f6097c09291ae88f7133c23d94ab11c51d0e08e806b00d23a740bc825f040e11ea2f5c095135915ce11285eb120215b42b989308bd726cc1128575120215b449886bf0bd515de1cf88c8875b15b449889b3044a1afc1d689010aee15d42f5c39f295623222bbc22512620eb4480856d0ae71afc27ed4ab10f10fd60998878875b24c47c682250d9e1bb437883ad12e20cc44f3874306b10eb637886ed0e2215b449889b31f1a1b3c2bb856f0ae617ac4bc89ff0662109443988670f8a0d641d684b32012274a1d6c3d105c6200c04a84fd0f6e0fd421587e10fa20eb22f5c9b30ade3e342b689310d9e403c37f88670f8a200c27e902106620d642f59624a0431bc44b986f10d7e52ac1cf889ca01f26cc2b786f10dda15b4037806d00d612cc27890f1201e4024a26500f80de01ac03690f10de225cc12f88e2a0131ad435f855b1fdf15443878fd98c922af27dfc4b309f13ef632787ec9f5f17b43f64eb590f60d4475a84249f5b01ac1a89102824b01bc034806d1fb205bc0ba90af2272048c09280e303ea4c9c03c4901936624042ba857113bd3dc604a8f709f1b08944d980951c6609943728f71935a15d44e14a3182665912281ca410aea27c2112cf8d0de602544dc850312621afc1128a310a461392518c0950ad24152112c409012a08944db450381a21bbc06685032a3e169c2b686f30d9e1b044d9806b00d2008c00b8f8d1ee228c499c887b03e20e8c0bd895f02713dc604a8fad0dee13bc1e8806b00d2008c00b817b0272067cb058f709f5b547c0f8856d0d9e4ce27c6c6e91c653dc6036806b00d243cc7ee913b01c6072c0fa878d0e964c0c03c80030281140e3748e330a0624c24d5c571274d140e37b809512da1b3c37f8869012a1bcc1988f7120ae140c7c689ab096a53dc4db4f8d812a26c2281c5031fa93dc604a89b89dfb1bbc037806b0986165428e4edfa8ee1a5274ec06f00da467c27b91a49d3753742f94e9189664b3273dc3392931399e413883b29c23996bad823d1cc70a2c1654e4b85fe0f8a720ce37053238ba71bc647291526ce04a89b29853190c6144811815220420ffc55f03fd38b62b497649c1703848074dc78c8a40226e1c0df1fdd28be2ad8a2e82ab15840aa4db98dd60dfc6874da385ce4bb239bc0630e6d35d60e694529ac3018cb264d47839628723ccc7990e9a01dc00282689a870214b114d37809e4aea695c23b0029346618d831501b1345e1db83e7063659e2637c8270bc9319e37686830e49040e081834d869a3462081c3b718ce0e046b08c6f07ce0bfc081831d1f1a357a081c103190131e67d7869698cf31bcb418d171ac231bc68c8d2b18ce453435383d72391319e68b8d611a3234ac6378c7910a621ac37e86d51a7e55942b28c6698f334646af8c790d2d34ae2db85271a7e1b5437d886f0e7e129c6af921917d619349db86b50e46193c3494d178dca343e298870699fb03e49994c7986162d92637c2151a320e6c1048aa498d70a4c1c84c698e4a0bd40908391022e0672633c39b15493196339949e98c30f8c07bc2ef01ed31761df83bd01b1085e10b83e698af14b47d64c53813a43da345c0d301aa1a2a628c08b012211f2627c08d0122155a626c9bd0a2d311e24185392c4d31160a3837498831afc360811a8043023404780c70192501c0104c3f8f021d2261ec20f289d248672589211cc930de01a81912d2d131637b84c4986732dc9a48cd4985715c40a8494f8266253a614c6690c75309e3899178984b02340478392983f46dcaca916a983347748f5871323d90fe604883f8981b169c4c08c0583de0e3a600cc01237241ec15691769803300415282b120e5300683482a922dd2fbe05e80c906452f8e9d7855497430ba4177863a97170e5cb584b69850647621fcc3f900692cb638985ae943b03fc0a04a0d863a0b42147c621051d282603581eb022a51840a949ef9aee0e5c65749e3a002))) (q (ReplayFast.packedGroup 6 0x14a42d050f5803a43d28ecc64b2ad527d6048808f27c513e62ba84f887b70f6c4fa51b98116023ca014be38196031c048808d17c546c616f8736a09f191c9fc49e7a09e279a8d5d0e706a2459a8cac08f011a50128b7c1a303ed4596431938703a9458e32580e8a2bf0ae4176839303ce03628a9c64d245d4536103813329d5451601a819b2d2d450e3028616a27f4d3c425513d88a618e289dc0ff03b2050289cc15d06e544de2a69258a25355541c651278d96186a88bcb11048e297a599cb4b19c609145e648e9966623a462447798ef22e3a88ac1ab122944463668e19170e091c65b510f832a4572885c05d04aa43d6019841a9a9f34646a750f3a71213d2878c3452b5d438610785c2a1bf0a64a7750dba5ce177279fc2e505ae3cfa86ac2d704d1434605082d0a19f171ca5c50cd8eaa025a856c59d28391d7e85690a10d6a1ae43af80d8a1631c2c35b86cd0e12023c00c802d011602449d6863f08363b8a857c6cd26e142b635a86b903c6077c28b50a38d763092850c6b50d7201ac0378518a133171c369939ca12f1bd41bc508daeea5252839c64720b7174431d50598ace227282bc6e12e9941560f181dd220d31861db974b1d924a946309682a09b0274168504b85fe20e2813c6cd2849408e2809264a0430a541c9501d85ee0d74aeb500f8cee3e7a07bc49f01ed403633b950ea0135d742f24fef8dde167c3934c0583d23012186c971050a0c327efc21118c93f0625d86f7029a14627ded50f27fe4a927d8c5712c5d22fe25986db266a15d445f4faf8ab215940ce4ec182ae3b027d6c4bb29653e36a9795ba9f0f55e42b0851f1ee3016c2724eb5a4fe3a76259929a8a9f153c1c94c298c8e0a641c8838d0d8a045c094863e8f231744614424d8f2a1e5c3c887b3049939962b484ea9cc3195436c928a9c9719a4a2a4be789123f025b4c6850d12127c3934b3b891e10e2596cc5d0e4d29062b384ec946328c40d381a120b528c682681ab2229279e4f3903c93ff48d400f924893eb410484c81a3214127c684a81a32139279e84f81a3212d277e5d98b5504922cea4edc243048a33d24ecc9d918fa090c5f349d9848e09145e04971807a25c24e9c2830f31271613d827706c64b3a4dbc105028126362b09426930f04140c449858a6a0672186d36b061925e637c861a92e717ec3644971850a01da4b4c03900f1259e08a815292c3021c042904a8f4740d481787a3206525060f6923892772a7c52a825f160124ae11882f104e924a624a83ff0875004e006801304ad2406177937d0a3523d6031806506b1238e32582ca91c31164a3148dd8ab216242a948cd85f209ea462c2ff0d2d22eeaac87189157157c074489d8c8a03a244bc65311f655d243cc3a31c9521ce41b888290bf432c98f94e09073172441588391cca177a312d2850c49202e29c911c8fdb0e3c35d8391011e48bc322864d25311d7ea2e848f0a251d0e14e829300291bfe0ee808d01f24c1a2f4c08f01160b2446645798c0a16922bbc03b020206840718189187e01e22b9cf9508765cbc019836304f1140e07a806903de4c6227ec08f05e2036227ac48107e210a223dc101039206221fac1d927990dde31a905885830decaf842258cd618ea0d7d1a306a24782012c93107ea04940d785eb058226cc012847b012a15d43f6864f06ed00961fa8125004a06bc2f582c101a203342d489b302de05d427a85751f7a089227ac2c108f726141bd880a844b0254036806b00d215d43f6822521ea44f47ef847b21610896037806b0bda08948b1910f21aa11ee071885f00763e1a1fac125035e17ac4d9842510ce488404a86d501a203342d4806f00d60cc47308575266a1fb4327837707ea0d442f6910e87eb01bc036806b236243d42f484f50f6d0dde36a806f00da23744dc860d0b8a4e744db42c1936610944339221012a034406685a905820fd44e142c1858226cc03683772cba26121bbc42510ce488404a806d00d64cd41d1836f12d90b0606880cd0b520b041bb89b3084a219c910880b07eb01b42ba889726690b06036806b0445093e2e88e36835f06bc719422386720dd20d7c9b31ee20992012c02501a203342d489b300de01b40358e61035e1b4495f88672442093c2ba9335242246cc88890db0ae60b8c27a8faf01fe075c09f822327a9093e012893b00d601a40bd8397073e263410388aa835f26cc73081af0aea099471941af824a24ec4f889bb0e85009601289670aee00944fa811d024a26cc03580690046005c4ed813929be1ffc3fc8871103606bc0c081f1117616c20d7c9f501a203342d480cf084a290413289bb06fe24041e794ab02cf06547d84025823a034406685a9136601b40358023002e00941fa8139033e06bc2ba961904ca46cc88891f702ce02548b280e308f615cc17190d3216647648c6824f05460b04430908c88f715d443d94d513b106be011801707ea04e44d9811d01a203342d481251276271423d88730af615e427e85031376033c066806f00da01a40d7837f02ce02544b883cf10f223848a992012352403412e80e30ebd06be2af80cf019a01b40358069030206bc2a986c706ea0f3c43c91e089fb1b4437f886909fa1fe49c5487381a203342d4806b00d209944f88397131a21cc103897106f6060223dc9b31202277c13284b513e2) (q (ReplayFast.packedGroup 6 0x38c04382211ef61c4493585e70a364112281c07f20620d440e380d32c923c0c97080e5205e10ee8199035085b0adc7f843a98d3e12ba1cac0b3017201fc81881c70916410c0f681ef0f3640e2148c0b3017201fc81881c701aa15b4241903f07fe24a43cd81e5292e27b430e903304420a421b3c0e701ca198c816414f81ca25c2082c1df03ba4a54814407f820a053c7b683a900fd053e0a7810503be40b4071806103da410c0f59039085a071c06080d300ee1d1c3a7874b265a1ed41b382751256086c1149033205e3e0c9c28fe9206a122c15183270d3e41121b3c3a90209053e08280d3019a031c75e803d007e40bc81d822904ee09d437a8367029e4d3a082d2cd020908ce97d9038820b40a47b6810508764102082d02d03c240e40f1904303ba40ac069823304ee09d49f985e70692411497b848b05ce1dec08287d3109203946d14233a05a07840ee823304620e5221dcf6d085a038c281904527e608a4118902f206600f403b87470e9e1dcc3da843b20723e0c9cf443b838e079c21d95130281140e7b6935f0a0600f4a01902e8a0710b491480e3038e140c03b80092aa5140e030842d038e038c914932f25ba40ac17381e7207101fe0698275018201fa216c50320524a3421645038c06140c216460381a609d400e80c1249210b2281c6030bfe1814822903d09120d24973902d01a6140c81c8d6101ce40dc81a837b26dd180e06080d329fd15ce2449044885b034c7b6842d2a9209ec817828526a240d4814930726dd10b67b68061038e030406985e70bfe18143019045207a1224216902903d607940f681df207240ac821902d05ce1c4c04280e3204a1d843b3903b0f4a212433286910ae609d4495821b20663fa41518307064e40d22b9c0cd018e3af4138935106ce053c9a7902e885b17fc8228605207a12247b69407085a410c0f781e30ae5501e7b680c101a609d4114902f050a40d481b93070656183c1c153079eda40dc142903507be0f642b9c573205910b681e84f7208a179c0e3834902861df43f2842d085e01d400680110e6e0b9c170930720714fce069938ea73f4e7c81a535f8912122c242903d2086408c81f4da39b4640d2216c4f7085948a61a4892b20660b8404380d304ea08a4817801d04f603049248f6d10ea12249af45739eda035406080d31d7a15cc1a48f9d04ea09ec81782350466180c14286c9206a1a9c1939229095d15ce7b680e3207203540698ebd280640bc1429035206e4e7c82282e71ac240f430282772aaa15cc81984ef2506021c821848b21754e7e06a80c101a61a742ff939f0d1255549f94d61838e0b9c2448d6109ee410c0f4902b2a26021439b4d619ac242ec0439405801a40cc21785e72aa9500e7b680e301a608a4aee9549207a179c2ff904509124094a85903aa80325c481747639256021c8194105820a02140e380d30ec54fe61a4827484af095c907c823000a483a9afc60520794b2e9658f6c887717fc2778033087640f427b9043208212760f7935e8877127421d53e581f640d29d6c1eb02a54c1e98390328b030b641739035208a03ec249937e8a070bdc07a92e7205a072c9d692d52492140c81d801d20860fb413b84f70bce16040a153d7a7ca050a136c5e705e240cc04382eb206a0be4822806305a6552c9c2882310924c543c4826d0cce188481f8605207a10bc1f692b284db035c06987110e26410c2d485ad0b7640b41ea81f8801f075c031835127ae4c5c9918797001e09b29ebc00900164f5a986c08704421cc4af4902f05064c347b653eb85a60bac1769031207208841a893e384da4bbcae853d5a08a1224245903d2086140482053cd85920a941428b2aa78f1d9c3e9834928ad4ee60e581cd276b40a41b49038a5230f647ed528585aa4a123f1c4ef09ee1f8a91bd291246d4a2eaa2928b27674acc81f53af801e09a29d6c019017a49229c5c69106494e262db9040a70f073416c8822a70b021c16f9316a6f70b5c16e9035270a40ca9afc4930e4216dc2d45351850240dc1b09030a69f4d44a84534380da3af44b88077205e00dc114803f006a4d4481d5341a06e4cee1b09028a64f0a948195321846208a432682ce8fc7054c81447b1a48e40da3d5c27f251617b43f192e52bc9198e9738f6c87530d8481b43118c420b540439503054a1eac3d287d50f621d8433183a906214c7e7ce902ea60f24ac97dc35d206d4a5697b902aa113021c844471fa0660e24815411180ba3af40e381cf039a072c0e49043207240a481584910b6e1414035808d022216a42d194fd0e3e152c1b2926725294bb613592fb25ea000490752e782e240da971c27f050640bc9df8f6ca5a73db4966d041259705dc81b52b388c240ea3cdc79b20514a7e75e870ea5370a148175299a06e058c8205295a6a200d2948c01f24794a360af9036a51717b41f68489085d4a16152828ca507142c28792cea50348746ab527d8b8e17ca93cc6f70a2d063e2af818ea4eb058c75652578c1a185a8d8c087236148e62c7941ca46705747a352318396050a90dc48b1045014e0298138a433016c09c501f8d96407a909c397194d42be02b90ae8cc70b843314429802210a2908c39303ce0e32101c2030b85482611e842097c7169c5f180d896e32d0488d8b709ae335c41cb8ca8a40704149bd51db8a62) (ReplayFast.packedGroup 6 0x15b405a902b023200bc13c8275219209b2056cf03207a131c82285ed253240a427b80b5205608cc08d8087015a40cc00783892071046e0ea90351e0640f426390450bda046c781903d253240a407e82e905da40cc81c83511ac20fd208dd2992052046c1ef83510e6324a481c44c783aa40d494c902903b23c0c81e84f7046603f4177886d0fbe062e05a902b0062062a0ead29920520764781903d09ee08cc07e836703aa3db4973902d0fbe021c26390328b0317b49718012898f02d48158f03207a4a6481480fd071240e41a8889107e907561b3929920520764781903d09ee02d4815823300620a0c00985ed208a046c0c5c087011240cc81f84990c6a066c22f411ba53240a411981d91e0640f427b80fd0fbd004ea358013085d02d6781903d253240a411980850f0640d41b380b52086121c4d340b583aa40e401480230ece02d482281851e0640f4018801b0e42046c240903f0d360ddc398411b816a41140ea90390e4200a43c190350b02008c03f83670ece036494c902903a202140c28063046603f4018801b0ec21e04b44818b023614d4263861e8ce305dc7b641d58f0640d40ea9031253240a41a886708f0702d48228023005201fc177876701f603623b3c0b509264112398d689072519c62c0836703aa40c47f492992052008c014807f08fe036407a80f91eda434c816458186ce02d482281d520624a640c28c4120520744781903d046603f4018807f01ae0bec17a903920660d443c18fe90316121c2408535208640fc22f867f0b564cc4263932a816b07548189299205207440428f03207a08cc2f68489016a160481a83670e6233f47b683511f0640e22c0c0b501ae3c0c81e81d5206217b494c902903a203f403f82e905da40cc81c822127d60d442c084ef10ca410c82087950f0219c40c540b59e0640f40ea90310bda4a6481480fd004600a403f80b501b60364248848d2086459481f40b59e0640f424481d520624a6481481d1010a018c119876725ca1e1c81a92e30e6202d49078f6c8f0f4a6481481d5206233f481b835120723c0c81e848903a208cc04280630ece21243c385ed00fe0f641e787110cca1a448de4cfd9e063fc481e47879e0640f424481d5206217b494c902903a2021411980fd06921cdc1efcf03207a4a6481480fd004600a403f80db01b212442469043202640fa0eac02f03aa0f7c1b382c520690f7e0c281d507be00bc3c38fe8899712442db85a287bf3c0c81e92992052008c014802f00fe11fc2448487208a410c17c8cfd26e609f406c833d01ea046c7b684cb098e0d7430f41d5805e075417b92fb04e9075694c8185188200bc0ea8367206a4cfc17592cd26de0cf41b98f6d07be038c81641d58bce17ec2ff81d51e0640f48228ff189123fa694c9029010a0744333c0fd04661cda0eacf03207a41142449299205207440428063046603f4018802f00fe0d244f6903506ce09d449587610ece1da406b90330f0221243f2818b0a6a545422f903f07e218840ea842f0cce410c277942a9e073c0c30085f90062006c0118029005e3af48a892349f070bb4179903520660d9c14190889b474a648148023005201fc6d14f038062507a6d1d3ff01f640e49bf8351206135869778f7a93db0bac01793f88f534c8c3c3c34904f11e0e3c387d30f521e0c3cb822106a23fa4133830527811cc61b385ed0e624efc8174929a84240da436c023005201fc06d933285cb044c1c7423385ca0b4c017827505ca21b482282e7046521b617282d3005e4e3a172d03100460b94822807f09264dea3d8c7230d7a18e22c0c2e509ee17b49f143af8912121481e903f0122216a1aec711205a072c1a480db017a40d417c807f206e0d7481c858107aa0ebc3e785ff0e961ebeaa49400885b0ba42164799871240ca3b5c7b12059198e230903e8cc340cc10d828f85c20a3a301d2e51ef50e56820876b206d0b7676486188523035406080d30d4e0c9c91384ae820b121c1ca903c80ff4b4c03f903100ca071c082903903c207ac0f381ef205a40a481595132086038c0428291207a0e5416e926d10ae40dc2779421144240d481d82d7050610ee01f92dc85bb041481c81ef2086079c0f0902d01c60a4481e83952056021403f903100ca071c3a6936d205e0b7405d43958916120c8228503207d0b7603f903101a60b7416b843a8523041481c81e7205602140f0902d01c607bc82181eb2052544c03f9031038e034c24384f7075624944d3926d206a0b743a6903326da10b4817410580fe40c40e380d50182034c1718105205207940f681df2056410c816808501c60a4481a86a7072a180c3c481f90b5a12ba301c07f206201940e39541104640fc2458487208a40f4281c3ff14210e561e8936e8523041481481df205a038c0f2902b010a07b4821807f2062071c06a80c105060f5414881f90b5a12bc03f903105c601940e386910d3621b4822921b0f5d0a46082902903be40b407181e5205602140f6904300fe40c41718065038e1e2c3c4878f0f4a208c3cc8395090e179c82282912079041603f903106a20b8c06a80c101a63af42818105205a038c86990b3206a40bc7f886a70cc24102281c07f20620d4417181c701aa034c3bd926d0fa64b942818281050640bc81a90371fe21a9c9b79247056e0f448169033075e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fc13682bd00f2041481d805d04f90af623f806d001a00dc01f903b04fb0fe42bc903f090240f2136c7470f9a515a082c43d020a40f482090430c0a53ea12dd03525f640e412d808d2a19096e9dc834906ce003419c94570f9e1f4c3a5930f26860db48144233a052075c3cd41d59232507c20186150d4218e20c9c69b0729062e07c869b09264ec20a2c3f71421045e07d909a819f158c25740bf86921a9c1b491bd20720f449b240b382ea40da056c1cf2a81004e8168f6d002602b481a869f0e6201bc81e8481207e02cc05c806d2062033c05f8ebd06a242cc817832705864ba2009c0b500fe004c1779372816b00340158019005a024481f8481207a17f4af040ad816602dc006807f00da01bc818903d109a434c1418481012a0d2481c903f00fa3f6c390874d07a202b43c79513205607e42d68116802740b47b69035002611fc03f80d9016a40c40a2819306ba062ca3985ff0d19062e1a4902d1eda004c05b847f00fe16a42d3818b09de14d4a89902b057a050a0c9d03907aa3db400980b301723e7481785ff061a485c993418b88fe01fc75e81930b5105168168f6d016a40c423f807f00263af439081450b52062c0c9c981207e120481e860b250609da0c5c07f2a26045c81541458276268a05ac013016602dc05c807f109a434c1a490391fb60f4405a95132056045c2d6947303f24f7c3c785e713a5045e39080b708fe16a47bf84ef0a6a0af442b40b58e4211fc03f80d9001a3af41c380ad207e120481e80b50b523dfc285850f0a8e181c364870f0c5a1a3a05ad473187a4f7c7e38606815b260461e812880270be417d903121a640e2006c07f1d7a00a40118031253240a4781903d016a40ac08b8119001a11fc244848709024114821903f0a9a117c31886c90e3a48ec4c0902d020e0be417782fb206240d481c92cd21a63db2006c0b520564a64814823301fa008c014807f001a410c0c98145002641140c5849f01b203e49d0902d11be40d2009c00d2086051405a902b0046004c9d0903480273c0c81e81d5206217b40069043028a02b40c99299205208cc011802925c6004c0e5945d205905160c981d520623c0c81e9299205208cc0a2825b208a17b4007903905da0bcc81a903325c6211c3ce87e52515051606b819303aa40c400690431e0640f494c902901fa02bc1b390351b460bbc1748145208a40cc3bd85ed0c05096e0c981d520624a64814823301fa0bec17a90392066075c1a8938c83270754818800d20863c0c81e807f09de41040c98367015a40d406b85b71b460bbc17485a3208a40cc2f68f7b2c960f7a0c9d29920524104277800d208602d481580230052096c0e581d7205a40e4a2e85b90186035c7f99259077a064c757425b83aa40c4781903d07ea40e412d82ed05e60bec81a9033208a021c11085ed25c657a212dc4ef04b6062c13e904484b74a6481481d5206209b481b834907ea40e4781903d2082003482180b52056018c119807f262e1da43b0874b0faa1e9422684c704b6187c81a929107b241141c483cf20661c44146866505464e2a30fc2830ce1131e0ea9031016a40ac11990890f31113612f842700fa4b2a136d299205213bc11980fd04d90fd694c902909de0754818823301fa0d44136c26d208a062c39b426d84da4a64814823301fa1cdc13ecf03207a075481885ed0c9e003482180b5205600c4011802900fe021c044888f206640fc24b854d08be036430f863723fd09b60ea9031001a410c05a902b1e0640f4018807f01ae09b40438089206640fc17a854d08be41142d586370bda47fc447426da532199c81441d5801a410c94c902900c608cc03f81d501ae0bc417b82eb05f240cc81c9035208a021c0eb83670ed21fd41ef83f5205a09b427785a30b724102136c27d253240a40ea82eb206a0d9c17b903903ae02d48158119022e3af413686f312e50fd60ea800d20860bc481982f9208a021c11982eb206a0d9c94c902900c60bdc81c81d70ed21fd41ef88230f12035c07e807f07aa0fd43ef427d801a410c0ea82f120660be4822808704660bac81a8367253240a403182f72072075c3b487f507be208c3c480d701fa00bc03f827d205a0f543d483f583ae13bc3b285a287bf02d48158f03207a14d42a6844d207d09f60ea82f12066021c11982eb206a0d9c94c902900c60bdc81c81d70ed21fd417c904501ae003482180b520563c0c81e827d09de41042dc811b24b240fc29a844c84fb0754175903506ce4a6481482f72072075c1789033010e08cc07e802f0f51075605a902b023200c400d8023005200bc75e827504ee17ec19d411b892e44da056c023005201fc06d9318801b00bc0569031001a0bdc9fc80ad2062003417b929920520764781903d09ee02d4815823301fa046c99180870f31046e01781d4801b02b4818802f2072046c0068367206a0bac0eac3df0bce09da006d03903aa3c0c81e80fd253240a408d83f50efa1f9498180ad2062076427b80b52056045c0318233005e4c8c9c2800d206610bc17885e7031609f4822837329861bc438989f683ab3c0c81e80fd253240a408d83f50efa1f9498180ad2062076427b80630466075499193852809075605a902b02323af41b3903505d627142f383de823702b481889ed206a0d9c1a4929920520764781903d09ee) (ReplayFast.packedGroup 6 0x4b347b6828304ea40c205ac00701b64b3403b8f6c8167002494c902920724b347b68285016640c41a888d681671d8c004c009207101fe2dc811a8013001c9f2807f00120d2494c902903ae001c07c902d112204fa03fc349000e036c9668f6d00c203e407d902d1aea40d203dc28327c900361bf9252800f064c003903d259a3db405f807b20620a0c1b381170bce490481d803f001a4c6c3f8400d800e40f424781170bce10d41f5800d207e411403f806f022202d4a8b90330c4202cc2254117801a40fc8228007207a123c03f806f022202d4a8b90330c4201ec8188221017e0b5c9668f6d05064bfc4234111801a40fc0448111017e01ec81882d706ce003481f8089259a3db403080b3000e40f414185e7248210ec81d4111816602fc03d903105ae4b347b6828306ce018412b40b5a072123c03f81d703b607348149043205a4fa428892510b761f2c2d4400d800e40f448c85e700f601fc003903d00de4c2405f82ff208a02d417e903907fe024424780b320620b5c1b3800d1d7a499493884ef001e40a42868511046e1cac01a8037016a40e4003903d24ca02cc05f836700f640c416b84ef001e40a428890430e26076c9668f6d0506018447b92dc816b001c81e83ff091e02cc03780bf00f640c41b3807f2a2e40cc91a89190bce4c348208509204640a40ec90428167001c81e80b3208a121481f93d524c902ce0599043017e01ec81882d706ce4b347b68283253208cc81c8007207a01bc05a925e816702fc03d903105ae0d9c9668f6d05064a641199039000e40f4037807f0916120c822903f05f64c22003c28f001a01fc8208117000e0d24059902902a614140ae826d208502ce08b9041039602cc816400780f640c416192cd1eda02fc14182d704d64bd43a3879d0faa1f9408b836703264114397843d207641048598077205e001c088842f205a13bc0ae902903b2410c24892511fe61a443888664822f01ec81882c3017e0b5c9668f6d05060d9c006807f022e0af4277815306924bb2161c5ed04dd0af615e828f89020a3c81f42bd817e01ec81882d706ce1604137428fa59a3db4147843d25650a3e05f807b20620b5c9668f6d05060d9c5f3826e822f045c137c1932089045e08b85e7259a3db405f807b206240a416b828306ce01fc5f384890b02025484484ef09ee410481990430b6e124492785a92a2e1f2a08bc0bf00f640c416b92cd1eda0a0c1b38061032641142f68489111e095a082c547033901ee08b82f120660be482280bf1d7a01ec81e860526ee507c48c8403207e190431081051f2613147ca9036820b40cc17f92cd1eda40bc1648285058501ee03d8663022e0bc481982f9208a188403d848905ee40e406b80bf06ce0bfc9668f6d00c209bc082902f0f460c441ea8691051e40b2137d2cd1eda0a1481781058452542a03dd2cd1eda40ec21e807b022e0bc481980bf05fe04147c993cd205d04169668f6d022e0bc481982f720720414816903702ea410203dc11705f2411424482f12066021c17b903905a602fc1b392cd1eda179c2fd826f05be40fc230903b007e0fb421e82bd00f50b7e8229033010e0bfc9668f6d088e18841f88641057a2df421e903b2a1640bc16482c3854a2cda15ec5e709120d9c9668f6d00c20a1481790372a1640ec21e842b20824c540b1931703ae40a208bc06d017e0d9c9668f6d00c201fc75e9309207e022415e903d022e12041f88285032640bc81b90452a924d4c7ce836106b60d8c16d85e70bf640e481486c903ae4c5c98a842b085e218c21e84ef2086410481d93890e0a58aa15ec06d00fe123c06c802d0c0a507a08bc06d00fe111c08b9043092213f406c90330326411431082bd09224e2425742bd83261a8431e88ee822f02fc0c99041208a0ebc16d83f1090202241b392cd1eda0184006807f262e4c5408b886305be10ba08bc2db06ce4b347b6806128ca1d1c2f387ae819f0b5415e40bfa06a01fc05f848f022e033c818411785d61814ae340cf8d4e02fc2478193208a01fc037938120660b840678221253e1194238903f2076121431083ef08964f243f940bf872a3af481e80bf03261a9c82280cf0586045c24492cd1eda0ba4819929f08ca11c481f903b0c4210f4225938308550b0e1f883ed27650a3e25785c1208102fe81e80d7017e4dbc147831d072a11fc06b876b259a3db4071902508de40ea147c0d726c5096e4248664817f035c75e80bf286e035c9668f6d253e1a8c20582bb058640cc8178281206240dc92383d9205a40e40829321267d02fe81e839508fe035c06880cb00fe064c3539373091a41141939043207e0a8c35380bf20620a3c817842d2066188442240bf87e20d7421787dd0fc21e9493687d107be0d2412d80bf028640a21efd33f1256198205fc25b017e0da4173903886bb003403f835c851f0a8caf2821d0f2a1e9430d828f01d20aec81943af839e0764816815d20510e562f3836d8d4e18521aed03709ee4cec3f1430da59e09da16fd3410fc50af6152830e84fb0b6c98b426d839e40b212dc1d903b64ed2082d037020a40d417582df010e4ee4071834900da01fc1b0902904b642ec8d89513011a4e8442d95e284b703ec175807f08fe0ebc9bf80b52089041616f828b010e4ee4071834900da018400682ff04b60a1481793c70452)) (q (ReplayFast.packedGroup 6 0x1c766dc81528cc708dc6dc8d028cc353a4a5f458b86e6161e8b9838e846f19c411b8d050b1a333436a85870d9a198a2c3c5630a7b1c3c397864d004e33c211bc6710ada21ec1d192bf0e2214f464b8fbb0cc20ce4338856d12aa25642b2838f071a06540c88cdb022e054466684b5046d14f62538d010ce215b495f886f0e7e21ec1d18587041e31e2102c4b5255214f408e82048b0f085495f8a8d07422f4c338856d10f60e8c4aa895907ce1c7465e876519b6161c2c58d188ecb21a440687f9096a14f40d492a88e3b1b342b0872e8d531954911444d8b8e1134349468f8aca4382338c5630ce23334293868f0b8519c633886a90e3a340a354c4a71a0219c464b876510de1cfc35486968ce319c468286db0ac6129c68084a9042a170c25085311a061bec437873f18f225544ac85cc8ed723141f44767ae322d423b2c6711a0a1b6c37d476387620f92398c6e713751cbe54683a10e1e19345e9471f8b8e415a338c6710e3e14c46814663995632f437d866310d11c7e38f90d919011c7e38f864f0dae129c85e8d008e3f129c37c95c10c3119c638f85c30ce2085464b472b892601ea338c71f0b860f44338471f8aca1c7c55d83b70e520c8ca2383e68e3f159410a8aba8e3b3fd455d471ba1ae1542354c30b16a11a662b08c568d1f0854338c2091575199e76085188cc71fe46fc8cf08cc30e6c5464237846e32f2320cbd307420054546463fa5aa05ea1d4c08300c20374b1d424d89260ea2021c27f043a0ac40708043049918de37985188be3173c32c85f08b2f165c0c7461f8ca623ecadc42f58c7e18e417a868c8c175a7434946078ace139228fc05b2c6508de36686f70976147c7ba8f8709ca08dc9b440f781ee2caa295c92b04f60bdc1c640f781ee1efc4158bc50d963044123957518260e7c2868a6689bb0edc33b92a481ef2f1407b8bdd066204741a38247182103de29580f7182e5c145f992c10c0e13742034607823a30241be8db91f96303ca728c0a81ef1bac48389052e0a2fcc1be80f68a571bac36586c30d8a0dfc2958c1724a605641b9837507964b3c2fd82768a571b142958db9181e0dfc375811d0a5e14a40ac8c091816585c1b9452ba58214aa301c37306ea0bdc18640f7ab6e0eec07b4581a9ce16c22bcc6e51fc515ce406881b035a16c2287c23d2b5d1436322922e86e30dec1d88370898f0edc262c0f72cdd117e2ca966e889b214c41a9056883b107428c443b8b8a1aa4ac0863a885b02cc36188e088570dfcaab440b8ad20712201c25104aa192c9ad43f98e364a24ad243f580b6106a0fbc1cb03ed0f7e34c870e875f31747f78c64872b17fc46640f787ca0f8c07b872486e30ce44cd436781260aa460f4363a84610ca1b0c6532eb50d761bd956086b719ac7cf43238dda1c9a188c4832a390bf6085819c85f319aca1d42e992423a4a16fc6452c590b1635a92548313011406f81a32a360622161c5a103de1f2a15fc64705320b3a15ecfaf0e1d0a3e41387bb2b7a177a13ec5672be509be335872484db052419c906284d719a412742698cde4fd2133c6e31d21095e32682d084670afc84b42318c0a2462110ce3d0aea397a10fc1e92e8d064e35f86c706e5050e18e83e2823719443494117897249ca088c409088e204205fd4ab03fe3014b6240b58c8e0a6431f40b388b2503a055c0ef015501f636286bd06e101ee17d95388027039c13e400b8d0a1a3424c863e8013000449582b905d603b419c80090dea4d1c191400984620b12003c64528a9000600080b5206a0b6c137400587061c140bd40038d3a0c92000c007000603e40004003816a40d49668f6d05060014818400180024b34004903f205a004c81e929920523db403d903100061d1c3b992f524ca246427785e7275e215a004d29920524b3424284830011000e816807b20624a6481492cd1eda02d400390350002004c81e80db00ee002c001903b248228842f384ef13a649b442b407b80fa001c061931f259a3db405a9035000e036c4b88747265a02cc03d9032816701f40008013207a181490b4005816a40d400092cd1eda001494d407d80020d2403e9031253240a400392cd1eda03e407d902d109a40d203ec349002640f405b92992052001c06d92cd1eda001481780fb206a25c43a38773028613bc9bb4013a53240a400392cd0912121c07c8009a08a004c82140058452001c06182772bba17fc2b9903c80030004002903100124bec00392cd1eda4b6c817828527c9002603e800880f7087c9424009800200148188009253240a400380db259a3db403092dd000600f439b902f069202ca002c001253240a4003800900f6001203ec007253240a403dc1cb01f240b2002c0b5206a01ec94c9029000e036c06292cd1eda0184411931725ba24943a38797000a13bc03e8269084e179c21c903c816b03ec003407b800e4b3403d8f6c8013021c042871e8003001c9f28009259a3db40008285050602fc81782292061000600380db259a3db494c90292072075c00096492061000600492cd1eda000401e902f016708a400380c304e9000694c90292072075c9668f6d00c2001c06d800125b9002e9668f6d007e02d2000c00920724a6481480070186021c000800b206602cc817822b017e02d43a392f502223e74818411186a2099a05fc0070186) (q (ReplayFast.packedGroup 6 0x2afc05a82991136227c1e780d9071a0e4419786bb06820cfc0ce845d228a1524523809b17ce1e841ef91d112e6417a60bc67b0cde230e1c3905e8f93153c53282990c8e1b142e8838d24220e1c1e7905f05f60c5c31e846717cd153e53282990c8e226c44f833911860e341e0854f08420afc07680d9157e17441c3905f04d21f2431e4abf816a126471b454f94ca0a6419c838d07464b7c55f8e370a9e193c61f4abf94ca0a6446186471136227c2ec85d1070e417c55f863d0cda4c045f38ba180aa095255fc5d114ca0a6419c838d0782531c46186470c62214c0748549157d214e545900b070e417c53282990c8e226c44f863d1c6e2a2436292110a1e1f26210845326010e1e5458a650532191c44d889f0d220e1c362838d24222a243e4900b10a6193c32a863d25be0f1cad7823d08420afc076845301b1214e8058a650da63b7cad7884f85fe48223e4ca7d14ca0a643488a8b070e1b141c683a30b8a291c18587c90d2a214c42788352442415ca9d8a7b2c724b7a3e4ca65053248441c694c70c8e227c32786550c7a4b7cb5983c72a1e54a40948f9901420afa1c3ca7d14ca02d471b84990c9e2a2c14c864720be226c44f8a890f921a544288853104e21aca70823d08420afc5d0851b01da58e406c8a7b079248449648391201606641c347c994ca02d444f82ff17ce108402a823d2b5e402c60b87c908ba5a224b9ca7d14ca093c33b92df0c9e310419c8a7b272e220c39f8a7d12e61a52620ca65049e19dc96f864f0ba20a641c68c17074630fe911900a8f93299460b86c1065e1b1c1cd83970a9e29ec71b864f016a0a64323838707220e8c7ed82fb187e40341128a8b20be1b84523825f06160d5434a873f0f9130fe1cd8397150a29ec22392df0d0e4e5c43f880d256e2a1c8ad9215155e2a0c2908516870f0e6c1cb8a8506821b043638447030a0e1c09491731d924b7c9cb833710fe2a0c4068517295e14945434c178a9e1b2c71b80b50532191ca63838d24220bec38783cf0a921b9490f86c88a9f1b2c05a8299080e1bac19c88c30a9e487ca634c0f834230fc4f642978c8e176414b863a981b485c31d4be785324eaa486c08b059224325e9c08f1f6d2d4606080d5095d2c262e382470bc12af6676857d198d2a367228e8494ef15c42b78dda94270edc1c64a0d8b1257024fbd2650c1927b601d80e300ed27a604382d5262d274e07d84ae938b02a43268ee2901312e42b7880893771b642b887188ccf1ba425d85212cb6199c9688ec1082e31324dbce0b26164bf24d3c67728a9268e8bf91c904fe468a4cdc08b05910bae13b955505d60b224b9c30b148d25c6018801f027125a60c982f70f01258606e93d892b3037c04c495586560b224a6d2212a75180e3628602925315b443d488d81fe2232333c6e90cce4b42483c1252c2123de08993ac91df1b5c3688d4491c70e5c0ee48d7872e3282466c409119d22464908e7e90db04b409a803483a307240e8472b81f21caa2f8c6d90be114f6286853c8aef07242bb48658db65322431c6d324f91e9606987a490b71204b13424d81f60932162c5630589213606e8968908f0c74471447b8a463f021bbc49906ed06860d0847a844b190c11244fd80da13f2010c02d004121163258a0c8fc7156c4f447d58dde42b23e9c6431c951f46041896084a708ac12947cf878e31a23e6c0691a6d1ebe24b8c0c88ab024422a47a9adb236823d2c3bd2e35008600c80208f47166c584479d87ee100427547959b9a37942ba8ddc843f153410f478380b24aea0e8c0df22dd042e0e889b6820b07a408581b702091e0635f8f8a8ecf076c389894c846f0bdc13d41dd8f06340c11b8ce721de32ac0ee8cbd19e21e0c3ca8d0283bb077464b823719ce07cc54687671a021b342b487808ecf1e0c68181dd0ece325a3cdd12f0e011e6625993908f0708dc36581dd0a7a2aea398c5752c111cbe32590268a7b454c00a41dd846e339c3978ccd0a7a34142ba81dd1a061b6c94341dd8e5e333429e8d05046e339c2ba81dd1a021cc4655453d8a7a340c4aa8959070231822a5c6c70d7e59bc2a592768c832af42a8453d8c8208dc673872f199a1b5494396930ada336c29e87228c831cbc66686d503ba340432790bc8a7b1ad429e438b8c9a0e2c988968883bb08dc3208799291e1cbc6668ce712aa25643c1856d0aea3414883872903ba3f7a3c1c2370c821e640a1948f03e21cbc6668ce70b62207443584250f051e663978ccd046e190467383a3076e34142ba9335110a208443d85b11a0607c41c0960c8f0f1664a0e472f99561e1c3978cbc8f2f192c18e840314191e1e3c38cf10f2b56cc4a4472f846e1904366856722a61cba3c3cfcb1a051e0e1c08d028a7b157429e4781846e3f3c320477b8aba57ca3b7c11d29991cc611b8ce70ede2214b7f8cf90e6214bc67895f519791dbe11b931319cd1d962ae80e88ce30ce41c695550edd198e37c8616846f19c433182371a06104455d4671846e340c338856d094e340436786eb0dca1ba43738c811a0a333467c920b0caa220441a8cab084e29da331c6632e7208dc68186cb0aca4952331c663046e340c37284108cc72d4411b8d030eca33e437384a71a0219c42b68d050cc632043bd8411192d1dee7f0830b1426220a3b2c4a71a0219c42b68e611a09) (ReplayFast.packedGroup 6 0x9245954cf18dca1104a874c6585960b3c076832a85571644155821718c92f4e1db8cf08c6318c41db8bd319e35a44615c38118c12fceba18ca697a718c45e9861a85570c841554bd3876e1f2c30b43af8faa0eba564c3b72d220f9cb328ac903fa2324632872495930edcb4883e72cca07f463297151433124439442ab8632319415546418a9619024dcc39f159124a649489b3873e0e845e2492994fe0e7453349079f8e06741a08fc4819b16240664631920e18c44d98bd31912270c4dc463197a632244dc863117a626cc6bb8c891ada14f467886bb1ad2172c2598a19073a2fcc4949684850f09147cd8305050d2f4e61586cb136614f44a24017802e2f4a49fc017127d131e00b84c68883005c22047c9802e1f223c1c0170f0521b600b886c98c3005c630472b802e1caa330c0170cc1131600b84c48717005c1c545d3802e174a71ec017252d09a600b8268875f005c1d74e33802e4c22717c017269d01ee00b807a9bbb005c8af4d4f802e353a19dc01706752f8e00b8be2965b005c5964dc5802e3ef26d1c0172d81346600b8d1898bb005c62e46ff802e1bfa632c01718c930de00b8c368b9b005c2e6412f802e04ba083c017020d0cd600b833488ab005c22a4da1802e5a226bac0172d2d358600b8ea29a6f005c9c04d05802e545a681c0172a51340600b930081d7005c0754cfd802e527267cc01728b90c6600b831881b3005c06c4035802e00d2260c017098130ae3188c2b13662514678c0170dde0d2c3ea853d0d7630942e59378985726cc31885331856251266dcad1073e32ba615c53d0d76172c80f8a198de20f1486c8a192ed61c924d9c4a70c6124262b289091402009a318c63112da26cc30d89c38d9614f24d9c6311ade186c64489b313730e7c55649b38d961594286463193662512292c0170dca163429286309367186c365853d0c361b2c2b2850d242526c62c494ba935b25144b6caad073e32224a2c397073629fa286d2550a1a009a498cca9073e2b2a494c0a92721228ead283e6913b091c8da4463802e55a4324866b044a1c3c25584a308c631744518638844b005ca05866b0d6a1adc1378723044a128c0f782f326f1070e05488110386111cb2a45738ad622720d2c56f0ae64aa495c87f7034a5b7a2b9c1a90ae654c2483cd67072e327a482c64d01520b3a457c73f20961a52451c6bd04dd1e0601797448c6311049944609802e2384a5d84590c860e2431e84ab24bd17ae14c8e2f0169059e0b381fe8a3b14741c488e08a3b191422c80b30c7a17449ef4425a9761b0c1aa43ad832a0e421aac55d08b202cc1c48554858315642c486c30d7a15443188204857b1564335864329420812133c6c904cb005c30442278cee093a102c5890e45049610f863881a315749e140cdacde1ad435f9107033606642ac85511fb20af204ac5890b8501be33b95c0804b105c3034017ad7a005c1c0802480db3f5c2f69010804b5af400b8cdb1f9609942b68025076e3b22035c3ed082501a68f891a30bda47e200bc9451c665af40348cf9042a01ac29390a1002e1594498870f0c9a089a035c06919f25af410a8095203226b421288690ff201ac457811d29bd01ae04a96bd042a0dec498896d073e0e74451890521fa099a034ccf92d7a01ac034806d09de14cc04a8425203221a425987f909aa047467e817a80db17ac67c96bd00de01b40358095019a25b41bd83ad05821e04a6583a31252270a066c9b320320254b5e806f00d648741aa8125019a33c428e84b1098626c4b4a8c2b13850336b5e8931073e228c103921d10d220343fc80950ada033477e89b10ad60812066d6bd040e034406689070b4e05bcb024355a43a219c3e2886f106e21a43fc86d72032025468092a909aa26c425886ad0d623bf44e183550ada4a1a1aac6d7012a01bc036806b0a3a1bcc4dc825f20ae0d548d24d01812a5af408e88af19fb081cae44cf9812a5af4498839d120a0e7c8a688a2995715b4b77402384fe3aa200bc06b00d2008c00b8caa99e301bc0358f9686a7097c1a94ce7940200521aac71306a9336e29896bd00d601a410a8180999b156ca674cbd8152095a057c0af00f132ae09c817a835f06bc88047418e82537a64bc6e70e0d32068be91670bda460a63cc4b31f1d31b616f86c3297531a61428fdc8e8b082c3a24c57853e0e4a626c05b2df1310632394c1298d2f3e537949b179d30fe25e921e982f29d41cf8bd4898f0edcb4884c6966745c43829176957b15a427643af875e3174a1d4973878a09ba474c8e9166524fe04690c691df5a9455e8cd491872b241cf8ca6913f0a94832489b98da0c146e248538daa23ba396c3d50e591fa64df91288f9321b427447c78e4a16aa3d0c06300ce43e2027c04f04a9199e8de80d713a5153e307866689bf137c92e44418e4e1cac2e143df8b8e1ff441587e9106e178422082810be50e1e1e29639127e1c9204dc89b14ca227c14c809b07be1b1435e85d1298e48441c3905f281a19ac42987232d6604a49808f9908410f7e04d8a65053238dc11286771185026e5328a7d05324b7c2a78a7b074e1b743e48e370c9e1c5c44087c70136484419783df04d62a2c3d08a4687bf299414c87c91c6e305c323905f12e6002a04dca7d14ca1f2471b8c1725be153c53d86dd074e193c38b88810f8e)))) (q (q (ReplayFast.packedGroup 6 0xccca3782e12dc91f8e1cd8a8a88d311a439dc4a712f111a639d846914061f8c83786d70dfa21a441d85c9289654cca4680490dae1bf443487f910ce0e6c5578895217a2a0a501ce7d0e761f8c6648cb919c612cc5018014a17b12cc20694df2dd61eda73ec6d70dfa21a4a99823d2896102441d85c9041a412a558c1331cf91cee39d89788fc70e5c234473ba17a4464296c52d14c911a63f184690dae1bf44348827215a432439d8c8a8fc71f8c2348a650c9a26323f1c46912f21b5c37d886922321f8c5588c8919263e3464551199be242f62b386cd1f9d2ac685e91248fc71fe485685c90fc60cc41cf885d155e12cc55850bd904e0d14aba50898726484417e4e7d841253aa4e2c23d118911a623482090a5a271473e94eb209539f636b86fd10d220ec3fc8827023a39f4a6f85c92b7255d484b9118938b11a42968d810dae1bf443488272aea1fe485e8c8a88d311a436b86fb10d220ec4138da511971724adc9575081208f484444698dae11a46f886fb10d220ec84d80a91b02363c25993fc8fc7322ca6f8c8c88d311a44658da488d31b5c37d8871104215a409988cb1b1e4a1c2d996930ada07c46cc81c5199a11a43f148cb8dae15a4099944b0812232c66684bf138a412a88ccc8d073a2fda884c39b22a92f6e1cb8cb697172e2c5ed8c70a20f446463850fd872e2cfa61ac305186943e61838bf6a1df498c80350e18736291a869c25f1929433e2188616a1931b5c37d8869104e55d43fc90bca18f446c5b88245178542f6123834516d6537c5b648c5918a32f2859c39b072e29ea72fc59f1cbd42b68928c92a1431bb463f509baa661724a259097847a10241065089841a009a831c39f156137c600a8a64832f00a40cb4c458dde3112286c56b0a192436047890c89bf0fec26f48f78af237c21b2c36511ed010e16b8042a0bf018496e4ddd811637720e9c1d324051f3e06987ce86cf0bfc1b342e381ce4e1a007c2e3001d1d7e07c875e9b475a446d1504b804e4aaa5edc39d17b50836482820d10211aae7c686ab20ed411626a8a9895db2b74a6f8aeca0874afc347886e9a070f241e38d02a0830f246028322a07f4ab4b50503da876167462e503b876e3af281cc9371a2940de66483971b1d40d6a2d8cb8838710240e14e7d9b1e537c6c04a35946a52345134e3b830238ec9d64e599cb212e473e5033876e0c8a818c39f149d29a61cf8a68a03308540c14a63873e4064531502f873e2a8277ed1d1073e442271dc1830212060255bcefd27e22ada546ce3b151940b60cc8d750aaa1b1c6024d758332155a15bcd01056e48420cbc0310036368c6ba8293032e0362809d0070aa93fbe1e48fee85571c841554e478da6404a110c2210ae2391a522c39f073a2912815d02b148a0e74523502b873e0e84592476789161d9a27cc4b309f140a61cf8a62a0330e74adf50138daa1b5c69e4ac9863a2b22808c64d28513f7e37683b72cf20334b378725120f07a448344eb88e613ac0b78606982f305c7ef83a1151d40361cf8a4a96572cac5a14ff3969a0e7c52b4ff187c60f9410083189fd305a40b783e4842f346410b4fe180aa01640e243cb879619d4aed4fdf873a305a7eecbd1074200545454fdb873a0e7c00a8a7096570e745954fd98412299239ac73516a5296e1cf8a5a9faf07bc2d343b986f60ee47e3c14906dd3f162b78e8a9f8352dc5c94fbdaaa20f8a7ddc4ab1f6f128c06c4f9d818a035410c4e458de20f347224e5d8532569a0c9c19306192a365468e5c8b2f130c2cb4f9782fa06047cac04d24793e3e8718b489f170304b92423386720ec48ae94ef22e608ca7c3c2ff1efd0f0ea68887e87830f041e180d889832d5c1cb8b78882f159c26084e709ca105c43644c18ace12fc260886d083213b27c1c5a903d2155a7bfc2cb17420b327b8cf7109cd3dee0f780d89eeb56dc24f8f9e88170ce41d891bb22b9084e099840a80f7084c03d4c458b1a11022c3c58706f10cf619e8c449edb127c6a74f038d061a0406c4eaf87763aba77ec39b073e324a566c39718e5213e566839f03b919e642786948b07093c33c867b0b9a160c06c48e78af2239a6e7c7950ae215f46e74ee3815215ac0e0468f8ca622ba330c20f2ae2198434741c38ad6070a76fc6790cf603624fbc9f728a918c63188a4c90ef0b349338ba08c630e7c5a142f9a84621da092c66b0c860be413793a90d821af4092838e8af315e47c4863099cf1cbc366856919cd080e2c882029d533054742c39d195d26ce1ce8c0a8af318c4748857913652b2e54b839f18e526ce7548e911d0a336c76f8acb073e26cc49a83b71d5e31cc36b86fd10de20dc5a18ee319521bb4113872503ba193c32688ae9dc7171cba7905703ba193c61487289d5f1bc41bd84c49597229c53f839d076e299c7578acb0dda089c2628acd06f617245268a970dae4e7276fcacf073e32b2760c42103b93af65b4872490632094418975a9d5f171c369939d14993aa674288c29d4712e48674e938e1a0b42220c4410e453a46742896d1d0a2512744c0c324990eb60c68d1883fb082c0fe9259002e0eb2742c6311cc315a436691530a1a2fca1c3c6f1070d397e2ce80d89c97164434487289c8b16443934d779aee2d0a55ec339078a172c4af8e888a5b04cc2b482090a5a07142398abc9aef) (q (ReplayFast.packedGroup 6 0x1acc823509f8c9e093a748c66b265127de7488d788f23190c3c8892b13ed42761d18e409c8f2d1c5e48f9b199537761cf8afe970f2bfc1cf8ce28ecf29e4a41460997920e845414155ad6e055472345d78b8e2e1a25fc6cd2c35115e2eb8456804b12fc01241fd893e07f228ec2e70ecd1096304851d08491cc636d8730871702341c5418983920622076c0ed1bb925ee4bd8bce9fdf10f47aa4217842e03625e6c299185222d2075c847108a0edc149948f20aa286407547d5979a2f24b908bca875f0edcb4887d5075e3fbc18c909b84220f9a629c64708420afc629808b01460eb42e68abf0d8a09940c894c698df091c63742bba04e0ec415d94eea11f1b3484743ad853217ac1c88e4109320eb284bc647053238dc9088edf001542563278e40a0430ec4810508f8c8e52c253cc39d073e29e2844c39d28b125ee95f886914d256cc494463ba9ce25ea11ac2350c7541be13d82f707c541b6017819c812302340488554a09b319c00b49738de225ca81cc3c52bb653cc75e47c98976148c3e446038d86180a7eed4ef22ba55547ee502186f6050a03ec37b00f93f768b9836e898b0eec37884c497db0e745f64fc39b4240827e0cc7515330e7c54c4fbd87422f021f9c48707e53e765e583a115093e16adf8bc09ee70e7c54f4b05873e2c1274dc39f14a93a3e1db81249d1745fc8008285239139f672d8a86920f0edc3779695287616544834a6994d2577a739c1dd0c9e194439286ed1fb9396e1d0839f1799117e377845e9c9744fc4b04e0183d203626fbc18302fe077c0a948eb82c623aa634d555107d0f66b3f83d90719300604e937492ab022c46a8c010bd10326047808b017a03244aa4c678182551a44ac8950a2528662498a1885770aec99b49f78cd61bb42e889f698a3114c06c4831906255d22edd2670bb5313e1f8952110b519fe33f867d01b1164e3258592970f1b8412f8e9b1f350ef61de8c66862f192c18b82f308ea0b322a2c6ed0c8e19dc2a289a680df1bb43238677134e01bc3928497077e168a3b5c1f10ed515162a2870e946328c456a84b915ad2b962e485cf175928c625a84b315c927c606980d5077e392a2cdc2992111000651889f10001063e2cd818e958309a431d49b1805a106c628435586aa27d22a2c5450e450bd624f82f486ab1b0c62742c18b120b044d883551581243e77f86591cce21fa150c0d305424842448c38d24220f3a232d3b70b6e11942a844c98bb21322379c90f1f0918b67ce908e89930994316808f18d111760ca855f099211742ab463381ae3a3a316c68504ca18cc31680c91121088611086f28653034c060832892434d2c73848918bae31a4934868c88af115ca074221844239cc2b78e568de7088474542e992420ba4448856f1cb518365c385711709174e37985d30c19279e4f38f73087a28c40008df7034642526fbd09d087a427a6fac031083537ce20794b6933f4b647de4741933e1d026f5c56708f9002e005863a98d318ec31e809104c9235663488d51f9a0a0c8bb4c69a33231a48b44dcf85ae34426d4cba717123f045dc4d93a75a4cf2688c0e505060c4e189936b00ed32e68f1910306a24692655c3dd1c7529de71d83e48f2b373c3ca8a771bd53116ad59574984700ec01c8000933f37dc4cf4b8b81c607e2559c6530c1529ce40b87f6933f37d4700485990b21a5a3ddc40f241a37e23ccd755195657d23b7d12b2c251d066f98dfc8e73490c7e1433baa0e174c19d44f18af232c21f9c06707e613c439c4455850a417a1a6c455069a11543cc90390e822e2c3b786d10f76149c5598d1d072e321a3ddcd11072e5ab23ccc4550e0221a441d8827207237c42e495b92aea102411e820d0e8342cc883459794e6048c61144558b2e1154b9c40958ab2025237dc04b05a1165e2cb84551575165e2cb845511c5165e22a86d70b2e36fc37d820929d6077408e86fd066221a443787bb0e7e27141a346fb88aa165c6df8741255e36146d486d70df621a4437873f01524e443568db1104e27142ef474188aa1b5c6c987991b520824a75811d02661bf43a08d848f33115436b86fb01521e646c286d70df621c44108133291253aa2cbc4a708aa31149578d85133e1b5c6d486fb10d2209c05493911b621ab425a8d9d0b2e5104680959d1979311622a8d93094e115436b8da90df602a439787991b09070e25a92a9269204740e1445588aa25e2559c5630c9a48948518c4489ab192426a8a3b811e022c16744d58c921bbc3ea8fef0696340486880d888d3012c7e94455956611a426a845514762abc22a86d707360e5c5448f8d128928ee36b8e6308120e5ca25906c88ab1b5c1cb876f094e4abc22a8cb919c628ec66b476f8dfa1dbc4344e638a4612ec30344d589aa25e23d4c5c92896425caba4455898607fc22a87a889ab1354559c4a71be128261cf8ab289ab282423484d50dae42b45578f8d1359282623484d50a4612ec2b384e508121b5ca2590ac89ab1b5c95784a709aa1bf4434876f1b4a366451d8d808edf20ec84d44d58b2e4764a208d01197a08f436b86fd10d2209c3dd87f9107655d464990350ede1352501c5cf0cb2415a44aca090a2918ae1cf8c8e8b2746e4680904d01b113563258999146e1354954823d09621ab46cc85971faa07fc2c984471a02398c3154333a91a) (ReplayFast.packedGroup 6 0xd344bc84a7094612ac09280210255049609293fa825712ac253856b0d364f4435b812b03f6092a092c1250d76340a095c56b02550bd60c88392851b0bd431c41bf82ea05bca7541318c8a15ac86b828c825702940988191025606fa1d6c6bb06870edc2e581212cde3db439243338b321a04ae041c18172081c0e04241835a1e0a0e0c0b9048207044bc432f875a2f9a0e0c0a90ad6070418e948f0712569a120c73b0172090400a42ab848e0772120c24112f104c64b79515053e00d2052c13101490a3622c81fe84971914a8a86390e863142120c0b9040e191494789f504820ecc1da8fba848315ac50086bb09ae0e3c190818d0c8a4a3c4fa8269227a38f211fcfef1eb906b60199104820708e42e640eb81d630da05cc0b9069a040c5328227014e143c77e40a78c8a0a6415f80a70142115c0458da11b464844681867f08a618f2081c0b9069a040c11f81ac81db0a6421082bf08ae022c0538da11b4618cc076423fa5be1b5c37e886f0e7e299457e829908ae085c911869507460bfca4c838b0721085e532864f0caa093c77e41ad835a0e7c05c8397152906b605c81a998e20e6c53d410381720d3437c810302ab09ac30b411f85322242081c0b914c903ae14f8da2819b15b463640b9819a404405c40cd81721b34081861d11fe03343b39679120e0e7407586d50dae2f82075c0cd020602e41ce88ff0ece1b3430e9679120e172437e944b245a21a4204839f068621740758a6b097229b2066c0cd01721b34081861d11fe1d9cb3c8185120e5ab437e944b10d2102440680eb1cfa18249a68f9c81d70edc6668fe9145d033605c85670d9a495407580b90d9a040c30e8f891fbe0334b3c815513e20bf461f88cd289503ae47f87668173040c08f80eb0172172454c86d7273a40c205cc2a30b9206a436b83310dfa48b4a25886910ce092c120840d107621743e2948d096a12dc47a873306661e9c3f88449017212141468626835317241cf81a9111503ae08f864d05560edc10b8103047e1b5c07586fd035a21bc65f88af0ca2193cb898cba81d71b5c075823d2a6506b632683b70b921bf4916886910de08f43fc880d158a0ebc231832f0c9e1c94a1d87290d821ad42b692770e1e4ce40c2855d035a54c4a6f8cc4865f1bf4434883b10de0edcb4885c9115e189c41c828b06360c5450988b51cbe0cbc63c8cce88c733a4457864f0ca21c943768ce4875f1bf4437873f150e2a3c45786410ca22a2a11fc64d076e1724380886f111608f45628c83115e193c32890a10e49047e1558103023e29a42e48a630dae0cc41cf839d18f229acb4a96250b2a12d4536411f94d2040c10b84631f7a1b5c15583b70b92187491686fd28960124434886f1cb6103441387f9107620dc39f811f182e39cc349411f874223f447c83b70f962c941d794911c8e08fc12f94df034a218c08f8c4f0665118e0818a7b14c2336452342ab8206118c47f81031986411c7c68cb0842f12fc1db80cd2d22085c25f86b3019a0aac08185c9073a0e7c380922b205228c443483430dae217225fc2ab0206118e47f839f1556172436b911724590aae08188ff2146118c66183b7055632fc37e886f14d21934162957d115d118e47f81032146118a10bc2c52cde1f3c2c8858f042d0aae1db969108861ad4b3782ab0e49118e7c684f08353091c524410383521934a1481a908c612fc47f8103230a13541cf8b0315ba2a9458c86d70e0221a443788670ff21cfc3208b130b8e52e487884b515da117c57b4641876e40cc376856d0e4a4ce432781f11145135647f9185076e1f2c38088690ff20e7c58995af21e208f426a8aec8207193447f8563058a1c3c08186bb0dae1bf41cf8869163a2034b3780cd0d6649dc2b68af714625d5a25fc4bf11fe14ec36b86fd10d20e7c57195b315a514ee1cf8aaa88c706a423181dc897f0edc5e6446392f223fcab48463208e330c37e88690ff21094670971d196106a60d484bf27dd06a647f897b03521d9c9f7839d0c8a0e7c53487010f3621a420487f9101a190485984b5255214ec8788447134e29c20d4ca7912f623fc0ee87a314c22f645e387010f3621a420487f9101a19045e592a9035254c4b7087d48f4723fc4bd81dd0ece1914380886910de203439f83a1182e29a4a6984090c822a1425a853b088e269ca4895af055e1a5a320c3b72d2215743d186411b8e03442cc80ef0d761ad409080d894f323fc6198f810ece0edcb488a7917393e061ce8c3391fe07747f3876714f3158c9e186b50d7649dc090966f03d2041a4bdc8ff094e25ec7c088ff1d1e29e24bdc1dd1d1e1d9a081c1031ac523fe95f886911fe25ec4139575047a2b1e4bc8ac5aad2211c42282930142128c23a93d10b9a1aeca47893f071d23fe47f81dd073e25e447f92bf10d23e248308adc92f725ec95f886f0e7e2b149dd8c16958b23fc9f740078c9e001a47fd0bd11fe1cec3229429257e219c91088690ff21b44619839f158a2b1c7d885710c9e427438c4c33a57e21a43fc90c9268a30cc652840f196d432665195b319692b1e56c971d158d2b1656295b315ad42f64bc897b9f1225ea212c459016a17ac36184249f3b3e741cf90b3a87a3e72856c29929322afca8285cc91ff034435c86b705be52ec32788fe929b53844a6882481370e6c04d50a3ad5a))) (q (ReplayFast.packedGroup 6 0xb6c07a8fd300c203bc835803901f244d406280c10a0253ec21984cb24ca3e2c2f383eb0a6a468438884852c8e112488e87f30fea142c424875d12c21994183942c817b03ec8c982db01ea3f4c03080ef20d600e404180f9226a036c24581cf0ec2208c3aa878920be02f485581ab1b860c140fa40bd81f244d40e780ef20d6020c07a8fd30916036c07d919305b6468c02e919d00c240543a587832b4226bc05e8f2500b2056487688d709de13fc28388df24ce03f43e3803491af48d43e3d45105464b5a3c1c84d1fa5142e3a487550e8e03ec8c980f51fa60184077906b0072020c07c913501b6142c171919b01320aa42fcc3892321142e07d80ef20d603e489a87c70e921d5406280c1018602f47928489090a467c8d083ff0a9a041c51e8c67123249c4855850b0bf2043c3c147c78e921d548c98e0b22cd01768d187c7233e122407d919305b603d47e9806101de41ac04180f9226a036c02e88d70ec21d544d788af807222bc96b89b3854602624d7c0831fa600e441f905e91af03e489a81cf039a07240e591a52336447487685b729fa0f147c5405d81f244d402e81cf039646942e9c50521d901763e3919f091203ec8c982db0c9e03d47e9806101de41ac01c808301b61d843aa905f01ea03bc83580f9226a03ec05e883f00ba22bc01885d30a52185a457c51f147a42aa3e3c0fb23260b6c07a8fd301de41ac01c808301f244d406d80c5017a3c941fb8a2124e213bc8d18fb50a1213fc8d290ed0916073c82f88df107e03f493388ae8bd711848d041118b92044228dc19518811266098801488af07b4aa6419d9a0a005c3e34197832e03640ce8c6a8717526414c8e410bd630a422b86c10722541424c8b2d0a360e2a005c64729320a64362800a90871b742b88c2c83670054a4781b31f9d1fa607192f08cdb0e7c58744538aea581c432440b8eb20e746e1431187de0c44b39809687cf12447bd43219f420da47e943198a6a168214ec07d0029082e8c191cd0562421203ed15d29de0a741d888d700fa082c18c8321127e572a18cc6ff07cd082e105807d0762116c205420ba9de01f446b829d067230948ae83b1031a114c71e820b01b101f61d8835d29de0a7c19c88d70fa61fa41d8807d29de0ce446b8643053a30948ae83b10c7219b442181990632426c06c47b98f72277a46bd4ef053a437c1bd83b111ad1ee63dc89db29462f5a46bc3e3064e0844ae548438762102e1bd840a8f732ecc4ed8c588dab36ac6d641ef83de341229bc53712f237fa334c7070dce185229bc6cb1bda32b41cf850d159d0df6375837d0daa4b02262c37d09890a9e6508dd1054e15e46ed8dd30b8e14dc6ea8b7b048e177c41288171406347c19c86808a6f1ee429b8dd7135e26cc117c64305320c744238f7f045e0cfc8564537a7ba0a9e6e882a70d9632841cf850d15850a9e1538b111bad0a9e2bc8ddb1ba20a9c32786691baa183c6ec86d1158a488c37e83a310d220ecbad828b29d90a9e29b82a7049e302a357c6af108514de5bd8dd5194214dc6e885790b92091c6ed90790c1e37623dcc3971ad114de46b8dd71baa328458e8d1f066237442bc85c9048e47546ed839f104a20ac32986dd158648843dc8715188a12c429b856d2956373258ecd6919423e7c6ed86531ba2091cae988309623376434889789607310c1828b9e81e303c40284aed873e2b42571cc2300f12b7616b827f20911a2e820868a80870874021827f21a92b4e8638b711926090c5fe4ac583820d32312c6251aed2a367ff90030a723eaa490c921151a3942560c3b7065e2f322d5cc050b552a96a6386c501692a1e35d8392841304cc104944e94f317f4a9a40e181c227a2214c7730fb613dc2438429075529b63c0926692432a344904a6b83c2078c7644a63a35e09fc8c5499b93362cbc5b68309172d266e4cd90f91b2929867f591c1087a46fa06bc0d726f9291e34f8dc48f4f2ed43d38b8c946324ac3cf82c893eb006c6fa42a18542067495049f185da4a924cdc30b186925ee375870692df01840338ffc929b122c24491f2849b09346e24907a9f254d4391468d89261a3247fd19f090e46923a0c5a10d0a1d043ca91fa91f3157451948f58aea17ba470c6cb22a517be36d8eff10e617ba466c13b2e0122be02e8034914715d4448c5af29ae482a431d0e5110920e647b85711bbd20de5888cf70246389a205cfdd0dea102a312c247048a2f12088c61f022218923eac65310611e9e5cc873317751e8e12387ba8ed721443b585b28f374a745e84767884e0f7e1ef8df88e87077412387428ec73e3c8718245179518363068b8c8e8707741248b3683271bac365819306dd1a0632c894d29ea20c209bc569026e313473244ed881e1a02097c6df2b7653742f74025804a04bc20c813709d91cce25990768dab0ce41d891390ec5029610380a487870f0c43246b38672182481c46818db2109c2ba8eb48cd709243dd4641896615d4962424b8de2092a304c339078a5262134c649158209a414e8c510c710b7ea5d82df016623847c581e9002d172e32294bb08b20a32287d5b903b913564d590fe852b0a54b6743cd879a3eea25fcf991eed12de35d823a88c700644d8440d8cd609bc39181ef1f750ebe1e68fc684970f144ad41fb811e266a095c0a90d4e2f9a092c0b90382) (q (ReplayFast.packedGroup 6 0x11848ce8047036e468a022c461234605cc02292652b41011601c91a308c242ac022911d034e05cc7e9919d008e0592022c083234600e4855815d21da03fc03f91a503b21bfc1699265233e23fc27b80450fbd074e1d584f70efa1f949fb40e188da11ac070404581ba011207ec0392156077c0f280fd226907468798078837719a430d409780c600e4855804100ba025cb2381d305a63dec8cd41b78a0246940c490cd0ee906d6a7d849b0586168a028c05d00a1062601c90ab09de142489d90ec824f00e4855805d21da072c08084ef147a1d6c3a987d71b6e216c085c9ff233d040601c90ab01fe06ac0208d470eea49b43b6840b024d026601c90ab088e118423381a3233a41ac3ab87590eaa020c06f93030f1e026488e81b502c2499487684ef1a8d026601c90ab020207440c49669021602620dac039215606d40f4854d099613bc2828d4721d906d68cf8067007242ac02e91a511fe073c0608761143a0b4c87681e51c65068e01c90ab08ce05a651e906a818313dc02dc099234501160b98fd28073468c060805b036a0174008816d1fa605a4835803901ba020c03080c10b5a3c942e085bd0b6e123c89a91a5039e06dc8d0848307de068c88e808d03ee2e2c02287f10fea1d2c3ae81bb0ed101161e891a1008a3c94224853505fa079c8cd83d523261a9419441f781ba00e40d1911d011a073c030805d1e4a1e343c587890e961d54aa081bb92c22564169830101b20a448c941a383460c420dbc0c10022149c932405ba33a016c2709370836b004479284da82d3017400880451e4a136cb004141a0464692060d19f002205b42e085b7226a4694060919d09c2056429890ed09ee0902060c0110b8244d42db91a502da3f4c071919f087a00fc03c80c10e8d0116022906b00223c947be91a2808b01148ce80111e4a468c23893b681b7469c16d9192808b011406e80df02823f4a022c0112346036c8768045033e16b42e0913527da07da0b2c84d01ba504206dc159234501ae24f80d88023468c12980db234605b47e980e30552467401f801100d625c4294815921da072c91a919f2b4201e4153874709ee1dfc3eb91a50af255348ed81e90a6a44744c3885b03464684086c46720d5036e0f88011234601740b68fd301c6043488e81650376036c3a387d72be6493c2578467234a123c8d08c47233d036e154919d234605b47e9803f1e4a036c03c4165821a0aa48ce91a302da3f4c01f819f002241acab680970eae1d2c42695a10562183c48c856b08f90436154919d234605b47e9803f033e3c940db81b520d6025c3ab874b109a036e9e882b08023468c154919d00d63c94299816909de05b40ac91351fa643b4071803f0c36036c03c80110e8e1dcc918810b06924474086819f036e06d4352906b23260594430410d8172336a06dc61b234601ac0b4913502b243b40e5816d0a660aa479295a1091e140434d86a701b646948d39193021a122c16d93fb1fa6038c7bb8053135e41aa008c03f01c613bc03c87470e921dcc3ec885700221052158c2a900ba48fcad042a988e211bc070425382d244d2120c47320d611848d0848107e2090421785e70c2d09067e980dd0072016c3ee8755012e067c0d18ebf2239087e239906a83930ac4725406ba34613848ce816d1fa600fc267805d02b205a429190ed226a072c071806b2b42123c91a926514f212bc8d091a70d4e02240d68485232620fc16d905e80d7038c01f80790e8e1d243b987d900d6104c8cf83eb0022123c21984ef0a12215c876416585460ac412891668283059489a4129aace090207ec57722390386792870e81b7141c27f82f8818b1d2c42640bd839602660b090ec80bb036c79280fb01de03e407a919320d644d47e980830072018402e91a70132053c03c896122ce03f44f180bd233e568445782530eaa464423082d5234212043b040bd80ba469c07d80f51fa603bc835809912c21a6c4f18a790bfa14a430c409980ba469c07a80f9226a03bc83580fb2326036c06280c30e8e1d243a587d70eaa02f407e8129215602648d280e10d3617f450889190d120fac8d0861d0906112a070cfd300c200e404195a111fe016c17180e1233646440a0916703924e920a0c9b326ad02667e980390282568402d8e0b0132459c15182a926ae46420a0c2b3234503f607e91a2817b468c02e91a701f244d4077906b01f6464c07e8129215602f410f91a102824694159c50114f1087e07d919301de41ac07c913500ba469c07e81292156140c05e414181f244d402e91a701fa036c07d919301de41ac07a8fd30e9a1e3c3a38061015a0b6416a919b232205040fa81c983460e2488e414181f6464c07c83d7226904a63a487550566370a07ec1cf039a072c8d2919b21da141424e40bda33e1d343c787470ee601748d380f51fa6018407c913501de41ac07d919301b602f424088ff234216dc0e484ef0a0a43b40858141223a03f44c081290e42067c9c9919a839316dc24e821f233644741ea9416817b1d1c3ed808305c6466c05e84ef093a4694060c42902b243b205ed3f709ea17ac8ce405d81ea3f4c077906b0072036c02e80c12b4201e4060919f091202f48d280fb23260b6c07a8fd300c203bc835808301f244d406d87470a16208c0e4911c8183468c05e91a50b6e01748ce80fb2326) (ReplayFast.packedGroup 6 0x7fc6ba86b50d761b3404780910d221e4c02984a7094612ac0558fbb09fa34dc00b803705a60484aa680a104320f447f881751d6e3cb46888f3a81431adc3658617224614449ca4091812219242ae870f0d7207fc8ec8425205a57cc05082931f75028635386bb23b21924166838d0142128c1e085cd069a402a09fc36b0619024604886490aba1534228870f0d7630141c78393024f12ac68240918aba024421290070aba192438d4111832a157c7e788c90d761e1c4af8c011a05043632981108217093c0ee41019dbe093a07ec8632b0d038614983b30721037603e81dc81b70e6c54740c58b920e1a060c07d038102f695284ab0946317205bc3cb079a576a058c12315fd02be35180e8815b2a9c32a8aa2813335946ae86511ac5025eaad9249003601349d6817c8117028c166407f9f1254aa03cccb700f21b2ca218c1d073e454c56c40799c32387c03c81c100fd01e603c807f97b635fa03cce1f2886307486f9443183a386c03c83b122ba32dc1cf8ad90366444470c8ac90b9241e471040799c36387403c96571c4101e6a218c1d139e3e7c1dd8f750de232dc1cf8ad90672048481d868b1a9d019e2af851a80bb2d1c1228bc880b7162410282fb0e4d014685290b9050a3e42022d03d278900e60338fd300b6014489a80452342022401c90ab00ba01e4277807f234a120c8d18509091e170487684af01fe076405e86a70fbe03948c9407f80f2019c02d80390a2214040bf407980b601e4219840108720aa40289135007201748d185c1095e233c04c4079891e016e028913500b605748d1405b80b6019e028807f2269016e03c805b007242ac7e9803b21da03fc02291a1233e0fc4240806700a244d404491a30316469c04591a503b20eac9e987750efa086c3f787e5089610bc30e959f0cb61f7c07280dd232641ac15c967e8117014489a8f252c6e494203cc05b1fa643b402291a1233e1204028913509de13dc8d291a303c616e403c842724a2496caa686910a6a1c440c580bd10b6469c12d87f280f3467c0289135008a468492d853508e6216c83580c50fe1016e01c90ab1fa643b407f80452342467c2408051226a4674ad081d300b6469427781e3234616e42bc954c80b7011c9fb87e10fca49b43a880af143901468d1805b00a2073c02291a1007242ac045807920d6037c51e875b0eae1d4c2b79303015a351c086408b808a4684045919d007242ac0288483012e41ac03ccf2500f1025e1f78a3d2ce6112203cc4772745016e02e805b09de01e47e9810b0182014203cc07100b613bc0458f2500f2568424784390bfa18048d3836305ce0b848cd8385232101e6045807100b613bc1698039233a01440f8805d00f2467c2479235005a036404b817880f300e48558047016201e43a382d3008a468424190250852179c87680b72326036c34f85790d19036e8d38657017a14da04bc0452342079440580fc80b702c401c90ab0116467402380452342025c876805b1fa6036c070919f2b420742070c2d300ba123c2849235087200b4a0a919b0bfa0b9c8d340db83e200e40c1405b812e016a05bc05d05b20b5416d919b2322469c04793bc812f00e48558d47016e3f4c0808096816f49b43a693030f1a02c416980392156022c8ce804700a2073c02e807100f227b4ad0848f017a12bc2d680b703f102f6353869b01b5022e0f8803901164b540bc408b811601148d080510906073c0448f2525aa3f4c03080bd223a07948d180e10a6a45cc09387e90b5a14f2070c0e1233e4b5405e911d027e01148d092d51fa6038c03080510906073c04487610fde216a09fc1e5024f023402e82d301b2124c8d382e705c217e48cd40e18a12288205ecfd301c600e48558061011601148d080510906073c0448539181e06843c2877f01761e2416981f5016f0f44181936f2325022e01c90ab0356087a028d1a300a2469402291a101c2467c2408067011200e4855805d092216dc257808b2b4202f4353869b2326469c07382db0ec21d5451e8097809641aa045d1a5092216dc02e84af08de3c949e84051a34a00e4855808b00a23f4c01d80e300f21d243aa847302d10146028808b8116037c071846920d5022e2488045234203848cf848107e202dc8ce85b702ca1e2c3ba8749007242ac02380670112017403c8fd3017a1d84169816121da03fc09f8097011603641f381e9233644741d29324812f017405b8491007242ac8ce8047008a4684070919f09020fc42db81650e9201e47e9816121da12bc324906b08fa06ac093856b114e025a0b2c7ef008a468422485350af2168205bc0e1233e01148d08039215613bc28284f5016e43b20a0cf830b41038602e80390a02126c2db84af086653ec0da855d0f3a02663078532808b468c022818902810116070906b008a44d401c90ab035611848ce8047234602640b28fd28313011489a91a324ca06243ba87550345043603090ed02c23f4a05bd26f1a8d0116022810c80ff05cc8d14045a34605cc02284ef0126020c8d18039215601747e980dd00fe069c88e80b7092a0ffc2808509127e469487682d301fe07643ef848b1422469a05bcfd309de11848ce91a3007242ac8cf95a115c61d1c3ed877327ee02dc47f8a1d0ba501fe7e980dd007242ac230919d008e01fc0b2d5a102c901fe02280392156))))) (q (q (q (ReplayFast.packedGroup 6 0x153a137cb5314b62d4c137853d0d962ec45de8397024a5b745bb42d9a99a126216acf93146100962b4802485731af415c41098212364a167c07d2c690b0e4bc8d06858300f422a42bd811e25520fec20f03f90ae635b860285671744264423380fa08ca158d58f055109be39a826f16a50aa62988db90b861bcc91e8f97003607b40a94291842a158434c8f71247a1bca137ca5b04de0a445de4293870214c433042918d960e748a98b3884df296c1078bb12b960702133c2490d9618c412dc50d048109265bf895716862cac2bc82411702070436892bf10d2209c41d839f149a1ea403e8b7c84832fcc65382411bde096c4dc424184ce484c6b7831d0c9623dc95f88c3204e372412486bb04de09046f3933707660ed419a426f90ce488447b92c7274e0e8c4af8dde84d30c744228847009631a2120c24111ed099e65389b912f237bc12dc6cb0493329c1ce9153182109062ba82a70ada3f5441c421b873e074a10cc25f043d074e0228ceb023609040e9811b0016408467440458236002c6748b4b043233b4652821b19ca1b647e5804519c5087e0a182370071086e005860f19d1086608d8fcb001633a408d89470c1e33945a58ca5098a31ec67186e1008b09f410c400b8236086c0ee800b19ca092426e8ced043e31ec36e811b03a6086c0ee800b19ca092440c85d1008a220c1278299016a193c38b871507460e442a482539f9623ba005cce304a6046c0e9821b03ba20644a3800b0dca0a64b3783b7158230a40dc83908017179c022888303a6086c0ee86470d22046c67686552a760e8c14c949900160cfc18a8f7e84a7046c675821f038101160228249823633ac10f82418382338a10fc21b03ba046c86f81d2808b1cfc022821b03ba15cc10f8ce5043607742e881d31032093c05a864f08d61a5417f8be6843f1a44676821b03ba046c0e989470bce19541c583a319c619e442f404599c6074c10d81dd20b201e447c8819105601142078ca4808b074c323811b128e1794b09823d19ca01bc33b89a7008a11ac87b421b8236086c10f8ce30436074c08d89470c9a410c7578cec843f0df4675421b99c6046c0e08ceb0436087c365962903a5087e66380790e66329210dc11b03823f2c67541f7878239ea0fad6f7272e079684f81dc83871fe440681c28237074c64881e503ea07dc6748ce30236339464881d322121c04437873f044e07744e2922a840b21549cb41f799da32440fa8ce903a607dc0ee9109021a338a0fbc11b19ca07dc33d81f51922074c88480a9053246f49d541f78236339412781d283eb074c08d8ce504d6077465281f519d607dc03c86ab19c507d608d860f19c9046e0fa8ceb02360494671411b83a6086c674864b0bce07d408d8ceb0e7a21a441d8ced1922087c0ee82052446193c0e9894706720a6471b94c719c61b0c35b86bd2b5e08f416791090322028c133421f8b9e196431392230516455a10dc5e703ea046c675873d10ce4884434883b19da432c10283392cce077210cc079081e1d9c663420583a607e61d18e7a83eb324488488e103a5046e6528ce303ea046c67481d304fa1dec03c840f19aa12d44a386e522c607e4a7881dc83f309bc18b840c83eb33ac36986fd10d2209c08d8ce903a6192c4a388a90152338c35382d1024a08f40fa41f79922074c397910883eb0f2c3789575081a077208dcca51922074c67181f503ba046cadd901100f1046e0fa81dd104e214408d41f583a6029c11e94e1105621bc96481e599d6238488641df8dca1aca0e9c1d303ea18520e9c1df0c8607dc0e9869b0c71074e0f28ceb19c623a465286bd03a62fea0fbcbfb03ea0794675891904a223a46528ce507023f2c8be8427198d07d65fd81e519d61b9c67188e9194a074e7e58fe303a5079673e8ce317f60a740e041df802a39f20e9ccc70f7601e20e8c3c5254906de44d8bbe836b0c1c1848b788367048c03c41a78e0a3fb20d1c25f034300e404ac79f20dd01ee32a952680b715642c4805b141a1a0c1919573012a01ec2aa4095812a1ae4459409580b628343418589064655cc46e807b83ce041a02dc2c100f602542ac84a70942016c35f86b508c9016e02d8689040901ee0d081a3034e0684ab9867300f5068e15e85890ab2068c10241a783420af42c485590e4e068e35f90070aa106862c482dd2ae61cac2c4950f0c21066e329845283330064877418b8e3e5374b09418992564b6c16541838e4e0d94364417f8672161a0b4cfe5236e0a148b54165984e4602048d1cd23060a1480240198122094400c40ab9dfe21cc2f840a193b22cfc593824916c1014ebbb8bb518b6090c67b401980a619242ae801880a7157432494c100a612ac25180ab0141049e48a88e903e62b4a055c5cd0719028602980ab0c9202440508a6482431c3c35d838c815719242ae845906aa10b431e81990cde3eea00cc0192ade26c2050c195150e34aa029c55d0c92014c22c80a10e1e401c22886bb180a049c1c740a18a9a401a029c6490aba1c3c04780910c921a442ae86b90d9a1b2c35d86b50d6e35d4a3185510712014c23e84a7094612ac7dd84fd1a6e09a400b82d30242553430b80a1224600dc9b840a18d6e1ad435d86cb0c2e4b54891942f0a020de475b8f2d1e763c7c3dc834d07a23442029c6b928c60e240cd855d0aa2) (ReplayFast.packedGroup 6 0x129c0a1831d0c9606240c5883f035a01fa0c5cb5d16ce06045af417daab6325c9609253015a02bc00885c708121b2c12880a10bc2209491080950d4e20fc1f483e316ba2d9c1d193350d4249145af40af80be10241ce83310022171c06887070d9e1b0435f92532ab60e7c86d9613104a20bc91087c50f8628dc11e8247015e0e8c1ab817d03165ddc88b856b22c5062e5908e590cc202fa0bec3a300221c1c36786bd0d82325c929955b0e2e1c6432c84f302fa24345978109172905f6aad92c1286a32aa057c0d104de0f8c0a180af0ad62912068cc9727b90046068839d00221c1c3678c9702fa2e9c9298bb9166a556c5c9818104de15d447692c116c61af43608109176e2b940c594f5122106062ba960d028607c41d192b0802305f406887070d9e1af43608c9724a6556c960801112fa34f46ae8d511a962fa42ba824702123564aba9779104a356c9109487028500460be80d100be1c1c35e86c1192e494c0c08247146e1efc4159575002228546258e87021308bc55f8e3727965262008c0d10302091c02f8a370f7e20acaba87c10ffe0a3c43f80110e0e1b0435f8c9724a60684a6f810918c63a647158e2d09d228bc2cd410981a20604123805f051e21fc51b87c10ffe1efc41595750342537c008817d192e1c1c99a8865074606cc1288c21021205920d9c0d1048e55d43838c970366404471441b38d8252620d0c17d01a21c1c3608c9724a6556c72b8c311ca620640d092b50442157c07841a1874652620c0c01102fa017c3838c9724a6556c7408e4f1d2a15d48fb9261145e53947114109945e4982008c01102fa034464b839f073a3f6c2b98a70802305f464b92532ab64b043658095015a40440d08a3311f2454c326847902121684110921903023e64168801107ba06bc5b141a182fa017c64b92532ab623e40d040118022460414090028343168411090c283172ee41378ab3176d05f60688707192e19841cf839d058a29c2068c17d01a2325c65d87070d7e4b04aad829082fb01140be9253192e33fc2ba80d119761c1c3678567146652442b9975303ba30b467d417d992e556c66540d1992e556c665805f192e494c67f809729ca011204bc215192e0db41f4405f992e185404b8c97070a034465d895100be2d3c6548cef081e49fc3fe882b2b262f44b06814322c60c5c0f082111f6d03461c28097023a325caad80d102fa062c2b18215055105f69298c97012e0e1408e80d1034216b40be41a1962e048c715418b83662c020bec11d01a2017c04b87070d7a1afc64b92532ab615d40be818b024612cc58a83790ca62c4c2e596c28317325c04b8385023a034456d417d8aea494c00c96c281a35d4c193405f812e1c1c08e86bf192e556c66580d11c0e017c078c39f15d50346aad8c97012e332c09180f315d502b6a1a80f107d1025e08e83ab01a2025c05692c1192e025401c825f073e2d12068cc97258202540798097015a1c1c08e86bf0072097c9ed8a4e812f03440918097015a494c05580f314bd034604b9253015a2d5c055c25f192e4b040d040978156047496082152032025c1f240ab815a1c1c35e86bf192e494caad92c10d9605f41a88045168e097c1c382a71992103c06880ab03ba190c0c583951819062e8d982df0b41034666496a50316196406881dc870f05f41a8955b199e011438386bf24a622442b696a511f22f241d094ab15050d46091817d015a556c1a880f315d10d4664b955b25820ac40798a508563097c12380391f2645fa079d55b258203ca0bec17d015a12cc1588267113a0902158c17d024602b4259955b25820ac41a880f3840e5d2453b809787d203cc04b435195fe227452a42b18aea43943208885100e4cd440e858082fb01142ba84b3015a1c1c08e86cf192e4b040be88bf09f60e8c403881d28f216c20bec13b02fa07c495883a306a20ac48d143798aea21943b8888502762084a71817c85631e7c1f140adaab64b041c6839306f20e941c383bb02462a6c55380ad11462a7a056c38d07264b041c383790776048caad8a9b0966325c056811d042a563409d82b10ab21dc42be8a9c87770e1c1c2837925822a621c3c393070d0e961c283790726047464b92c11a5e048c1938aa2870b1c1c35f811d27b50de6383811d0d7e4f6c960811d071a0e4c641955b070a0de4a7e92c1192e31fcaad8c771146074c10a901900960f6a1c9c707023a1b3c64b955b25820e9463b8c7f167e31cc63e842707560e4c63a43a5823a0e941d5c7070d7e4f6a1d2d2c1074a5d4c54c43a58e0e1b3c64b955b2582048cba98a4915462a6c1b58a97084e0e4e20783de871b1c1c08e86bf24a64b04643838d27b634d4091975315550e3692992c1190e14ec1c3c11d064f556c9609749040e38ec1f4817d05da03cca7e8ee3064d0e1664b92532ab64b0463a8c7714f6321c63f84b30cc201142ba975319061954466877086f3047464b92532ab64b041cf8c7518ee321c63f817d2b1a07c402285750b622074403864118e50dae63e81231541090e1218c2e86c71bc4b1e83c52c7243640f4904d0e490d56142917c85df0bbc4f8432988f24f42191d0930ff90c564e18f7286230e740e9430daaea0772181d4491fed0c063028f9285fb00bc014841713e90be6ad995b085c73e6cacd970e85c306b421b42dd8ace)) (q (ReplayFast.packedGroup 6 0x28fc4798a29048e020c3ea8a3881070a6c35d9498802f00242b28081073a0ad449194a1075a08ea004c167002e00240418089010a14fc5034083802e059c0048a070ada15bc2b889f32d2a290a004c08107020ad40ca894318c2002c29789c91f9627841c086cb0106021c50585a10aea4394442933507460df491783e307ca3fa44ba88b102ba32e40918009216d0656005852f056a3f2c36581fd032a0e7c91788ac832b02041c08fcb001614bc0ca8c61101a206c04281ff13ba18ecb7a41ff89723f2c005852f032a203c3fd839f0d9607fc12d88a483ff39dc29e88b683fb065440787fb127a24cc49c84b91cee252a0cac085011251b490a89c682cf005c50d89f9010230ac50f81671f9627920b3c00b010a02242a1880f0ff614bc4da80791bf2283a00bc017056a1d9200bc1fd14720784463855f002e290c0428089002a065488780e10e8a260c36e8167147e3f3c80986bb1e0a301424b8be282cf065452180850112020c04386910ca641741d180a902ce0e441bb905283fb258c0f088c7010211740ca839d12460a6462994c70fa201546d041e392c6063e1ce8922802f2f4c1db854b08be0784463819503fe2324a55818f07221c9400b81fd0c6a345a0f0c39f12c506ce4c889a900b6265209bd721026e48520adc4a50c3504de0c28447154902fe1518125026e0a740ad80bf12a504de05f815b211102fe09b80bf0742030495f8869104e0e741518218826f02fc0e082a3053902fe0f081b3255e056c0d980210546005405f839d11de21ec1d18137071e0ce40924137854606cc1ce81d302b6008400a95a9017f12f422e8195017e04dc6d041b3836604940ad83a10546078c1ce8a93257e21a4413807d0433245418641e3824a0a8c14e81b3824a0e640ad839d03a60e841518a7d193a322c95f8df102620ce426a415b873a0c440d982a31be21c04438882110de1cfc37c81250de225cc1e282c30d26056c2d741e1854629920d9c7010df207041ce81b305863e7c327886910de209c41d873f2e1e1a540f0900f03c656bc5a741e383823e7c327839d0df206cc161886f0e7e0abc34a41e183ba2f7c18641b383820e747cf864f06b607742e48701111621a441d946883430e6c44c418b8dba2aca0c4c877059506063779695076e16542cf859d2d221f3c68c8e5f042257f20bed35b05a10536805812f81722ada084cfc30069025e6128097006903460688339021211ec21886f709761b3493395671f3238bc3e441099f5a11ec24d86cd2bda10d2068c523029a12ec3268e6327b6106451d83390dee12ec270851924f20fdc4de84bb0d9a034419d40f3902232f424686a713a503460178029006221b44fa40af852a0052056cedd0e1d01ae0f1806a815708a45d04097845a08ac982927a812b24ac3cf82ca80ff030c9ae405f8dbe1b8c5b1400b8702002a02bc41b00ae095a02ec05f00ba332202fc2470485004619886e10f8a205ca5c83590be612c409d841c80174b04aad8c970022017c00580ab18ed002e005805f00221c1c35e86c1192e494c03f8b57012e03cc02280ad205501fe03f800b00be004438386bd0d82325c929955b2582025c07980450aea02b41288095015e034412f8f8481a346cc8b494f911ca1892057cc7d0482097c21391af29f246ca056c575063a192c8ec810903ba23d4487824080ff002c02f8011192e494c9608cb1190e33dc213825f0bae087c5ec400b80fe017c00892532ab64b040be8c77190e19546398b3f1146002c056920b0bde220444181dd100e1cfcb07970f18ea423c5e040ad80be556c9608c7724a6321c02f8575012e002a055c1a3168d01fe02f8011192e4b040578c8280bf004464b92c101a202ac057809700fe034496080ab1a66556c6a092531aca017ca728d4c80ff01fc38386bf0c0d02ae0088c9724a6556c9608097015a09040978189030208640554181976a2e440d08ba4825f02b438380f30d7a1b0464b92532b0a04245e740ab84a20044960812f01560282097c0ad012e004464b92532ab64b0405582411a76355c0c58d48815b1c1c35f809701e6004402f86cf0d7a1b0464b92532ab64b040569585021209440978181073a091c92982b117ba2f845f8818b884e15d48c594f9231906060c08f9b05622f920c0c247105e1f0c51b8314825f062c74d8331073a0884133812f0b8e060440482df166104be2e38b991756202416f8ba2815b1c1c35f807f0022017c3608c9724a6556c96080ad036604bc30387a6825f06cc9609253192e1c1c360805f0022025c35f807f015a03cc367955b03c22e3c5d4812f0c0e01e20f0c39d03c20604110c39f14a1078659788f5166d062e0c5839d164d06ce9609253192e1c1c360805f0022025c35f807f015a03ccaad82b10366358c6a287330c0e34d20d9c315073a078469f84ed0365078647a839f153506ce5f590111a6102b613380ad1a46097c1ce821f182502b61239575105e1f0c51b86811a4d01fe03f86a10159068647a8bae815b556c96080ad05fa37dc079921909c603a20c4cd3b1aae352447a8d5280ff01fc06892c11aaa05f60688011192e4b04057c1a304dd01fe06892c1015e01fc5f680d1015e4b0403f897f24a6359400887070d7a1b0464b826f048e04243408d5e80ff02bc38386cf24a6556c96080ad02fa) (q (ReplayFast.packedGroup 6 0x5b541578d83056a362436585c7056201e42ef882524420ce44b98e7b1f9e362c1d186d91376020c6be42b5855e56bc6c142b185622daa159c24719150ac61588d891b020abc6c1909919150ac6b6a864b0d9608ec55742af855e1f2c1e28d81024a183c6c442af99160abc6c2826b28bd0abe6c58c8b1b02172430782af20f23622157c24716d50aa66dc842b05510ab66458b6b1b02091c2f38d670dca262c1e5837f085635ec483842722fa55241d78fba85532af4557429da1a631c20d8c1b11fa1002600482c0852b00241f9429180121472009c009002509f6004905e84af002497942438012237a11ac009124908be0048736845b002485d422b80121f7a05dc009017508960048760843f0024411421b80124c5a0dbc00910e906d60db81b5180e0c2c59e4219848e099a0f9c58f033902567c980948373416c30b41b38a5e002a05ec5710afa34e2000c0bd0e2206e45e9800117de291a05ecbd3000202f46478bcb04a21d8c5a48305166502f65e9949300031c440dc80012ad202f433a8fbb14d60efca47400191c2087c000871103721b2c1948711037209f438881b9094e23848ec821914d62abc10d87110366103c11281f30c5508968a4870522b1000638881b911c2476410c81e714d606cc112827d043e08ac000840f155d08ae32588e104fa291c25f82d0844b1c440dc846f22c5087e8d68a8483cf079c0f48ec884331c440dc84a31f76340432586cb0cea4a9417990b50599083e7188cd683ff09fc8e341fd84be1c1401c41b9832a0e5c0ca86cb0736143454241958372083c10c81ff043e07f40ca421f8d96323c2868a0883ff2dbc5c281fd83660684372879903fa10440ff866b18750866b30820f837206cc1078cdd1c26367c13782471f961eec71f420f841e2dbc0dc8b8503421b940d9879908222e6a107c1b3037207f40c782470f7607fc4708a0883ff068437281b30f3210447e58e3883fb068437281b3196a323c3cc841103a506e680881b903421b947f19492837306e40d086e51fc643fc0d086e51fc6323c5a4830b0d960e6c34b8a8510a215a4b298a23104e102428741e39606367a0dcc52f19ba002c6e041b38af20682043c3b7010e089c1c541abae225bec5fc41a19bca2e8c0d08e7f0e0221a44138e7119c2091caba8e79018250c20d0c1a10a5e385c2948e43174633843d18e70834f069c7fb41a1801617520becc1f06ce0ab48b84041839e06ac4e6804107324d52027c17d009d065e1de833301b1065665a818f9c1a091c4e5818f1c2a0e5c1ce95af073e35f460d8e0f15ae070403e86f5067238441a185c920f2385a0c7c6cb073a0e7c60d915315ad04de2488e008243034c1da818d0fd90376b48819681132c7c58d86531645021e1db8ac1053222d4720809d072207a433f40858532160a040d555046a09e2004c0091292063c0ca8081101a048404383d10012021408d81a1255e019c49e813712850216847812081030214406808701ba04840408424810b021c0d98087073223f40448085101a51b44898121073e04c444941b38732242a090c121001206cc975948c8367238c0434195872e021a0c7c08707320e5c47e4121831e021a06ec39701b9021e0048701032a21a441d808702420064434883b101a00240428089036652340608a0528da3e244eb41b3810a02244fd946d1f122742090c009144e030451a40dd810a02240d9408790d2065400480dd0382078c04381fd05463e940408a25076e2b0414c8bcd072206e409041fd90d2078c04380090382219c910808112ee289451586d7053207fc0fe83a301520cba0fec717219607f20ffc8b7073e252a0fec64f20e6223a043c009038220ec0448087298a5abca52888f0c9e3e9c51541e38012070448b839d001207044a541b3927251b44a140dd90d220ec0ca81b3291a078c1ce80dc83c721a441d81950366523440680850112078c0fe807d221e2814a3689d705764abc4f58a1683fb065443481b31076523403e88c083c70024060891e836721a441d807d144a06cca528fa31455065649681951f6506ce0048089010e4c720cac1e3036626840048089010e07f44348867107648840ff89a9298a267473d83a32446432c0ca41ff83fa21a441d81e30c122674a46899683fb1c0400441e3925a3ecc4cb800912d61b5c1a68085011202e437e8869101a019c4c8946d0a82262425c92af131d06ce0048997024a24b40f181fd114202040d98643073a240c25b86a709462f9ca4c809d078106ce49681e3132e16b40fe88a100120214044899d073a5234481883d10821cbc435881313124afca3681b283c707fc4cb81e3125907fe0ff899d132e55d4516948c83ff26540fe88a10012265c09280bf12060ce44b98067293226a44c883a32225078e12388d881070a6432394c7293215241d195810c790026041800903c622840fec39f1259078e04183970341065684f888e8107020c0ca896283c308948a941958012020c1cb89a48107020c4e1418f872e252a00bc2b301690026004801702cf14c40054083856a51c200bc01703c2231a00bc0090102005c0f1808314720a6c35b8abf0207191c14c81028107078c00b83a3001215940448087076e0ed41d883b31486260c36e905d147e3f3c35d8334802f258c004820f010e005c521818f291e) (ReplayFast.packedGroup 6 0x32c40fe82ba812b067c0748219012a040c311409581d2028c0b2837d0129059612d80a2812b059404a853704320794120839703e9025604a860f0145059604a80a30c1e03a4051816504b70df44d641658ae2079404a909f012a413c074853702ca0a6473d809d04ce0b3210cc1e5012a067c07480a3126a328c2b88219128a096c30785d11c6e0a6404e8e7b275614dc327826787460fe212dc219012a2514051860f03ba0794120810d0a6d086607480a306fa32220f2c19f01d209042bc82510c4a096a0cfc1e5033e26b40fec10301d107960b280a30d960794afd8a7e83cb03a4081839704d62ab2074c16501461d9407480a3012a07941c082410af2099c0d9839f073a091c7e586e70d961e542d091812ace3e640d68a6d099a1f3412a900300aa218484140e9814607947e582a70366074c64f81fd194603a42b581a514fd07f605181650ec907960f2896d03ca07f473082ae81d3059407480a283fb07946448d0d1ada15e46bc809504820cb419886dd03fa1ef415941fd83fa203c1358d6b096a456c3db8447104a08642f1840910210ace36e832d03fa20a4949821909a228da0fec5c50b9235cc033824f016a35ac327844726c107d60868d7283cb07942bc892683cb099c56683d1012a0594051974104820794307853683cb0e5c0fa88830e7e1a3c0f292bc812b02546b88579012a24c40518fcb01465d4c04a893101460e040b286cb2bf615cc3a040f781460df4690409584ce0acc12480a306fa2b2c07b800b0bce059404a81fc856705949f380a284d7059445580a28347179c0d1425b81461bac215837f1a1e16843ca918081ef03dc5e280a302ca1b2c1d0922f14fd03deba080a304ce06cc051800b0bce09041288247073a302407b86150e0a4294091975314cd092605186cb04b626b20b2c0a30d96193412d8928822f05948c1410386fa028e08181170146190c4bc40a382060ad43808867244221a4413824905821c44135811700420a6412080a31cf602741d182bf08765672051c2b30205027604e80a31cf60ce41e094c7157e064413242498206045c124974085830ad447342bb872e27da15ac1170492040a135c103022e26b4124c0c10481045e1248117109e040c12481171252090456289ad29de0a2c380886910760d8481085368493040c120870110d2209c2bc84f11bfa0924aba41178206090438088691076209c465810304822b1438081dd072e35cc88783391bc2045c1b882a6820732bc8408caf15da09ac29b81030af2090470182b51bf6043400a42b5995e2704b6882990c8e048611c80850c2d040e4008d2502420edc70186dd074632bc135853713823a1460a82670482091c84686171bf6040c2e88abe82434cdc0908caf13820e7460a84a11a3109ae13589ef07620d7466d426b995e3aa4325826b1b96409c576426b8af2380c15a8de3057637a42b88ea921020c7469283310dba090425a861704d637ec2e488bb073e0e8c26b8ad08577090413382471a4a0cc4754864b0af2380c36e82b51bc626346e584b50c2e09ac6fd85c920350ad600c861a8493091c12442b3824a0902103d035040e03141c08e24840f08542639034818b044415982070e0221a441d82a901890ace08882a90df20acc0a640c59576031455b42b38c1229920f0c33f18ad0446088897882ff081c37c82270c250446088820703c20aca088c97912e625e415a817f02220f141b187cb0ce10ad61548df102ff05fc4bc42b3824a0aa4955417f82fe0acc15a83cb1c8a085491c85650b2647643538cfd01b23f8404e840285671be41598206856b05fc1548973209505fe154817f14c90ace74887910c2d05fe1598609056a0acc02d8215078a1f3c3928b690bfe05fa15ad1d905660f2c10a92391c8a12b406c42b381720aa455b42158dda1b9430b420785520d320cbd68300d72f4c1db90552d22084403581970c2d01ae1db96910422081c10a905500d61b0450987a514320362035c3b72d2259bc39287cf00d505f660f817d113e41d2158c6ef0b1a2254a09424381fe090a156d6710e4d015ea9580568553198c4bc83b70f95032e39284ab18b9031e06380cb0b5108ae0ec822a816f1a6c05b429d853a2d020ccc0190332401c202844f180a560c3d7427390ce4884434883b1dfa4b7cb338aba83bf0c7c86841d1a16a211208cc04b108903c60788d91072e332a078c0f102ce185a078c61719961b2c29e80f081f30e5c041cd81155e020c6c380351b121c04437873f10d2209cb9881d11b06231411e86932aea0ab201ac2af06fe0abc15481d11b060abc6c581df04e209ccb9883390106322c6c38b6b0d961bd44c58d81048e225c5578d850ba2531c05a8299212e1b2408c8405120a03e42b58fe10069077e1578db9055e07446c186f512b60e8c19c80790e6223446bd41d19b02020c6c381d11b121c04437873f0d260ac46c58c8b0106361c157839d17ea19443048d8483a30ac46c582af03be193c0e841df8562362c15780831b0e179c5b582e303be2fd2158c0831b0e19543498851104e322c8e98b6a855f0abc6c481251b010abeb6a86cb22a62aba156c64f049e3612041cb6b1b020acc1588083024a36244e18aae81070abc6c185c7010656b46c44083810636141578d8306720ab43408d8a855b0abc1568d828107)))) (q (q (ReplayFast.packedGroup 6 0x1b442e4939d14a500fe0048f9d0e0221a441d88270df20e7c1cd8cd7191e0aa406094ef03420774186828b047a0d840e882c2807b1764017829f067e0784059930480470d24097400f821a009a004c009277e03d400480e90e161c24025924905a2013401e817702e2003c78f8ecf00463c3a01ec70901d20b44004870b1e8e3c640568ec702e63c24011c1c52229003e0048177001d004e16b89b6801f05ac7724009801e3ab40078eb700121b3436580231d6616dc29985051d42449c34d8ebb091203a475582db09de05d40b78ea504863a7a007c00901d21b3401e849b001e008c79d8f55215e0fdc2d28ecf2a56004c0e48f1e804700242db803e801f00f400480e90d961b340078f3b0a0216dc299400f807a002489384a7007e003c48c84670bce18147678f2d0506010c78f82510546392a007c009007a449c253803f0046144477b84ef0d363da416d84ab01ca1b2c7b183ef0c2e1214004849b224e1a442f38605202e3cb4310800f1e6207bc7a84023a24e1a6c00484a7007e1b34384870b08c6126c35a86b924ca008c0a0403f8d961b342808532807b011400491270d2203a438586cb0d9a1c242318041047e00f421e8f370b6e1a6c2998f610a0a0b6c77a803f1e3a0a144db8ecd08ce3d6c7a1848502ea06dc786403f81d210f479b91270d363d8416d84ab007e08fc00486910d9a018c141805704a23e647a18f2919f23eec09b83e7054606fc7bb80ab13ce3c340e38f4f0e5a3b32031c0e9087a3cdc072803f00ee1d3c3da941b061d015e0748f370506015c794403d808a08fc36687090e16118c004912701d21b2c79a8f530b6e12ac072869b0a663d64277850505b612247798d431e0204dc01e828505063c6c793805785e2059201ecef301d23cd4893869b1eb20b6c004869100ae00f478d80f7036e26dc1e88f0b03623b2a02bcef301d23cd4893869b1eb20b6c07284ab0012124434886cd00ae3b2c02a8251054602a41878ebf0f663b843a5887c80af03a479a8f5905b61c2c35d870901260ea423e81d71302340c7a64041a24e129c89384ab00121b2c36687090e16118c02085330d6e1ad434d80572876397c17b925680af002424891270d76006460285a680830024893870b0d6a1ae424884a708c201040a0851900322502020d1270d36002424886b50047032c05b901e8013449c38586b50d961ae40318045014600240118513047e10242308473094e15447ae8f631d9e121c1f8869b0e46248417480bf0e02212c4348753104e1f5cadc844a8047449c253848f0046002405180450176018c893870b0d6a1b3435c80410d36015c39183ff0aa23d54071937712423cb420782830c19038e011912700c60024020869b0176028c24780570d96433a02bc6910d6a1ae421984350a2e179c30280e500c21b2c7aa8f2d1ed200fc1488f5106be0e0c1e88dce8083008c00480a300c6449c348870b0d9a1c24239924107ee288423183f52a56004c78f8ecf1dca26dc02082d30ebe3c3a011c00901d23cea004c6cd001202ec35c86b50d96449c25388eb07ee11cc23092410fa64dc400e80e900ae27d438585510d7605d40b781c50541004e30280228013449c2538063224e02ec05181750d961b34299816309de05bc004806101d23c1c7758ed501ca1a6c0ec8a1d1e264c0c16d848b0435002605d86cb0d9a05bc29984ef0d721ad4475816300c6449c05180e901c6073c0098ed31db61a6c77482db0916002411682351dae0d241808ed88027028c0e786cb0d9a14cc27780bb02c6018c893806101d2040c4f687470e961dcc50e8eef0d36004c77d410381761ae435a86cb0d9a23ac0b1806301d2040c77782830c2e181477641038d961b3429984ef01761ae435a88eb00c603a4385870901fe351c3ba93030eaa28f40818ec508fa0a0c1188ec28207018c07180a3224e03a4365846702063ce434d8617090618141158f3f1e45040e05181cf00c6038c03086cb0506040c8a1802282074d640558f211e56120c4f440a38176018c89380a31df2058c7b340a39ece04ec0748f3d0d96028c14186171e5e181444381da814705d478881cb01d23cf434d8f6b05b6039402286910d96028c7ab803f087a09f407b8f5f090a0f447b2891924ca08c42f384ef1e5e4f3c9eb40a381d23cf416d846108e63d940518ed0817707947848f490176018c8938f47094e01140e780e91e660394030870b0d961b34384853302b214240a590b1015a3d0c21e8f4108c2040c7dd8f45147a0b4caa0875283cb48cc05d40f781ca0c4a05dc1e500c6449c7a484ef01d23bc479981d90d363d2c16d848b00c203a479980e5043e1d1c05d926d0e161c240a78a1d046a3c6405680f70071076e36586cd03b5079689384a70d961b342998f4680c73adc03186cd224e1b2c0edc4a70a65018e0ed8eb909de3a8475681d900c603a4755912702ea05bc7528e9f143a4c0c34d8ebb0027122c00941dba4ea3ada0cfc36b1a59008e0cf80231d4e0a0c78a4023850a008a0cfc0e91d563c5c1408f2282cb03a4384822902c901260ed8776807b00f475880491d4d05967bf825082073d042398ec6807b00fc01e8f1a81ef01649cc40e98d4e449a051c485075102563898052808b0114051816704910116074834901460254022839701ee35b204ac579012a) (q (ReplayFast.packedGroup 6 0x23c0018033005a00c400f83fb07fa0ac496a812900b615942b085b5243205bc002405b8252006c04b800d25aa000c019808f005a007c15880310016080c38e817b0a5a486423894708007016c006801b072a03ec0058097020e29ac001410780b6063c2c8801b012e00341ca800b01f6000e34d92d5000612a430a82bd1e05016e994801b05fa025c005805b020e137c1fa81119c5a2992083c01b2652543c2c8871d012e002c7ec863e811f006c0a283f7030e543a00dcdb9003603ec0058097008a0444a098ec9254a1644001869b072a29e446a83030c2a1a0c083808f030617a2088c1110016025c7fa8a648223494ca1080fb003605ac6dc800b012e016c37285910b1e16341e3817f0312235413a81110f0208245324189801640fa0c1c18314c20a948c44183830610f453082a52315060e7e682a51fd505ae01592f9057904a66dc801b01f6494c04b95370b7616fca878cf1072a0af200dd25302e2494c91e816b0096006c09481bd012e002c532412980b6079c7d7826281f7094404bc0fb012e158c06e4097832a163407d8f99035a062402d86e50306016409486c724ba084c04b418381f614c40ca858d0b223e6438e8189030605ea0cac5310312063e2b185c2831314c407d85bb0b7e559c67841878b1a4f820c1d3bf01f7060c07d818305de14c400584a70655060e37281fb03060b2474985250952061c2988440830f016c2c881f28307158c29881fb0a4a016c3728cf10b22163c0bf80c3033a24140fd805b0dca33c42c8858f0f9e05fe07780d882ef3234831856b191a0e740998bf6801300240cc4175801206220b7c009030504fe004813e8253002409441658012176a0b1c0090a89052e004850c82770024912413380124952097c009216904ae0048a008223002480e410f8012454a081c009021d03de0048fce81d300246b040e38012575a06ec009058d032e00492668177002436440b9801214f2054c0092bdd029610b8692813b084410085cd01b9019e08e8a3680c70024387403f8aba0002011c03f00c6019c68a8023013a4abc6c7409d807e019c68a86d7013a3694011806302663a3416c8000813b00fc9558063007e019c68a8ab10045019e49b803f0046018c9578399013a00fc011806700c604cc0118ce702fe0b646248c2f2d26000204ec009007e008c1a6829b2555019e01f92ab007e2adc49b8063255e214c01f834d00ce0e9caf340678dfa219c9108397206e019c67b80010afa4ad2031c03f0df203141a69035029a4aac03380630002070c434407b80ce0002031d2bf250100fe0e0803f179e010e00493fb12f100fe01f8057008607045c382a90382481c3268063268a0002031c009254d010e37c80a9014a1e5c30d403f92f200fc020c00927f500fe0e0803f00ae2f3a01fc009055233dc0e9803f0c964d149538000807f2f3c0e982a919ee00fc00a80090c964d14afd8000807f00242b58a008003018c05c8d990082367c02280b900c62dbc03d80431a2600fc01a840f00021ba4294860f1b36323c2e3825f16120044412403f808602e40318d1300f600fc7168c8f0c1e12c444e8d9a8003002403180b91b1a01ec00081a1008a00fc6f989091b2d010603180b91b3202742048040813b018c05c807b008a00fcb298035081e010664780b900c62dbc03d80010342187c6ce8691007e091c80482ff1cba0102031c07b007e0a4c004853d007d010e03d837d01722dbc0218d9b191e011403d8db906fe365c6cc95570002091c6c681a10b4215d421391f305c24602021c0b91b3202e403d80430c1e367a021c0b900f6010c6dc8d9680870114348807b0002068405c85ad013a3634b2f85a1008600d41bf8062813b02e45b7807b017200fc04e92af0069027605c804500f600040d08c8f048e225c6ce8691132600fc17c82ff008202745f340b980125cfc8a9803e815b38b436392af1fea12842d5407b807e01ec0d08111015901ee05c80bb00f602b438088691076209c36887a9007d01ee065807b2e6e002401f80cb015a186c03d86430476038c05f972a81c701ec0c340cb8c3601ec01f80cb02563672065c03f0c3604ac47140bb80f6083a05cc07b030e0e64bb3807b80f602b4060800901724244056807b0e0221a441d882705520684368803f0f524fec73a40b980124244056807b007e02e42b58a012cc102e63808869104e1d8caba9631061902de004823a810b1d54112407ba6ce02b415481a10da202e473686fd10de1cfc03d93bb1cd501ee05682a9034227f401f8647053208e40428e69016e3e1c03d40b980124fec01f40b7801200cc00e80ad0552068401f80c101d639a41d186a927f639b2059c64f037102b6004803f0a1a39ba051c0090885024e207804480ef0ce42c540638a5e47da02bc009244d010e6f98194808306ac0f1403f80820e7c66b8f9d202201041cf803f19be0e6c6478001008a002c65a853103a6094cafa403f807e02e2020ca85235a010457d8381150a3e748d6804300822bec579805715ea294c307804515f2018c1d183e305fe404417c818e80c72a148d6804115f63e740218af300ae2bd43078af914a6091c54e800103421b748468af70c8e0a6482d864f0c15015e54e8a530702068a021ca85235a0df457d803f807e01065428af3235a0aa406081a115ee) (ReplayFast.packedGroup 6 0x3167c88131218102de05b816700ae065205bc11d187a11dc05b40a9818a02a4273411989220d3a06cc03f01c20462068c67d01b203443d84045887e011209bc445008904c621e804480e701cc022407580ea0112095c4270089048629a84cc8003154c00041198aaa000207ec5570001038622c800081b3116c00040d18b320002056c55f000102a62ad8000814701ac75e409d929e02b204dc3970135021e0358086806b00d411b407d811a04da037c003138501361038e26806b0bdc09f401782c601ba007c0a90002005c007810f0302063a00bd01102b6015c0e981870ade069409881c32969003e007809d0585003e054800102a2193400b80cd001e04ec0e9400f806a056c25a857100121724007816b0dba5bcc488887f0516203442e95eb2ac5003e00486530c3a003c19c818f07624574b718185066e061a01ac19b030e0344421816a802f005c0aa82c2802f185c32382990d22062400b818f010e0544059807d02d61b7421280010ba202d4223803510fe1c542b8805703a5005e0c4864705320484348864701b201340518447002e2a9206cc16f10a2191c14c80b3257a04aa026c189084a000440680a302a2421c0268186806b00d40a880a3844e185a01ac80d031210940009087030e00d4026d2af02b651b48ad818503a615946204035901a062421280010532063c02b81d3295e0614a63839101c21b141da8abf2a0a0362009d2d50146053430792370d361a9c91e93bf003a013407e8a4125aa028c0a6860f246e1a6c35393bf247a007407e8279006e012c0228119002606644d1815f02e200d459987a1228e475c8cc907b21f6087405080df0846107c12e81cb027a095a01ac00b006a067418288bd081e36ba0cecc550f36103c8c44035806a0c146104199884e298c213919713b245d2009c0450d220664213918b235e475c009908a83332eb459a819d1711046696a80a3029a183c91b869b0d4e4efc91e801d01fa01ac253923d003a09e40258045277e48dc96a819902322cbc5c18b91033b103c45e4119801648f4026804b277e4b54374955702be05c428c8515098612442d38fd703d204640de83db122a5a1c5254199a47a013402593bf246e4b544d1815f0e0605c40cc85190a2a130c24885a703d206f41ed89152316463c899916921524624875906909120fb4130419981e201748c5918f0bda45a207ec27900960114038870502e6058429785290a62066401c80fd01e2320412f827f1a5234ec20791c481fb00e407e8c81084e07fa07ec06b033a35447408e950e6203f41d183e11b5d06760ce8c211c5634bc03c824523561cc20cecdf9081e0c8a0ccc279008a01ac3488039033206745dc8bad171237cc5d3419d808a320421391c720fe47d416d89b6833303c45978b831722082c20785ed23c9053632586a70181046690291fd230e473c8d487ab2401028e051923c81834efc37d40a38dd6183c1bf870702c20ae405189690181028e1bf86eb0e0e058400e8277044501ae020811914ca04640518e8f076e59e40cb806b2bfa1a7435180630e4a1ca42a386c103d241b41ec411982321bc4372805b029904661a591d90d361c941e48fba81db452c3829160814f0d0417a409d821e027203bc64b03be029c03b80ec813b063c02dc10f0c96018c2ae84a3095655a42e6809d291d013e325804f02310026004805a81130024044419580121b520c8c0092dad063e004900a831300244b24187801233420c1c00914b905fe0048b0682f7002458f416f8012326a0b5c0091909056e0048cc082a30024685414580122c8a098c009152104ae0048b5482530024578412580122aa208dc00915c1033600481dd20a20326004814b00b5031625e800081830ce405d404f8096492c027404395d2048c70240238046317c1858bfe80470c141838dba8013008c0218009179d008e0048023008625e40049021156d02fe7c4861a804f42540ee4009804e049438088690012011405f8979204256cc07c40bfa022009a03bd195094607da01ec64d053200f47bf4019aace0322004c125003201dc39d80270012031408d92df03f202fa03bc10f004d006606080098e0221a44138027061a08f45638979018a0334092870110d2209c186823d1076077401385c92b721024106801902361c0432680010672002496f82731356444c2b886f5155e0e8c0a885671bd601dc25884ea819b015c01340bf8e02219c9109223258e444c32780cc804f04c40948027017e0e740ee85630255009e09881290e0221a401381dd0e860a3c7c4814b0b2d009e06080268263009c3808869104e0aa4aba805302521924098813b017d04c6098802703821c0443488272aea219c910883b0672599c0a582330f3504c600c8129804e07041bd802703821be430986f5059d03ee2a88000804f2994013812914ca159437c80fa825304a40628db514ca5b540928bfb1be21c0419c89ab02620002094ca650df2056a066c0cd0001041e88b8a9281f704ac30d40cb876e0e4202dccf500b619b204fc0cb04a9025e324806280b7027c02b805b1d05023eb028000802f064414c8017016a18f404585d11201016e2d680b8805b02a4000401f88de11c4031401b872e05da006cbd916ae321c64e828719fd00168f591e70a72447a001c5310dca002c929801b001a))) (q (ReplayFast.packedGroup 6 0x32620b7c007168105ae0038c9282cf001c64e4163800e36fa0adc00716e9055e0038c7082ab001c68d4151800e0c920a6c00716e5051e3828008828b1c1c0044143800e2f0a09ac00717f904b60038b288253001c6014125800e36f2084c37f0011040600383972019006e003801a81f315f42b88b8e81db14bc00440eb800e03e2057c0eb015d005e00b8a8281d3001c0d440a5800e534c42880a4816f002c5404079800e40fa02fd5570011016e2948008809f001c96f404380121c1407687390262452201dc00704a2014c0da832522ed00b600384c0804f001c5324017800e0e6c0bb400b800e0e6c041400780120e040048027000e3f2c00582210016042401380072062002c013803b008600b4371800b002e065c01380070fee200c1cf8a5f14b215d4026c12b1f7d010e004800b00f100b6004800b02ce00b41be8b5e805b00b40058017032e009c0038109024a2d6c5b38b631492017c2ba812b1d3a437201dc143000d00b6004800b1f960df45ae400b8016005c0138615005a016c5378006805b005c30a8109032e009c1288f99221606b40278f77283e0314021802d026a20da005c017004e001c08483d1048e18540058691009a09447cc910b009e0c747bb90bf1ff6267c8e2803b1b9e00e2026c007048e002c00f917a801700247e580170016024c02680b702e605b40258161225a4294832888d21cd02de20480b1967604fa02dc01704d1013600b861500b6094200bc009004e001c3078017009a059c582404d80123f2c0048017028e183c0cb8027000e01341cf8b2129ca2bba026c0090212005c307802715be001a00bc027000e042400b804d016204a481840b18012005c03cc027000e059c74d404d802e009c7f9402d816e001c08480b100f1005e0038017048e00b400382470012009c0b38b86805b08f40cb8027000e00b440f873f073e2f3c34b8693020e0bfc3298421161500b6004837d0b6607c41f483e5076a0e8c0cb8027000e0e7c5e788b9020e2a8418d818b02022c2a00bc007025a03a4016828f002d00b6004810901d204b41be8027000e3f2c0a287c10ffe208401685af1c0a15d40264145946e40ba016c00729be4aa41ce802d185d03a60048027000e03a40b38ddc81d30024096837d004e001c08480e9105a20bc3ff87c3146e0d1c1cf86b1208903a6004812d000e0424074816700f104b60048027000e042405b812d00f2048c7e58aff15ce024c906927e825b05140048109004e001c096804302520e7c7e58ad48087002400381091f96010a0a3c0090c1e04240138007029a2b7c0a38007024612cc586839d012629d41e194f10c9e093c58c414d832e009c00381091c6a048c5904147801204247e5800715de048c70441458212065c0138007106e04a48b64143a4fe43740498a56827f45f48bd81311f9103460689680827b024c3b741378db21b6c078412586fa0022013c0270011022636d8124800f0024003802782ce02e2003c009000e022408d8cf317a6009a08dc60f0011009e0038bcf000e046c6648cf7026e074c398819b08a60e8c013413782ce0022044c009011204dc003811b199233bc67b88a30279022600481370112001c08d8cc919e633dc0b3800903a60e0409a413797a60022044cbcf000f001c32480630012059c0e98381026e024c003806b023600fc18c846f011247aa09bc009000e04dc09ec16703a504de004810900d6330c08d8cb3070229a409ad60d028607c41d194da800f00241c0816703a6001c09480090212046c6598bd3198604b62ba873110f22162094c09329a6005e40d876a800f00240b381d30212046c6678cbf0966024c26994f10ffa1fdc0ee882b24421854137959317aa206400b803f1a121eb40a38006824b15d409f411b9f960022088c093026e534c3f341098366002207ec06b0c2902ce1268008800b02cc00240e98d5e56d2017c27b04f2034c0178152819b03c469c8e491c9a0d4c5c740cb84be0442064cd1d0616359205fc713239502d67fc9179050a470a059ca8d026204a2044c56f0ae2334a004c0bf0011021e80091e9026247c2007c0d3258500260a6800f029a03a4862839f0012022432380c9028a0a64059813d0212049436e817f0236185c2e880b5088e4d84070400980120d14064813d029a431410a808728ea0edc0c0802d2cde0334327812d03d2032c1458134801304f40a6810901920e7c09283310236060cada800881d304f407482c3073e03240bd40d981c2191406c80fd0d860a3209ec13d031d051e223914f01c1021e323956b010d04b61a782ad063104a68f991210a7247ba088c0f10afa3f12062c0c5217d042608486f506fa032401683b122ba0ce41bd826d06e6051c4c2410986f60df41d894ef01924574aaa83b906de051c4c2802c8113042402d810f028a0224096811106e204a2096c10f02fe03340878145025a049209ac831001104b6421802c822304248ae8185066e00b2084c10f031d04168ee813123bd03a602d814c803302fc290964305ba12ec29086150032054431b40198a42002c0888615003204b409a84bb0dd210c40aa851702120414074965a8213148400581110c2a0064218812d026a04220aac52102a3055caad41118a42002c25d8110829b03240ca413f82563ad209ec10f032104ee8f6813123e9) (q (ReplayFast.packedGroup 6 0xb441f80912aaa09dc4df82eb129a05f416980b5006601d4039804d20ca01248c0404d80a60a1405f40339f920254801402d800200a430a80ed001612ac350846f08c6003c23990f508121a9c34d86911676005c0168da900ba00cc0d390051ef2197c4db4033809a472c019805480bb32044df811680ab473483a865f129a0ea2026c005069203940a787470e921d3c97a87550f6a2b7470580cf0072555483840338af615fc5c7400b8c2a12ac00b80290c2a1a9c058800b00ba0154016804d0d362cec007805f183204c4019405f8c2a1a9c00280b10782017646985e880ab002c014801701621854353869b0d22069c80282db136e04bc7bc400f800a003c02e400b800a00a400b80b10c2a1a9c59d883f005e555401880550016400c00780c700bb115c1f381928017005c01480050c2a1a8434d86a701620244017883f2aaa2cec018816900163ff412c871300ba00240e9877909ee0c82005c00101da014c07982c9020e119c005863d1ffe024c3108e9680bb02c430a85710aea00fc07b805c80ab03bc7c582c92006014c474857500b901362518614806304c414291c6805f3fec14291c480530004002819b02c20ae419c826d037e0dd44b4950101ea571a00bc00101da3e640d6801702421854128803f01ed005e00281ad033618543538251013e01540cd833917ce0592002c0290236005c000805b005e05840ae8159102a03b40188039009a001402f808f00d1017e7c880c505020a0c88586a703b1001602680290236005c000805b005e00e4a7e815d02b2058440a80ed006201ac18c8005037a01a486180cb00f90136009804d002e00040ae8159011d0136000805b005201ac40a8319002e53f40ae815902c2046c01881bd000b119c23980048063142401840298002016c30a8001002e20540148b5102a500a6014801729fa0b92014c001102a01fc0cc804d002e0d949d681150176017c000802903d620540d485f71f3207040598119017200fc41f81332055017e0008815002e017c0cc85fb010e2d444b3408781c602ec069811302a5017e0178016809b005c0b08000806310dc21c803101aa054a01dc0ad01ed008e035803f0c8a03840684017802e008c05c4035a38e04c48e2401d82da05cc02588f0802f00040768016803703b40004017804600ec02f801d002601f407e81b3002e006c25981b7113a07c200bc1d3010e04dc01a809309b21fdc9108803002e561c2ba804d02fd021e67f8cd319ee097c370812b29be29cc93e407d9f8201f463f813d18f901f61cf83970329007601d8023023a007400980698072017c30a806b00d23f040cf809300fa021c0e98c770112321a043c093024631bc49d8a9b1556201409586db09f101f663f8123154501a612f80690fc605fa034c39702010076011827b04f2030c0ed801d1dcd00ee01d801300d207c4075839f2b6a0e5c198819480d3046c05b8035012613643fe882b00d2036c0bd4069812656e40ee8027014a089c027403b823a008c08d81ef03ea009c0bc864d018100d6544839b02d5008e40a8000801304147fc4001800201a406481a5167601f48e480350256008c004803b010d008e0118b35029a0c241374035800206940fb81a5000201a40a286bf01922cec0f4800904a2021c239803500f101f606481a5167647c2034c6a702a1015e08181388003069402b8000807711bc04b403582ee072441f9555006a0b540be91e117c20e9c61c400786aa471a000c0c900021a9c000814503361afc0e48009000e00b459d8087094611bc230814123ee03e407d400793c63e4c7454001839200048fb80af23f207247c5800f0306031c18c954d07ce01f467c81ed007e0364444819304f606bc0e280988003000407881c9000e074c1cb8190800f15d467f83970249000603480012a6a47c2000c069031600e40e481d1239205140cd8001005a097c0034001828a066c03481c90d0a07448e4803b000202f40da8062817b05dc05e8571074e03320dac1770d0a02b404d400183361afc2b684f70aea15f488081d329fa000405681b4807715b40e4870d0c8e18bc0a2803b03ee1afc2be80fa831707a41ca4069967601a40a286c1033614aa057c00f13a900ce8f991f50e26477a015c0330056007405741018106048c0c540c9823606ea009c10121c205ba003c00701910026009800883f7001c6324077800e01da093c007024d000e0018008801b001c0064023800e008a04ec09d0011026e003809a83f3001c14e41a7834e00220fbc007133507d6003862c83e7001c1e9406f80de002206bc00701ad07c60038ab683df001c33341e992f600220c9c1930011079e00390c6823f001c08f41e5800e18ca0f1c0072555077e003858483b7001c74441d9966600220ebc00715a5074600389008393494c0044021800e00820e3c00712350716003891c8387001cac541c1aa1e00220dfc407001106e60038bfa836f001c77e41b5800e2ad20d9c007155d06c676480088357001c57e41a9800e1a1a0d2d55b0011068e95280088343001c497419d8e0600220cdc6eb001106663738008832f001c5ac4195800e2a520c8c0071b4d063e0038db08317001c55c4189800e236a0bbc00702ed020e0038082830f001c4cc4185800e36ca0c1c0070655060600383ce82ff001c64a417b800e) (ReplayFast.packedGroup 6 0x1072e004c00280030106024c00280010006091c2f28009105a1ffc0418133269200fa001c001000e070a000c0130002000c1cd800b1511001e08781f0800700240038003029606aa001c0010736000c003830b001a194c10292bd1ede214411e883b06c20a2c326810d03f618a453d400d80020774087809a800700340878005000e02dc00181aa801b043c0274007800a001c035811b001e33fc2e38cc301260034adc85e103ba08f403b400d800a01ac00780071986024c41687ff269200ec027400780d6003c08d80070019003e003800500120044000811b001e4e5c43f8881104e1fe441a871f1976024cadc81dd000a32ec0009349073601ec545400f800a31fc63a85c7012603a42ee803b105a1ffc9a4400182d600040b7800f0286079c128811b02f6054418381d8800305fc00080fd02cd000600285c702de020c049800f03ce179441288170002005a007c005010605bc007806b02f605ac001c06b0006074c049861529a6179c11381110fce206c42881dd00ea01142d785b30d261a5ca7881cf05b60a52007c01502ce006c00e811b02fe003c003815703f2006434e839523310076002816b0106024c0b5817b002a56c441387f90bba1ab400284d30105006e002816b002a059c04181dd012656e4413885100363ea40bd401b83ba046c0bf81c7000a05ac0b78083012656e441288170b92005e82b8016802b059c00d817f023600540bd401b82d60bfc0b78001003605ec325800702ae1c7c4198041007a399c0ee401b800e055c183814305fe1134327865103ba0a5c14c86471efd005e0038156802b0014009801b06160c1c0a1808305fe0054049801711f61794adc823d1d81006e684830b02cd004e03c810f0025005e3278653021500565a6830b02d5004608d8001008206da000c6590022001c2f380150022001c00090fd032d000600385e70c2a1c4432780170c9e179c00380010c2a190c0408071001e1a9c46a401784a2559c00e40018c9e179c32c8011000e00040ea801591c60712000c015000208f400380110cb21c44327801b16c9005600080070022196400b80148037006c0504017800208f400380110e220284327801a800300042f386550cb2004400393bf1f26003c388801704a2007c6a980212022442a010c06d012634c42b392a301ba50fa00fd56704a2193c00e40179caa0552000c0110cba197c0078fcd1f2a005c000804b003e04ac89990eb20d2037c116401fa14e44c4874906701fe037c0e5822e802b0aac6a94011802a004432a817b0cb20774327801982d606841a485e70e2205bc0fc8019003a050a00cc3490bce0a8c14485d7048a0944095813102ee003c00c9169231243d413c40158022196432a864f06921c440ee809b002a007c323809b12ba390414c8e37014e1b14132811f05da022a00fd1d90039005602081de80230e5c2f38615003e004444e839d06921964388864f02b604b40c4801c8023003c1ce801f0692196432a87110c9e12c400880830032159c0bb84e50812584c010823d004603dc0eb4011802a003c00f85c7096605dc01385ed002220940129612804f024cb09882d0fd60112012c0190126020a011c163003604a2010c825105e3a8c3e180670151007e1ce86590caa193c1cb83490e2206140c3818f026a00763218e411c6e0a6400d81e50d861b1435e82b702e9006e2108e411c6e0a640f986c5242100060af8000802f05c40004015833a0002007c14700010016808800480130024013400b821e00260a581e2800f04240004005800a000c04e8026800b06e401385ad01da01bc00280150042078420b4005800202342d680ed0bea01bc3618109002a0634002802b004900160c0838905f65452000c001000e001400d90f50012092c003800527360da40d140098002006c87a8007000a00240d1939b06dd002600283c5000d00060028007078a002400381b10002016c001806b000a066c03f8b510232008c0514009800e068c00285ff0495001e00088150172004c00580b9023607d40058001003a03b408d80071f7200243028043221644b40f782852281001e00580050002007402d80ed0172046c0cd8007001e00e419e806503de2d44aa6883f1fda400c0d6825122163ddc07382d7039e48d41518ffb1f223ff402384870eee3de423a80dc801f00740028001001617fc80286051ffa12244b7827100b602e408d81ef16a255347f6900301ce0b6c0e782250eaa003c7e480ab04a209547bc82a3006e1dda007c1271c163de423a8132800f002c0028001003a03b405c811b033600242fd8605000e25c428f805700b207bc09f80310051001e000801d0016046c004860501da05e400380c5221607bc02840098002016c0768039050607bc41f81ad221648d401a400780ea002c08d802d08fe035c0058005003a18142ff836900ea018400f813b0012073417382250eaa28f400b800f0156001a016c00b000a000400e86050bfe0da40a4806100b6046c2d484af01de007c09d8009002e25340e682e7010a28f200ec001003a07c400d8071022206ca005c00100b6002a014c02f027d005e83e813120fd003e098907d08ea11dc031400b8052000459d896f002e03b430a86a10d361a9c005846f21ea118c2558473001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39697 : (runProg 6 (evenMask 217) (s39697,get4 s39697 0) p39697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h76 h84 h90 h93 h100 h102 h104 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39697 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R (R Z6844 u28 28) u44 44),(R u1 Z4 1)⟩,⟨(R u76 Z790 76),Z4631,(R Z7778 u44 44),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),Z5243,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),(R Z5706 u100 100),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z194,Z3883,(R (R Z6997 u28 28) u44 44),Z194⟩,⟨Z973,(R Z4942 u90 90),Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z5323 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,(R Z5838 u114 114),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z392 1),Z4202,(R (R Z7253 u28 28) u44 44),(R u1 Z392 1)⟩,⟨Z1183,Z5037,Z1183,Z1183⟩,⟨Z2220,(R Z5412 u90 90),Z2220,Z2220⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6262,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),Z4362,(R Z7528 u28 28),(R u76 Z597 76)⟩,⟨(R u76 Z1439 76),(R (R Z5137 u84 84) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2423,(R Z5611 u114 114),Z2423,Z2423⟩,⟨Z3443,(R Z6727 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,Z6873,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R Z4674 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z5272,Z1768,Z1768⟩,⟨Z2735,Z5773,Z2735,Z2735⟩⟩,⟨⟨(R u102 Z289 102),Z4071,(R Z7078 u44 44),(R u102 Z289 102)⟩,⟨Z1072,(R Z4960 u114 114),Z1072,Z1072⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5354 u90 90) u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z5962,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z450,Z4246,(R Z7355 u28 28),Z450⟩,⟨Z1228,Z5055,Z1228,Z1228⟩,⟨Z2271,(R Z5447 u100 100),Z2271,Z2271⟩,⟨Z3257,Z6402,Z3257,Z3257⟩⟩,⟨⟨Z653,Z4459,(R Z7591 u28 28),Z653⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5170 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2448,Z5630,Z2448,Z2448⟩,⟨Z3515,(R Z6754 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,(R Z6897 u44 44),(R u1 Z40 1)⟩,⟨Z873,Z4730,Z873,Z873⟩,⟨(R (R Z1842 u44 44) u52 52),Z5288,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2771 u125 125),Z5794,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4107,(R Z7130 u28 28),(R u71 Z320 71)⟩,⟨Z1114,Z4990,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5380 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6038,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4282 u90 90),(R Z7434 u28 28),(R Z515 u12 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5075 u84 84) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5478,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,(R Z6538 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z702 u94 94),(R Z4508 u100 100),(R Z7669 u44 44),(R Z702 u94 94)⟩,⟨(R u93 Z1590 93),(R Z5193 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 Z2498 104),Z5648,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3569,Z6787,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R Z6942 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z4921 u90 90),Z928,Z928⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5305,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2848,Z5819,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),(R Z4154 u84 84),Z7194,(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5019,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z5396 u90 90),Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z6138,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4306 u90 90),(R Z7470 u44 44),(R u76 Z581 76)⟩,⟨Z1375,(R (R Z5096 u84 84) u114 114),Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z5504,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z6650,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z4591,(R (R Z7737 u28 28) u44 44),(R u71 Z739 71)⟩,⟨(R Z1653 u94 94),Z5213,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5683 u100 100),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3647,Z6817,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,Z6849,(R u1 Z12 1)⟩,⟨(R u76 Z797 76),Z4646,(R Z7804 u44 44),(R u76 Z797 76)⟩,⟨Z1712,(R Z5248 u100 100),Z1712,Z1712⟩,⟨Z2656,Z5758,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3903 u84 84),(R Z7012 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4946 u90 90) u114 114),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,Z5844,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z415 65),Z4214,(R Z7268 u44 44),(R u65 Z415 65)⟩,⟨Z1197,Z5041,Z1197,Z1197⟩,⟨Z2224,(R Z5416 u90 90),Z2224,Z2224⟩,⟨(R u126 Z3204 126),(R Z6310 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z621,Z4431,(R Z7542 u44 44),Z621⟩,⟨(R u93 Z1487 93),(R Z5152 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2430,Z5615,Z2430,Z2430⟩,⟨Z3469,Z6732,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z6884,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4687 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z5276,Z1787,Z1787⟩,⟨(R (R Z2743 u54 54) u61 61),Z5779,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z293 102),Z4082,(R Z7091 u44 44),(R u102 Z293 102)⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5358 u90 90) u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z2939 57),Z5978,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4254 u90 90),Z7399,(R Z462 u12 12)⟩,⟨Z1232,(R Z5060 u84 84),Z1232,Z1232⟩,⟨(R u76 Z2278 76),Z5464,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6422,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z658 30),Z4467,(R Z7601 u44 44),(R u30 Z658 30)⟩,⟨Z1563,(R Z5174 u84 84),Z1563,Z1563⟩,⟨Z2452,Z5634,Z2452,Z2452⟩,⟨Z3524,Z6764,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z6913 u44 44),(R u1 Z45 1)⟩,⟨Z882,(R Z4906 u84 84),Z882,Z882⟩,⟨(R Z1893 u38 38),(R Z5292 u114 114),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5799,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4118,Z7146,(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R (R Z4996 u100 100) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z5384 u90 90) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6066,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4290 u90 90) u114 114),(R Z7445 u28 28),(R u76 Z525 76)⟩,⟨Z1341,(R (R Z5080 u84 84) u90 90),Z1341,Z1341⟩,⟨Z2330,(R Z5488 u114 114),Z2330,Z2330⟩,⟨Z3352,(R Z6558 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),Z4559,(R (R Z7693 u28 28) u44 44),(R u7 Z707 7)⟩,⟨(R u93 Z1595 93),(R Z5199 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2512 57),(R (R Z5666 u100 100) u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3577,(R Z6796 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R Z6955 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4927,Z940,Z940⟩,⟨(R u102 Z1957 102),Z5309,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2852,(R Z5823 u114 114),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4168 u84 84) u114 114),Z7208,(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5023 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,(R Z5400 u90 90),Z2186,Z2186⟩,⟨(R u121 Z3047 121),Z6166,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4318,(R Z7497 u44 44),(R u76 Z585 76)⟩,⟨Z1384,(R (R Z5115 u84 84) u100 100),Z1384,Z1384⟩,⟨(R u126 Z2393 126),(R Z5589 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,(R Z6698 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4603,(R (R Z7744 u28 28) u44 44),(R u71 Z746 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5217,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2625,(R Z5691 u100 100),Z2625,Z2625⟩,⟨Z3656,Z6823,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,Z6856,(R u1 Z16 1)⟩,⟨(R u76 Z801 76),Z4654,(R Z7827 u44 44),(R u76 Z801 76)⟩,⟨Z1732,(R (R Z5252 u100 100) u114 114),Z1732,Z1732⟩,⟨(R u116 (R (R Z2713 u100 100) u114 114) 116),Z5764,(R u116 (R (R Z2713 u100 100) u114 114) 116),(R u116 (R (R Z2713 u100 100) u114 114) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4050 u84 84),(R Z7049 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u29 29),(R Z4950 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5345 u90 90),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2878,Z5851,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4222,(R Z7287 u44 44),(R u65 Z424 65)⟩,⟨Z1206,(R Z5046 u114 114),Z1206,Z1206⟩,⟨Z2233,Z5434,Z2233,Z2233⟩,⟨Z3211,Z6338,Z3211,Z3211⟩⟩,⟨⟨(R u93 Z631 93),Z4439,(R Z7568 u28 28),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5159 u84 84) u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2437,Z5620,Z2437,Z2437⟩,⟨Z3489,(R Z6738 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z6888,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5280,Z1805,Z1805⟩,⟨Z2757,Z5785,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),Z4091,Z7104,(R u7 Z305 7)⟩,⟨Z1088,Z4982,Z1088,Z1088⟩,⟨Z2083,(R (R Z5362 u90 90) u100 100),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z5998,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4266 u90 90) u100 100),Z7404,(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R Z5065 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2287 76),Z5469,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3319,(R Z6478 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z680,(R Z4482 u100 100),Z7615,Z680⟩,⟨(R u93 Z1580 93),(R (R Z5180 u84 84) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5639 u114 114),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3546,Z6779,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R Z6928 u44 44),(R u65 Z65 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4912 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u102 Z1899 102),Z5296,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2826,(R Z5806 u114 114),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4127 u84 84) u90 90),Z7152,(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z5000 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2145,(R Z5388 u90 90),Z2145,Z2145⟩,⟨(R u57 Z3019 57),Z6090,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,(R Z4296 u90 90),Z7454,Z535⟩,⟨Z1358,(R (R Z5084 u84 84) u90 90),Z1358,Z1358⟩,⟨(R Z2342 u125 125),(R Z5494 u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,(R Z6586 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R Z4567 u114 114),Z7706,(R u7 Z716 7)⟩,⟨Z1606,(R Z5203 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R (R Z5674 u100 100) u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,Z6807,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R Z6972 u28 28),Z141⟩,⟨Z958,Z4932,Z958,Z958⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5314 u90 90),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2856,(R Z5827 u114 114),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z365 71),(R Z4182 u84 84),Z7220,(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5027,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,(R (R Z5404 u90 90) u114 114),Z2200,Z2200⟩,⟨(R u121 Z3057 121),(R Z6194 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4334,(R Z7512 u28 28),(R u76 Z589 76)⟩,⟨Z1389,(R (R Z5121 u84 84) u114 114),Z1389,Z1389⟩,⟨Z2404,(R Z5593 u100 100),Z2404,Z2404⟩,⟨Z3417,Z6715,Z3417,Z3417⟩⟩,⟨⟨Z758,Z4614,(R (R Z7750 u28 28) u44 44),Z758⟩,⟨(R u1 Z1672 1),Z5221,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),(R (R Z5697 u100 100) u114 114),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3665,Z6831,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z6863,(R u65 Z20 65)⟩,⟨Z808,Z4666,Z808,Z808⟩,⟨(R u102 Z1756 102),Z5268,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z5768 u114 114),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4059 u90 90),(R Z7064 u44 44),(R Z270 u38 38)⟩,⟨(R u93 Z1058 93),Z4956,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2019 71),(R Z5349 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2908,Z5865,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z431 65),Z4235,(R Z7303 u44 44),(R u65 Z431 65)⟩,⟨Z1217,Z5051,Z1217,Z1217⟩,⟨Z2239,Z5439,Z2239,Z2239⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6362 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4448 u114 114),(R Z7584 u44 44),(R u93 Z641 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5164 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2441,(R Z5626 u114 114),Z2441,Z2441⟩,⟨Z3503,Z6745,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z6892,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4715,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u100 100),Z5284,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2766 u125 125),Z5789,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4100 u114 114),(R Z7118 u28 28),(R u7 Z316 7)⟩,⟨Z1105,Z4986,Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R (R Z5376 u90 90) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),Z6018,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4275 u90 90),Z7416,(R Z491 u90 90)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5070 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2310,Z5474,Z2310,Z2310⟩,⟨Z3326,Z6510,Z3326,Z3326⟩⟩,⟨⟨Z687,(R Z4494 u100 100),(R Z7639 u44 44),Z687⟩,⟨Z1585,(R Z5186 u84 84),Z1585,Z1585⟩,⟨Z2487,Z5643,Z2487,Z2487⟩,⟨Z3560,(R Z6783 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R Z6936 u28 28),(R u65 Z69 65)⟩,⟨Z917,(R Z4916 u84 84),Z917,Z917⟩,⟨(R u102 Z1905 102),(R Z5301 u114 114),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2836,Z5815,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R Z4139 u84 84),Z7160,(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5014,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5392 u90 90),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6118,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4300 u90 90),(R Z7464 u44 44),(R u76 Z576 76)⟩,⟨(R Z1365 u28 28),(R Z5089 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z5499,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z6626,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),Z4582,(R Z7727 u44 44),(R u7 Z723 7)⟩,⟨Z1637,(R Z5207 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2551 121),(R Z5678 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,Z6811,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,Z6985,(R Z163 u12 12)⟩,⟨(R Z967 u84 84),Z4936,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1968 102),(R Z5319 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2863,Z5834,Z2863,Z2863⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4189 u90 90),Z7241,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1174 71),Z5033,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2210 u44 44),(R Z5408 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3071,Z6222,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),Z4350,(R Z7522 u28 28),(R u76 Z593 76)⟩,⟨Z1393,(R Z5126 u84 84),Z1393,Z1393⟩,⟨Z2409,(R Z5597 u100 100),Z2409,Z2409⟩,⟨Z3427,(R Z6721 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z783 u12 12),Z4623,(R (R Z7765 u28 28) u44 44),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),Z5239,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),(R Z5702 u100 100),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3708,(R Z6839 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R Z6845 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z791 76),Z4634,(R Z7791 u44 44),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),Z5244,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2648 116),(R Z5707 u100 100),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R Z6998 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R Z4943 u90 90),Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z5324 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2869,(R Z5841 u114 114),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z395 1),Z4203,(R Z7254 u28 28),(R u1 Z395 1)⟩,⟨Z1187,Z5038,Z1187,Z1187⟩,⟨Z2221,(R Z5413 u90 90),Z2221,Z2221⟩,⟨(R u116 Z3106 116),Z6266,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z598 76),Z4363,(R Z7530 u28 28),(R u76 Z598 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5148 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2426,Z5612,Z2426,Z2426⟩,⟨Z3445,Z6728,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z6878 u44 44),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z4675 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,Z5273,Z1770,Z1770⟩,⟨Z2738,(R Z5774 u114 114),Z2738,Z2738⟩⟩,⟨⟨Z290,(R Z4074 u100 100),Z7079,Z290⟩,⟨Z1076,Z4961,Z1076,Z1076⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5355 u90 90) u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u116 Z2917 116),Z5966,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z459,Z4247,Z7370,Z459⟩,⟨(R Z1229 u84 84),Z5056,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2272 76),(R Z5450 u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6406,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4462,(R (R Z7593 u28 28) u44 44),Z654⟩,⟨Z1553,(R Z5171 u84 84),Z1553,Z1553⟩,⟨Z2449,Z5631,Z2449,Z2449⟩,⟨Z3517,Z6757,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,Z6898,(R u1 Z41 1)⟩,⟨Z875,Z4731,Z875,Z875⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5289,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u126 Z2800 126),Z5795,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4110,(R Z7134 u28 28),(R u71 Z321 71)⟩,⟨Z1115,(R Z4993 u100 100),Z1115,Z1115⟩,⟨(R u121 Z2121 121),(R Z5381 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z6050,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4283 u90 90),Z7436,(R Z518 u12 12)⟩,⟨(R u30 Z1293 30),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2321 u61 61),Z5479,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,(R Z6542 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z703 u94 94),(R Z4510 u100 100),(R Z7688 u28 28),(R Z703 u94 94)⟩,⟨(R u93 Z1591 93),(R Z5195 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2503 u128 128),Z5649,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3570,(R Z6789 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,Z6943,(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,Z4922,Z932,Z932⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5306,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2849,Z5820,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z339 7),(R Z4158 u84 84),Z7195,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5020,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,(R (R Z5397 u90 90) u114 114),Z2180,Z2180⟩,⟨(R u57 Z3034 57),Z6142,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4307 u90 90),Z7471,(R u76 Z582 76)⟩,⟨Z1376,(R Z5097 u84 84),Z1376,Z1376⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5505,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3385,(R Z6658 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z4594,(R Z7738 u28 28),(R u71 Z740 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5214,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5685 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z6818,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,Z6850,(R u1 Z13 1)⟩,⟨Z798,Z4647,(R Z7812 u44 44),Z798⟩,⟨Z1714,(R Z5249 u100 100),Z1714,Z1714⟩,⟨Z2658,Z5759,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3939,(R Z7018 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z4947 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5342 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2875,Z5846,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z418 65),Z4215,Z7269,(R u65 Z418 65)⟩,⟨Z1200,(R Z5043 u114 114),Z1200,Z1200⟩,⟨Z2226,(R Z5417 u90 90),Z2226,Z2226⟩,⟨(R u126 Z3205 126),Z6318,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4432,(R Z7548 u44 44),(R Z625 u29 29)⟩,⟨(R u93 Z1490 93),(R Z5153 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2431,Z5616,Z2431,Z2431⟩,⟨Z3470,Z6733,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z6885,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4691 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5277,Z1788,Z1788⟩,⟨(R (R Z2744 u54 54) u61 61),Z5782,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4086,(R Z7097 u28 28),Z294⟩,⟨(R u30 Z1081 30),Z4965,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5359 u90 90) u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u57 Z2940 57),Z5986,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4262 u90 90),Z7400,(R u76 Z467 76)⟩,⟨(R Z1233 u84 84),(R (R Z5061 u84 84) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2280,Z5466,Z2280,Z2280⟩,⟨(R Z3263 u125 125),Z6426,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z663,(R Z4474 u100 100),(R Z7608 u44 44),Z663⟩,⟨(R Z1574 u29 29),(R Z5177 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2453,Z5636,Z2453,Z2453⟩,⟨Z3525,(R Z6769 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z6920,(R u65 Z62 65)⟩,⟨Z884,(R Z4908 u84 84),Z884,Z884⟩,⟨(R Z1894 u38 38),Z5293,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2813 126),Z5800,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4123 u84 84),(R Z7148 u44 44),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R Z4997 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5385 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6070,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4291 u90 90) u114 114),(R Z7446 u28 28),(R u76 Z526 76)⟩,⟨Z1352,(R (R Z5081 u84 84) u90 90),Z1352,Z1352⟩,⟨Z2334,Z5489,Z2334,Z2334⟩,⟨Z3353,(R Z6566 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),Z4560,(R Z7694 u28 28),(R u7 Z710 7)⟩,⟨Z1597,(R Z5200 u90 90),Z1597,Z1597⟩,⟨(R u57 Z2515 57),(R Z5670 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3579,Z6799,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R Z6961 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z4928,Z942,Z942⟩,⟨(R u102 Z1959 102),Z5310,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2853,(R Z5824 u114 114),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z362 71),(R Z4170 u84 84),(R Z7211 u44 44),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z5024,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,(R Z5401 u90 90),Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z6174,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4319,(R Z7502 u28 28),(R u76 Z586 76)⟩,⟨Z1385,(R Z5117 u84 84),Z1385,Z1385⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z5590 u100 100),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3412,Z6706,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),Z4607,(R Z7745 u28 28),(R u71 Z748 71)⟩,⟨Z1659,Z5218,Z1659,Z1659⟩,⟨Z2629,(R Z5692 u100 100),Z2629,Z2629⟩,⟨Z3658,(R Z6825 u44 44),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z6857,(R u1 Z17 1)⟩,⟨(R u76 Z802 76),Z4655,(R Z7829 u44 44),(R u76 Z802 76)⟩,⟨(R Z1734 u38 38),(R Z5254 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),Z5765,(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩⟩,⟨⟨Z247,Z4055,Z7050,Z247⟩,⟨(R u93 Z1051 93),(R Z4951 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5346 u90 90) u114 114),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5852,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4223,Z7293,(R u65 Z427 65)⟩,⟨Z1207,Z5047,Z1207,Z1207⟩,⟨Z2236,Z5435,Z2236,Z2236⟩,⟨Z3231,Z6346,Z3231,Z3231⟩⟩,⟨⟨Z632,Z4440,(R Z7578 u28 28),Z632⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5160 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2438,Z5621,Z2438,Z2438⟩,⟨Z3498,Z6741,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z6889,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4707,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u100 100),Z5281,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2758,Z5786,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4094,Z7106,(R u7 Z306 7)⟩,⟨(R u30 Z1090 30),Z4983,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2086 57),(R Z5373 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6002,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4267 u90 90) u100 100),(R Z7407 u44 44),(R u76 Z479 76)⟩,⟨(R u57 Z1250 57),(R Z5066 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2289 u100 100),Z5470,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3321,(R Z6494 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z682,(R Z4486 u100 100),(R Z7627 u44 44),Z682⟩,⟨(R u93 Z1581 93),(R (R Z5181 u84 84) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5640 u114 114),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3547,Z6780,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,Z6931,(R u65 Z66 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4913 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u102 Z1900 102),Z5297,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2827,Z5807,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4128 u84 84) u90 90),(R Z7154 u44 44),(R u71 Z330 71)⟩,⟨Z1129,(R Z5001 u100 100),Z1129,Z1129⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5389 u90 90),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6102,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z545,(R Z4297 u90 90),(R Z7457 u44 44),Z545⟩,⟨Z1361,(R (R Z5085 u84 84) u90 90),Z1361,Z1361⟩,⟨(R Z2344 u125 125),(R Z5495 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z6602,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z4570,(R Z7708 u44 44),(R u7 Z719 7)⟩,⟨(R u30 Z1608 30),(R Z5204 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2547 121),(R Z5675 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z6808 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z157,Z3864,(R Z6978 u44 44),Z157⟩,⟨Z961,Z4933,Z961,Z961⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5315 u90 90) u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2859,Z5831,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z366 71),(R Z4183 u84 84),(R Z7223 u44 44),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5030 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,(R (R Z5405 u90 90) u114 114),Z2202,Z2202⟩,⟨(R u121 Z3058 121),Z6202,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4338,Z7514,(R u76 Z590 76)⟩,⟨Z1390,(R Z5122 u84 84),Z1390,Z1390⟩,⟨Z2406,(R Z5594 u100 100),Z2406,Z2406⟩,⟨Z3422,Z6716,Z3422,Z3422⟩⟩,⟨⟨Z774,Z4615,(R Z7751 u28 28),Z774⟩,⟨(R u1 Z1674 1),(R Z5235 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2637 u52 52),(R Z5698 u100 100),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3668,Z6832,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z6865 u44 44),(R u65 Z21 65)⟩,⟨Z811,Z4667,Z811,Z811⟩,⟨(R (R Z1762 u100 100) u114 114),Z5269,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),Z5770,(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116)⟩⟩,⟨⟨Z285,(R Z4060 u90 90),Z7065,Z285⟩,⟨(R u93 Z1060 93),Z4957,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),(R Z5350 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z5871,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z436,Z4237,Z7313,Z436⟩,⟨Z1222,Z5052,Z1222,Z1222⟩,⟨Z2240,Z5440,Z2240,Z2240⟩,⟨(R (R Z3235 u61 61) u64 64),Z6370,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4451,(R Z7588 u28 28),(R u93 Z644 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5165 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2443,Z5627,Z2443,Z2443⟩,⟨Z3505,Z6747,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,Z6893,(R u1 Z37 1)⟩,⟨Z859,Z4718,Z859,Z859⟩,⟨Z1817,Z5285,Z1817,Z1817⟩,⟨(R Z2767 u125 125),(R Z5790 u114 114),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4102,Z7120,(R u7 Z317 7)⟩,⟨Z1106,Z4987,Z1106,Z1106⟩,⟨(R u121 Z2112 121),(R Z5377 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2953 121),Z6026,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R Z4278 u90 90),(R Z7419 u44 44),Z493⟩,⟨(R u121 Z1276 121),(R Z5071 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5475 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3327,(R Z6518 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z696,(R Z4495 u100 100),(R Z7644 u28 28),Z696⟩,⟨Z1586,(R Z5189 u84 84),Z1586,Z1586⟩,⟨(R u104 Z2489 104),Z5644,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3564,Z6784,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z6938,(R u65 Z70 65)⟩,⟨Z919,(R Z4918 u84 84),Z919,Z919⟩,⟨Z1911,(R Z5302 u114 114),Z1911,Z1911⟩,⟨Z2838,Z5816,Z2838,Z2838⟩⟩,⟨⟨Z334,(R Z4140 u84 84),(R Z7167 u44 44),Z334⟩,⟨(R u7 Z1139 7),Z5016,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z5393 u90 90),Z2164,Z2164⟩,⟨(R u57 Z3030 57),Z6126,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4303 u90 90),Z7465,(R u76 Z578 76)⟩,⟨Z1369,(R Z5092 u84 84),Z1369,Z1369⟩,⟨(R u126 Z2380 126),Z5500,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z6630,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z4586,Z7731,(R u7 Z725 7)⟩,⟨Z1638,Z5209,Z1638,Z1638⟩,⟨(R Z2556 u114 114),(R Z5679 u100 100),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3642,Z6812,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3880,(R Z6988 u44 44),Z164⟩,⟨(R Z968 u84 84),(R Z4937 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1969 102),(R Z5320 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2864,Z5835,Z2864,Z2864⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4190 u90 90),(R Z7244 u44 44),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1175 71),Z5034,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2212 u44 44),(R Z5409 u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6230,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4351,(R Z7523 u28 28),(R u76 Z594 76)⟩,⟨(R u76 Z1426 76),(R (R Z5129 u84 84) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2411,Z5608,Z2411,Z2411⟩,⟨Z3428,Z6723,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z785 76),(R Z4627 u114 114),(R Z7767 u28 28),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),Z5240,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),(R Z5703 u100 100),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3710,(R Z6840 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R Z6847 u28 28),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),Z4635,(R Z7793 u44 44),(R u76 Z795 76)⟩,⟨(R u65 Z1703 65),Z5245,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),(R Z5755 u114 114),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R Z7000 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R Z4944 u90 90),Z982,Z982⟩,⟨(R u7 Z1993 7),(R Z5325 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2872,(R Z5842 u114 114),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z398 1),(R Z4206 u100 100),Z7265,(R u1 Z398 1)⟩,⟨Z1193,Z5039,Z1193,Z1193⟩,⟨Z2222,(R Z5414 u90 90),Z2222,Z2222⟩,⟨(R u116 Z3117 116),Z6270,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z599,Z4366,Z7532,Z599⟩,⟨(R u93 Z1484 93),(R Z5149 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2428,Z5613,Z2428,Z2428⟩,⟨Z3446,Z6730,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R Z6880 u44 44),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z4679 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1771,Z5274,Z1771,Z1771⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5777 u114 114),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4075 u100 100),(R Z7085 u28 28),(R u102 Z291 102)⟩,⟨Z1077,Z4962,Z1077,Z1077⟩,⟨(R u104 Z2064 104),(R (R Z5356 u90 90) u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2920 104),Z5970,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z460,Z4248,(R Z7379 u44 44),Z460⟩,⟨(R Z1230 u84 84),(R (R Z5057 u84 84) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2274,(R Z5452 u100 100),Z2274,Z2274⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6410 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z655 30),Z4463,(R Z7594 u28 28),(R u30 Z655 30)⟩,⟨Z1558,(R (R Z5172 u84 84) u114 114),Z1558,Z1558⟩,⟨Z2450,(R Z5632 u114 114),Z2450,Z2450⟩,⟨Z3519,(R Z6760 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,Z6900,(R u1 Z42 1)⟩,⟨Z877,(R Z4904 u84 84),Z877,Z877⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5290,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z5796 u114 114),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4114,Z7138,(R u71 Z322 71)⟩,⟨Z1118,(R Z4994 u100 100),Z1118,Z1118⟩,⟨(R u121 Z2123 121),(R Z5382 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z6058,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,(R Z4286 u90 90),Z7437,Z519⟩,⟨(R u30 Z1305 30),(R (R Z5078 u84 84) u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2323,Z5480,Z2323,Z2323⟩,⟨Z3341,(R Z6546 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z704 u94 94),Z4554,(R Z7689 u28 28),(R Z704 u94 94)⟩,⟨(R u93 Z1592 93),(R (R Z5196 u90 90) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2507,Z5651,Z2507,Z2507⟩,⟨Z3572,Z6794,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R Z6949 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4924,Z935,Z935⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5307,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2850,Z5821,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z340 7),(R Z4162 u84 84),(R Z7198 u44 44),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5021,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2183,(R Z5398 u90 90),Z2183,Z2183⟩,⟨(R u121 Z3045 121),(R Z6154 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4308 u90 90),(R Z7483 u44 44),(R u76 Z583 76)⟩,⟨Z1379,(R Z5098 u84 84),Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z5507,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z6662,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z4595,(R Z7741 u28 28),(R u71 Z742 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5215,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5686 u100 100),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z6819 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R Z6852 u44 44),(R u1 Z14 1)⟩,⟨Z799,(R Z4650 u114 114),(R Z7814 u44 44),Z799⟩,⟨Z1720,(R Z5250 u100 100),Z1720,Z1720⟩,⟨Z2665,(R Z5762 u114 114),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3947,(R Z7031 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1044 u29 29),(R Z4948 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5343 u90 90),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2876,Z5848,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z421 65),Z4220,(R Z7274 u44 44),(R u65 Z421 65)⟩,⟨Z1203,(R Z5044 u114 114),Z1203,Z1203⟩,⟨Z2230,(R Z5431 u100 100),Z2230,Z2230⟩,⟨(R u126 Z3207 126),Z6322,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z628 93),Z4434,(R Z7561 u44 44),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5156 u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2433,Z5617,Z2433,Z2433⟩,⟨Z3471,Z6735,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z6886,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4695,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5278,Z1790,Z1790⟩,⟨Z2746,Z5783,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z302 7),Z4087,Z7099,(R u7 Z302 7)⟩,⟨Z1082,(R Z4979 u100 100),Z1082,Z1082⟩,⟨(R u104 Z2076 104),(R (R Z5360 u90 90) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2945 57),(R Z5990 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4263 u90 90),(R Z7401 u28 28),(R u76 Z470 76)⟩,⟨(R Z1234 u84 84),(R Z5063 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2281 76),(R Z5467 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3317,(R Z6434 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u30 Z664 30),(R Z4478 u100 100),Z7611,(R u30 Z664 30)⟩,⟨(R Z1577 u29 29),(R (R Z5178 u84 84) u114 114),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2454,Z5637,Z2454,Z2454⟩,⟨Z3534,Z6773,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,Z6924,(R u65 Z63 65)⟩,⟨Z885,(R (R Z4909 u84 84) u100 100),Z885,Z885⟩,⟨Z1897,Z5294,Z1897,Z1897⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5801,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4124 u84 84),Z7149,(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z4998 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2131,(R Z5386 u90 90),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6074,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4292 u90 90) u114 114),(R (R Z7449 u28 28) u44 44),(R u76 Z529 76)⟩,⟨Z1353,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1353,Z1353⟩,⟨Z2336,Z5491,Z2336,Z2336⟩,⟨Z3355,Z6570,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),Z4562,(R Z7696 u28 28),(R u7 Z713 7)⟩,⟨Z1598,(R Z5201 u90 90),Z1598,Z1598⟩,⟨(R u57 Z2516 57),(R Z5672 u100 100),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3606,(R Z6802 u44 44),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,Z6963,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4929,Z943,Z943⟩,⟨(R u102 Z1960 102),Z5311,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2854,(R Z5825 u114 114),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),(R Z4172 u84 84),(R Z7217 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z5025,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2188,(R Z5402 u90 90),Z2188,Z2188⟩,⟨(R u121 Z3055 121),Z6182,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4322 u100 100),Z7505,(R u76 Z587 76)⟩,⟨Z1387,(R Z5118 u84 84),Z1387,Z1387⟩,⟨Z2401,(R Z5591 u100 100),Z2401,Z2401⟩,⟨Z3413,Z6713,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),Z4610,(R Z7747 u28 28),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5219,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R (R Z5695 u100 100) u114 114),Z2632,Z2632⟩,⟨Z3661,(R Z6829 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z6859 u44 44),(R u1 Z18 1)⟩,⟨(R u76 Z803 76),Z4656,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1735 u38 38),(R Z5256 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),Z5766,(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116)⟩⟩,⟨⟨Z268,(R Z4057 u90 90),Z7060,Z268⟩,⟨(R u93 Z1054 93),Z4953,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2016 71),(R Z5347 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5856 u114 114),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4230 u114 114),Z7299,(R u65 Z428 65)⟩,⟨Z1210,Z5048,Z1210,Z1210⟩,⟨Z2237,(R Z5437 u114 114),Z2237,Z2237⟩,⟨(R (R Z3232 u61 61) u64 64),Z6350,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4443,Z7580,(R u93 Z635 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5161 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2439,Z5622,Z2439,Z2439⟩,⟨Z3500,Z6742,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z6890,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z4711,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),Z5282,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2761,Z5787,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),(R Z4098 u114 114),Z7110,(R u7 Z314 7)⟩,⟨(R Z1099 u54 54),Z4984,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2089 57),(R Z5374 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6006,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4268 u90 90) u100 100),(R Z7413 u28 28),(R u76 Z481 76)⟩,⟨(R u57 Z1251 57),(R Z5068 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2295,Z5472,Z2295,Z2295⟩,⟨Z3323,Z6502,Z3323,Z3323⟩⟩,⟨⟨Z683,(R Z4487 u100 100),(R Z7629 u44 44),Z683⟩,⟨(R u93 Z1582 93),(R (R Z5182 u84 84) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2482 104),(R Z5641 u114 114),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3550,Z6781,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,Z6932,(R u65 Z67 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4914 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u102 Z1902 102),(R Z5298 u114 114),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2830,Z5808,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z331 71),(R Z4130 u84 84),Z7155,(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5012,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5390 u90 90),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6110,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4298 u90 90),Z7458,(R u76 Z573 76)⟩,⟨(R Z1363 u28 28),(R (R Z5086 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),(R Z5496 u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,(R Z6614 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4571,Z7709,(R u7 Z720 7)⟩,⟨Z1614,(R Z5205 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z5676 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z6809,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3866,(R Z6982 u28 28),Z160⟩,⟨(R Z964 u84 84),Z4934,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5317 u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2860,Z5832,Z2860,Z2860⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4186 u84 84),Z7224,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1171 71),Z5031,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R (R Z5406 u90 90) u114 114),Z2204,Z2204⟩,⟨(R u121 Z3059 121),Z6206,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4339,Z7515,(R u76 Z591 76)⟩,⟨Z1391,(R Z5123 u84 84),Z1391,Z1391⟩,⟨Z2407,(R Z5595 u100 100),Z2407,Z2407⟩,⟨Z3424,Z6718,Z3424,Z3424⟩⟩,⟨⟨(R Z779 u12 12),Z4618,(R Z7753 u28 28),(R Z779 u12 12)⟩,⟨(R u1 Z1675 1),Z5237,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2638 u52 52),(R Z5699 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3670,Z6833,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z6866,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4670,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5270,Z1765,Z1765⟩,⟨Z2719,Z5771,Z2719,Z2719⟩⟩,⟨⟨Z287,Z4062,Z7074,Z287⟩,⟨(R u93 Z1064 93),Z4958,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2022 71),(R Z5351 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2911 116),Z5954,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z440,Z4238,(R Z7322 u28 28),Z440⟩,⟨Z1223,Z5053,Z1223,Z1223⟩,⟨Z2241,Z5442,Z2241,Z2241⟩,⟨Z3254,Z6374,Z3254,Z3254⟩⟩,⟨⟨Z647,Z4455,(R Z7589 u28 28),Z647⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5168 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2444,Z5628,Z2444,Z2444⟩,⟨Z3506,Z6748,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,Z6894,(R u1 Z38 1)⟩,⟨Z864,Z4722,Z864,Z864⟩,⟨Z1822,(R Z5286 u114 114),Z1822,Z1822⟩,⟨(R Z2769 u125 125),Z5791,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4103,Z7121,(R u71 Z318 71)⟩,⟨Z1108,Z4988,Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R Z5378 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z6030,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z509,(R Z4279 u90 90),Z7420,Z509⟩,⟨(R u121 Z1277 121),(R Z5072 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5476,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,Z6522,Z3328,Z3328⟩⟩,⟨⟨(R Z699 u94 94),(R Z4498 u100 100),(R Z7645 u28 28),(R Z699 u94 94)⟩,⟨Z1588,(R Z5190 u84 84),Z1588,Z1588⟩,⟨(R u104 Z2491 104),Z5646,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3566,Z6785,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z6939,(R u65 Z71 65)⟩,⟨Z922,(R Z4919 u84 84),Z922,Z922⟩,⟨Z1914,Z5303,Z1914,Z1914⟩,⟨Z2842,(R Z5817 u114 114),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4142 u84 84) u100 100),Z7180,(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5017,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,(R Z5394 u90 90),Z2166,Z2166⟩,⟨(R u57 Z3031 57),(R Z6130 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4304 u90 90),Z7467,(R u76 Z579 76)⟩,⟨Z1372,(R Z5093 u84 84),Z1372,Z1372⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5502,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3380,(R Z6638 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),Z4587,(R Z7733 u28 28),(R u71 Z733 71)⟩,⟨Z1640,(R Z5210 u100 100),Z1640,Z1640⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5680 u100 100),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z6814 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3881,(R Z6993 u28 28),(R Z166 u12 12)⟩,⟨Z969,(R Z4939 u90 90),Z969,Z969⟩,⟨(R u102 Z1975 102),(R (R Z5321 u90 90) u114 114),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2865,Z5836,Z2865,Z2865⟩⟩,⟨⟨Z387,(R Z4191 u90 90),(R Z7249 u28 28),Z387⟩,⟨Z1177,Z5035,Z1177,Z1177⟩,⟨(R Z2213 u44 44),(R Z5410 u90 90),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6246,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4352,(R Z7524 u28 28),(R u76 Z595 76)⟩,⟨Z1427,(R (R Z5134 u84 84) u100 100),Z1427,Z1427⟩,⟨Z2413,Z5609,Z2413,Z2413⟩,⟨Z3430,Z6724,Z3430,Z3430⟩⟩,⟨⟨Z787,(R Z4628 u114 114),(R Z7772 u44 44),Z787⟩,⟨(R u65 Z1695 65),(R Z5241 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),(R Z5704 u100 100),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3712,(R Z6841 u28 28),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z6848,(R u1 Z7 1)⟩,⟨(R u76 Z796 76),Z4643,(R Z7799 u44 44),(R u76 Z796 76)⟩,⟨(R u65 Z1704 65),Z5246,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z5756,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3899,Z7009,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4945 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5326 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2873,Z5843,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z404 1),(R Z4208 u100 100),Z7266,(R u1 Z404 1)⟩,⟨Z1195,Z5040,Z1195,Z1195⟩,⟨Z2223,(R Z5415 u90 90),Z2223,Z2223⟩,⟨(R Z3120 u128 128),Z6306,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4422 u100 100),(R Z7535 u44 44),(R Z620 u29 29)⟩,⟨(R u93 Z1485 93),(R Z5150 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2429,Z5614,Z2429,Z2429⟩,⟨Z3447,Z6731,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,Z6882,(R u65 Z27 65)⟩,⟨(R u1 Z828 1),(R Z4683 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1773,Z5275,Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5778 u114 114),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4076 u100 100),Z7088,(R u102 Z292 102)⟩,⟨(R u30 Z1078 30),Z4963,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R (R Z5357 u90 90) u100 100) u114 114),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z5974,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R Z461 u12 12),Z4250,(R Z7392 u44 44),(R Z461 u12 12)⟩,⟨(R Z1231 u84 84),(R Z5058 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2275 76),(R Z5453 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6418,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4466,(R Z7596 u28 28),Z657⟩,⟨Z1560,(R Z5173 u84 84),Z1560,Z1560⟩,⟨Z2451,Z5633,Z2451,Z2451⟩,⟨Z3521,Z6761,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,Z6909,(R u1 Z44 1)⟩,⟨Z879,(R (R Z4905 u84 84) u90 90),Z879,Z879⟩,⟨Z1871,Z5291,Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z5797,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4115,Z7145,(R u71 Z324 71)⟩,⟨Z1121,(R Z4995 u100 100),Z1121,Z1121⟩,⟨(R u121 Z2125 121),(R Z5383 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),(R Z6062 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4288 u90 90),(R Z7440 u44 44),(R u76 Z522 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5079 u84 84) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2325,(R Z5482 u114 114),Z2325,Z2325⟩,⟨Z3351,(R (R Z6554 u28 28) u44 44),Z3351,Z3351⟩⟩,⟨⟨Z705,Z4555,(R Z7690 u28 28),Z705⟩,⟨(R u93 Z1594 93),(R Z5198 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2509 57),Z5652,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z6795,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,Z6952,(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,(R Z4925 u100 100),Z938,Z938⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5308,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2851,Z5822,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4166 u84 84) u114 114),(R Z7205 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5022,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,(R Z5399 u90 90),Z2185,Z2185⟩,⟨(R u121 Z3046 121),Z6158,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4310 u90 90),(R Z7491 u28 28),(R u76 Z584 76)⟩,⟨Z1381,(R Z5101 u84 84),Z1381,Z1381⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5588 u100 100),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3388,(R Z6690 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z4602,(R Z7742 u28 28),(R u71 Z745 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5216 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2613,(R (R Z5687 u100 100) u114 114),Z2613,Z2613⟩,⟨Z3653,Z6822,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z6853,(R u1 Z15 1)⟩,⟨Z800,(R Z4651 u114 114),(R Z7819 u44 44),Z800⟩,⟨Z1726,(R Z5251 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2697 116),Z5763,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,Z7045,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z4949 u90 90),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5344 u90 90),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2877,Z5849,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z422 65),Z4221,Z7275,(R u65 Z422 65)⟩,⟨Z1205,(R Z5045 u114 114),Z1205,Z1205⟩,⟨Z2232,Z5433,Z2232,Z2232⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6334 u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z629,Z4435,(R Z7563 u44 44),Z629⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5158 u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2435,(R Z5619 u114 114),Z2435,Z2435⟩,⟨Z3472,Z6737,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z6887,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5279 u114 114),Z1791,Z1791⟩,⟨Z2748,Z5784,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z304 7),Z4090,Z7100,(R u7 Z304 7)⟩,⟨(R u30 Z1087 30),Z4981,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5361 u90 90) u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u57 Z2946 57),Z5994,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,(R Z4264 u90 90),Z7402,Z473⟩,⟨Z1235,(R Z5064 u84 84),Z1235,Z1235⟩,⟨(R u76 Z2284 76),Z5468,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3318,Z6438,Z3318,Z3318⟩⟩,⟨⟨Z679,(R Z4480 u100 100),(R Z7614 u44 44),Z679⟩,⟨Z1578,(R (R Z5179 u84 84) u114 114),Z1578,Z1578⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5638 u114 114),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3545,(R Z6775 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,Z6925,(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4911 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1898 102),Z5295,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2825,(R Z5802 u114 114),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4126 u84 84) u90 90),Z7151,(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z4999 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z5387 u90 90),Z2136,Z2136⟩,⟨Z3018,(R Z6086 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z531,(R Z4295 u90 90),Z7453,Z531⟩,⟨Z1355,(R (R Z5083 u84 84) u90 90),Z1355,Z1355⟩,⟨Z2339,Z5493,Z2339,Z2339⟩,⟨Z3357,Z6574,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),Z4564,(R Z7701 u44 44),(R u7 Z714 7)⟩,⟨Z1604,(R (R Z5202 u90 90) u114 114),Z1604,Z1604⟩,⟨(R u57 Z2518 57),(R Z5673 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z6806,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,Z6964,(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,(R Z4931 u114 114),Z956,Z956⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5312,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2855,(R Z5826 u114 114),Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4176 u84 84),Z7219,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1165 71),Z5026,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R (R Z5403 u90 90) u114 114),Z2189,Z2189⟩,⟨(R u121 Z3056 121),Z6190,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4330,(R Z7508 u44 44),(R u76 Z588 76)⟩,⟨Z1388,(R Z5119 u84 84),Z1388,Z1388⟩,⟨Z2402,(R (R Z5592 u100 100) u114 114),Z2402,Z2402⟩,⟨Z3415,Z6714,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),Z4612,(R Z7748 u28 28),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5220,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),(R (R Z5696 u100 100) u114 114),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,Z6830,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z6860,(R u65 Z19 65)⟩,⟨Z804,Z4659,Z804,Z804⟩,⟨(R u102 Z1743 102),(R Z5257 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),Z5767,(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4058 u90 90),Z7061,(R Z269 u38 38)⟩,⟨Z1056,(R Z4954 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2018 71),(R Z5348 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z5859 u114 114),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4231 u114 114),Z7300,(R u65 Z430 65)⟩,⟨Z1212,Z5050,Z1212,Z1212⟩,⟨Z2238,Z5438,Z2238,Z2238⟩,⟨(R (R Z3233 u61 61) u64 64),Z6358,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4447 u114 114),Z7581,(R u93 Z637 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5162 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2440,Z5625,Z2440,Z2440⟩,⟨Z3501,(R Z6744 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3789,(R Z6891 u28 28),Z35⟩,⟨(R u65 Z854 65),Z4714,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u100 100),Z5283,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2764,Z5788,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),(R Z4099 u114 114),Z7115,(R u7 Z315 7)⟩,⟨Z1103,(R Z4985 u114 114),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R Z5375 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2951 121),(R Z6014 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z484,(R Z4274 u90 90),Z7415,Z484⟩,⟨(R Z1256 u29 29),(R Z5069 u84 84),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2306,Z5473,Z2306,Z2306⟩,⟨Z3324,Z6506,Z3324,Z3324⟩⟩,⟨⟨Z685,(R (R Z4490 u100 100) u114 114),(R Z7633 u28 28),Z685⟩,⟨(R u93 Z1583 93),(R Z5183 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 Z2485 104),(R Z5642 u114 114),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3559,Z6782,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z6935,(R u65 Z68 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4915 u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u102 Z1903 102),(R Z5299 u114 114),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2832,Z5810,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),(R Z4131 u84 84),Z7157,(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5013,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5391 u90 90) u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6114,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4299 u90 90),Z7461,(R u76 Z575 76)⟩,⟨(R Z1364 u28 28),(R (R Z5087 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),(R Z5498 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z6618,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),Z4575,(R Z7714 u44 44),(R u7 Z722 7)⟩,⟨(R u30 Z1620 30),(R Z5206 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2550 121),(R Z5677 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,Z6810,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,Z6984,(R Z162 u12 12)⟩,⟨(R Z966 u84 84),Z4935,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5318 u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2862,Z5833,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z368 71),(R Z4187 u84 84),Z7240,(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5032,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R (R Z5407 u90 90) u114 114),Z2207,Z2207⟩,⟨(R u121 Z3060 121),(R Z6218 u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4347 u114 114),(R Z7518 u44 44),(R u76 Z592 76)⟩,⟨Z1392,(R Z5124 u84 84),Z1392,Z1392⟩,⟨Z2408,(R Z5596 u100 100),Z2408,Z2408⟩,⟨Z3425,Z6720,Z3425,Z3425⟩⟩,⟨⟨(R Z780 u12 12),Z4619,(R (R Z7763 u28 28) u44 44),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),Z5238,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),(R Z5701 u100 100),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3707,(R Z6835 u44 44),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z6870 u44 44),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4671,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R Z5271 u114 114),Z1767,Z1767⟩,⟨Z2731,Z5772,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z288 102),Z4070,Z7075,(R u102 Z288 102)⟩,⟨(R u93 Z1067 93),Z4959,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2023 71),(R (R Z5353 u90 90) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2914 104),Z5958,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z447,Z4239,(R Z7354 u28 28),Z447⟩,⟨Z1224,Z5054,Z1224,Z1224⟩,⟨Z2269,(R Z5445 u100 100),Z2269,Z2269⟩,⟨Z3256,(R Z6386 u44 44),Z3256,Z3256⟩⟩,⟨⟨Z652,Z4456,(R Z7590 u28 28),Z652⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5169 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2446,Z5629,Z2446,Z2446⟩,⟨Z3509,Z6749,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z6895,(R u1 Z39 1)⟩,⟨Z868,Z4723,Z868,Z868⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5287,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R Z2770 u125 125),Z5793,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4106,(R Z7129 u28 28),(R u71 Z319 71)⟩,⟨Z1109,Z4989,Z1109,Z1109⟩,⟨(R u121 Z2117 121),(R Z5379 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6034,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4281 u90 90),Z7427,(R Z514 u12 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5073 u84 84) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5477,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3335,Z6530,Z3335,Z3335⟩⟩,⟨⟨(R Z701 u94 94),(R Z4506 u100 100),(R Z7663 u44 44),(R Z701 u94 94)⟩,⟨Z1589,(R Z5191 u84 84),Z1589,Z1589⟩,⟨(R u104 Z2495 104),Z5647,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3568,Z6786,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z6940,Z88⟩,⟨Z926,(R Z4920 u84 84),Z926,Z926⟩,⟨Z1923,Z5304,Z1923,Z1923⟩,⟨Z2843,Z5818,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R Z4150 u84 84),Z7181,(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5018,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z5395 u90 90),Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z6134,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4305 u90 90),Z7468,(R u76 Z580 76)⟩,⟨Z1373,(R Z5095 u84 84),Z1373,Z1373⟩,⟨(R u126 Z2384 126),Z5503,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z6642,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),Z4590,(R Z7734 u28 28),(R u71 Z736 71)⟩,⟨Z1649,Z5212,Z1649,Z1649⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5681 u100 100) u114 114),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,Z6815,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3882,(R Z6994 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z971,(R (R Z4940 u90 90) u100 100),Z971,Z971⟩,⟨Z1977,(R Z5322 u90 90),Z1977,Z1977⟩,⟨Z2866,Z5837,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z389 1),(R Z4192 u90 90),(R Z7250 u28 28),(R u1 Z389 1)⟩,⟨Z1182,(R Z5036 u114 114),Z1182,Z1182⟩,⟨Z2217,(R Z5411 u90 90),Z2217,Z2217⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6258,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4360,(R (R Z7527 u28 28) u44 44),(R u76 Z596 76)⟩,⟨(R u76 Z1430 76),(R (R Z5136 u84 84) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2420,Z5610,Z2420,Z2420⟩,⟨Z3441,Z6725,Z3441,Z3441⟩⟩,⟨⟨Z788,Z4630,Z7773,Z788⟩,⟨(R u65 Z1698 65),Z5242,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),(R Z5705 u100 100),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3713,(R Z6842 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39697 ok39697)
