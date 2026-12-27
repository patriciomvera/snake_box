import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s38867 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 7231916387398939181068) (lf 155653)) (node (lf 2080595991) (lf 981879286967664664) (lf 936856486981271620) (lf 2080595991)) (node (lf 136902151184537) (lf 8412580087702768582708) (lf 136902151184537) (lf 136902151184537)) (node (lf 192420910841886) (lf 139654620708948) (lf 192420910841886) (lf 192420910841886))) (node (node (lf 106507) (lf 102264783069208) (lf 7674638249566820237332) (lf 106507)) (node (lf 10773348923200854310916) (lf 128657491427352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1008926175513018422) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 108861718052886) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940553) (lf 1080962874132037643) (lf 7969885235038023893014) (lf 14026940553)) (node (lf 8633913990596238000266) (lf 1144019868937879580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495237412451287052) (lf 105558754000960) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 7453115184498247565320) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929301) (lf 14630420491) (lf 828755800930730020) (lf 88520954929301)) (node (lf 132504104607889) (lf 1008908582655885356) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 1080987063388209224) (lf 1728707) (lf 1728707)) (node (lf 3490073) (lf 909828288926007304) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3162463) (lf 5903633724897170210836) (lf 1597575)) (node (lf 1318945) (lf 9150395792063801491480) (lf 7674737351848366751806) (lf 1318945)) (node (lf 1432179319744348190) (lf 8265060178308352278580) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1843297) (lf 139654084640880) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 1080947480969019403) (lf 7453376399873705295892) (lf 95118293049477)) (node (lf 125906229436549) (lf 139653681446936) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 139650863153216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040049) (lf 104464611000356) (lf 2040049) (lf 2040049))) (node (node (lf 14161240211) (lf 112162668904459) (lf 828755800259641370) (lf 14161240211)) (node (lf 96768634470564) (lf 9150503880653881835548) (lf 96768634470564) (lf 96768634470564)) (node (lf 6376005711) (lf 1008911876090396736) (lf 6376005711) (lf 6376005711)) (node (lf 25233924184) (lf 828744803935240200) (lf 25233924184) (lf 25233924184))) (node (node (lf 119309428072601) (lf 136354072682616) (lf 8191291207615796346916) (lf 119309428072601)) (node (lf 169328347742228) (lf 139649520042028) (lf 169328347742228) (lf 169328347742228)) (node (lf 14564253847) (lf 128656551346252) (lf 14564253847) (lf 14564253847)) (node (lf 3195173) (lf 7674737322161552801800) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 8191048004439824875540) (lf 4630814725)) (node (lf 106113677893785) (lf 8265006119719660945432) (lf 8781623065464292442182) (lf 106113677893785)) (node (lf 140200551833759) (lf 1080983769416859700) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101206689) (lf 139653682069604) (lf 15101206689) (lf 15101206689))) (node (node (lf 1187979) (lf 1008892084880637963) (lf 7674566193072293806102) (lf 1187979)) (node (lf 11879637157) (lf 810733699665920028) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 1117004870257147980) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192090831) (lf 104465416306736) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 810733705035423890) (lf 105558753935371) (lf 7010501426313609642016) (lf 810733705035423890)) (node (lf 16040468655) (lf 1053965468576776220) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 9150593972437638709312) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7305631303900850290696) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 128658162089995) (lf 7969930279830390702118) (lf 6862900449933387776138)) (node (lf 101717107957911) (lf 1026940573351444524) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 9150611993433217990732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178801) (lf 7674512144379207122956) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3219847) (lf 8191093040436098662420) (lf 581639)) (node (lf 2886000675) (lf 981896879153971224) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 102266795786294) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848296484) (lf 81373255860236) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1140957193) (lf 1008900880973791243) (lf 7305703369191469744150) (lf 1140957193)) (node (lf 1450121) (lf 102265051054108) (lf 1450121) (lf 1450121)) (node (lf 129207314800843) (lf 128657894359136) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762097385646) (lf 118760409858116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985488019) (lf 125353386082376) (lf 936849888300892192) (lf 100615985488019)) (node (lf 11216124835161333678096) (lf 837768498280562732) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901283135817486237712) (lf 139651667558472) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 7453232278088559411208) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 837755302798655512) (lf 972878686393663536) (lf 88521223397525)) (node (lf 12416639157) (lf 8412535051706494795828) (lf 12416639157) (lf 12416639157)) (node (lf 14698569883) (lf 1026943867054456916) (lf 14698569883) (lf 14698569883)) (node (lf 3277119) (lf 6493974566855176880140) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 891813890684928012) (lf 286731)) (node (lf 6375596055) (lf 9150359763266782461976) (lf 936857586492899398) (lf 6375596055)) (node (lf 105015911276699) (lf 1144019870548492340) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114603743) (lf 1117015867520909408) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155211) (lf 918817895927611416) (lf 909828289731313684) (lf 1155211)) (node (lf 15369281699) (lf 8412724187497681911832) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 1053965470321606710) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 93468823470106) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7674638256168252833928) (lf 139650057461812) (lf 8191291199919214952470) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 1008892084880998428) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 128655745941568) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114800375) (lf 5682263782215928414216) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929289) (lf 15704162315) (lf 7969786163542802956324) (lf 88520954929289)) (node (lf 12148170915) (lf 1116994973712973868) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1117018059967332424) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 1071957875511640072) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3408225) (lf 828744804740546580) (lf 1335443)) (node (lf 53330676293661) (lf 102264782520344) (lf 7674737355146901635140) (lf 53330676293661)) (node (lf 140200686117051) (lf 9150503893848021368884) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457315872) (lf 9150612004428334268512) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 7526974222789667537028) (lf 774704900767711243) (lf 8781541973183208931348) (lf 7526974222789667537028)) (node (lf 56628540203047) (lf 837764099160244252) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 123157785346120) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411765419) (lf 96768163708966) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29139004497941) (lf 14631256203) (lf 909828290133966874) (lf 29139004497941)) (node (lf 1433647) (lf 1026906483659014172) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1080969471202066496) (lf 7449731147) (lf 7449731147)) (node (lf 16711884985) (lf 7969669054559328321544) (lf 16711884985) (lf 16711884985))) (node (node (lf 7969822186296669536392) (lf 17047437323) (lf 891813892429758502) (lf 7969822186296669536392)) (node (lf 101167217918116) (lf 1053954474534076460) (lf 101167217918116) (lf 101167217918116)) (node (lf 14161600663) (lf 1008926176989413452) (lf 14161600663) (lf 14161600663)) (node (lf 3211559) (lf 7969903241739952013320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 828750302298767380) (lf 13221568645)) (node (lf 123705863905425) (lf 9150449835259330035736) (lf 123705863905425) (lf 123705863905425)) (node (lf 9371810785588751483038) (lf 1053965470187388980) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772459235) (lf 1117021365884354662) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695889) (lf 128653329661963) (lf 6493992586751244533782) (lf 1695889)) (node (lf 12416589991) (lf 8264952078723155656732) (lf 12416589991) (lf 12416589991)) (node (lf 44535120437257) (lf 125356808634452) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 118759067680816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 128655745875979) (lf 6494001599448057430048) (lf 1237015)) (node (lf 12819226791) (lf 8486529180390187106332) (lf 12819226791) (lf 12819226791)) (node (lf 44535523156041) (lf 9150611986836148224064) (lf 44535523156041) (lf 44535523156041)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 1117018059967332363) (lf 7969786166841337839658) (lf 8043618172539877081226)) (node (lf 105015642841255) (lf 139652607868972) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769417) (lf 1080992567120494668) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 6493929530858903093260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 100064618266635) (lf 7305658332095684329492) (lf 1630343)) (node (lf 11476983971) (lf 8855355973274968883224) (lf 11476983971) (lf 11476983971)) (node (lf 106115624206496) (lf 1026922981836488758) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789605) (lf 114358605185036) (lf 15369789605) (lf 15369789605))) (node (node (lf 2214731785) (lf 139649519812619) (lf 891813891356016662) (lf 2214731785)) (node (lf 10994466657705893576714) (lf 128655343976476) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478226456714) (lf 128658162794596) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317723713616) (lf 122059750096976) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1253401) (lf 136347495497739) (lf 7305766425083811184672) (lf 1253401)) (node (lf 12953460911) (lf 8264952087519248678956) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353743) (lf 15704162376) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211535) (lf 828755799051681800) (lf 3211535) (lf 3211535))) (node (node (lf 10537361557) (lf 8264843990133075312664) (lf 7969876242132420296752) (lf 10537361557)) (node (lf 106115288719513) (lf 102266661666868) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 139653009899604) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440961) (lf 7453205258689818394636) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 1071957875780075532) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 810731500642664472) (lf 936859785516154954) (lf 12819112095)) (node (lf 104466155454618) (lf 1008905279020531764) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070927) (lf 1117018066544164964) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155085) (lf 119856969080856) (lf 7305766418486741418004) (lf 1155085)) (node (lf 11611185285) (lf 9150593950447406153752) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 105565599105088) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175128805) (lf 130852219371546) (lf 16175128805) (lf 16175128805))) (node (node (lf 10134659219) (lf 128655074705415) (lf 828750302701420570) (lf 10134659219)) (node (lf 1351106279510458404) (lf 1116978477548503068) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432133) (lf 918839882737614912) (lf 14027432133) (lf 14027432133)) (node (lf 2089207) (lf 828743704423596040) (lf 2089207) (lf 2089207))) (node (node (lf 119309428007063) (lf 17046757460) (lf 972878685588357156) (lf 119309428007063)) (node (lf 12282388627) (lf 1053947877464211500) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 17047568456) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3440925) (lf 7969849198544423469064) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3539297) (lf 7969669061156398088212) (lf 872488965)) (node (lf 87046201075363972919787536) (lf 1008908581313708056) (lf 8191264203610218119236) (lf 87046201075363972919787536)) (node (lf 140200686117039) (lf 1026919677798547508) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321433) (lf 1080992568462671968) (lf 15101321433) (lf 15101321433))) (node (node (lf 139275) (lf 102265051504668) (lf 8781587009179482718228) (lf 139275)) (node (lf 88859811120685952352403462) (lf 981879287236100124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 136351925076040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129207784521898) (lf 130853024677926) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 83418980732527781374738436) (lf 15704997899) (lf 7305793443383040573466) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 139648446398492) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1026940574693621824) (lf 14027448523) (lf 14027448523)) (node (lf 140203773386943) (lf 7231817306008113594376) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404098780955983101962) (lf 128657893621771) (lf 7305793449980110340134) (lf 10404098780955983101962)) (node (lf 101167217803412) (lf 119858310840364) (lf 101167217803412) (lf 101167217803412)) (node (lf 999917878626533526) (lf 1117012568046501964) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3162411) (lf 8781623031379431981064) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 7969714097152671875092) (lf 11074183301)) (node (lf 8264866511433774596240) (lf 119856968564760) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738356162593) (lf 8855464075059188760628) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 1144050660901060720) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 810742494416699403) (lf 828753600967917590) (lf 1302663)) (node (lf 1368201) (lf 9150395794262824747036) (lf 1368201) (lf 1368201)) (node (lf 12101460473106039078920) (lf 17047175252) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203773485263) (lf 13557497930) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10256524826167014998022) (lf 112159514787912) (lf 7674593220167616217120) (lf 10256524826167014998022)) (node (lf 1450033) (lf 1144039660147474460) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 9150666030031676768320) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 7674584199774221926408) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 131957099724811) (lf 972878685991010346) (lf 15944730714125)) (node (lf 135802505322647) (lf 1144037462197927980) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 1144046260438564940) (lf 16711950553) (lf 16711950553)) (node (lf 3473717) (lf 7674521151578461880332) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9739988966106397196292) (lf 123154362793995) (lf 8781397857995132813332) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 1008889885857841176) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 8265006136212335362102) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 107762072190996) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 864790088797028363) (lf 7305766419586253045782) (lf 5436088337)) (node (lf 102815948431523) (lf 864776895194464284) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 1117019163908309094) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194321) (lf 5903588682303826657288) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143619768329) (lf 119860458258443) (lf 8191237162221244547104) (lf 18143619768329)) (node (lf 11879686289) (lf 1144013272941756460) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353681) (lf 123159932829768) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326223) (lf 828759097586614280) (lf 3326223) (lf 3326223))) (node (node (lf 10805813389) (lf 9150287705672744402968) (lf 8191246178216592326704) (lf 10805813389)) (node (lf 12953526453) (lf 128655344173108) (lf 12953526453) (lf 12953526453)) (node (lf 1794253) (lf 139653278367828) (lf 1794253) (lf 1794253)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 7674737324360576057356) (lf 1335429)) (node (lf 14966579355) (lf 8264952076524132401176) (lf 999917876880851032) (lf 14966579355)) (node (lf 35738356211759) (lf 1116991671688036404) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612319) (lf 131957100593264) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 81000834017446539126980612) (lf 1026904286984699928) (lf 7674728321559367811092) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 9150611964845915668504) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 1008911882130292800) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974503) (lf 108862389141536) (lf 1974503) (lf 1974503))) (node (node (lf 10403111059) (lf 105565599039499) (lf 7969714100451206758426) (lf 10403111059)) (node (lf 97318390292621) (lf 8265060165114212745244) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 1053954475876253760) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023607) (lf 7674512142180183867400) (lf 2023607) (lf 2023607))) (node (node (lf 119307280490633) (lf 125358956118027) (lf 7674737337554715590692) (lf 119307280490633)) (node (lf 1482805) (lf 119858310742060) (lf 1482805) (lf 1482805)) (node (lf 14967054535) (lf 119860458324044) (lf 14967054535) (lf 14967054535)) (node (lf 3211553) (lf 7969876220142187741192) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 7305604288900155785236) (lf 1409392645)) (node (lf 106113677910169) (lf 139650460221464) (lf 8781623064364780814404) (lf 106113677910169)) (node (lf 140200551866551) (lf 139650057011252) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025179297) (lf 1144050659827318880) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385055) (lf 85770967351324) (lf 7674539171474529533974) (lf 385055)) (node (lf 12282355879) (lf 9150359765465805717532) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177349128326) (lf 1008918479200059468) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143398363182) (lf 114360618450986) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516071190661) (lf 17047175175) (lf 7969885237237047148570) (lf 99516071190661)) (node (lf 7449468967) (lf 1080983767806246940) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 139652608032832) (lf 13893198023) (lf 13893198023)) (node (lf 140203706269886) (lf 6051252706886319079432) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 102814874558611) (lf 1117015860944044043) (lf 7453376409769309945894) (lf 102814874558611)) (node (lf 170428463505446) (lf 1080958476085788716) (lf 170428463505446) (lf 170428463505446)) (node (lf 1108007568218308758) (lf 9150593979034708475980) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3391789) (lf 6493920523659648335884) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3473785) (lf 6493992585651732906004) (lf 1105927)) (node (lf 8265006124671490523280) (lf 1080947480969412632) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1441187619047604256) (lf 139653681676340) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8634112179769926238370) (lf 12349145096) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695903) (lf 918828891312324652) (lf 7969741119849947774998) (lf 1695903)) (node (lf 12416491657) (lf 1053942378832248860) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 131956026589296) (lf 120410282221763) (lf 120410282221763)) (node (lf 9372026984762366017742) (lf 15973417070) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 100615582834835) (lf 14630838344) (lf 7674638256163890004000) (lf 100615582834835)) (node (lf 62126769446957) (lf 139653681479708) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 1008918473160097864) (lf 53331750363153) (lf 53331750363153)) (node (lf 3260681) (lf 828753600028393480) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635348) (lf 1117024658043895920) (lf 7969885246033140170794) (lf 1279039888305635348)) (node (lf 9076626847213796245654) (lf 139653681610796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007576) (lf 15705260116) (lf 136354476007576) (lf 136354476007576)) (node (lf 3424567) (lf 7305604284502109274124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10268778629) (lf 810731499300257799) (lf 7674611227969055965204) (lf 10268778629)) (node (lf 55528894275619) (lf 1116976278525345816) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 128655074852918) (lf 14161584323) (lf 14161584323)) (node (lf 16040911075) (lf 90170020102166) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879456909) (lf 98961684070411) (lf 7969876227838769135638) (lf 11879456909)) (node (lf 129205167022243) (lf 8412580074508629049372) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104516) (lf 1117024661466447984) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507124760752) (lf 6493884492663606050824) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 48929945329673) (lf 128656551280651) (lf 7674755349754201849888) (lf 48929945329673)) (node (lf 132503030833297) (lf 1053942379905990700) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966672) (lf 136354072559688) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227927) (lf 7969786148149640167432) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 7084324427007554584600) (lf 936853188446388286) (lf 2214846491)) (node (lf 16711622837) (lf 7527136372163099492404) (lf 16711622837) (lf 16711622837)) (node (lf 1679517) (lf 136355146301524) (lf 1679517) (lf 1679517)) (node (lf 3260743) (lf 7674593209172499939340) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 7305703363693911605260) (lf 286725)) (node (lf 4228112411) (lf 8264916047727113371672) (lf 972885284000301124) (lf 4228112411)) (node (lf 16711622809) (lf 1053947878001082420) (lf 16711622809) (lf 16711622809)) (node (lf 15101321435) (lf 1026943874973335648) (lf 15101321435) (lf 15101321435))) (node (node (lf 221195) (lf 864774700399067160) (lf 7969786154746709934100) (lf 221195)) (node (lf 10773348927598900822020) (lf 1080983767537811480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161633475) (lf 128657491673142) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 114359276273686) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879587985) (lf 1080962875944468532) (lf 8191246163922941165590) (lf 11879587985)) (node (lf 8633913991695749628042) (lf 918820090991411228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920055308) (lf 119859652919360) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859763) (lf 7674476113383164837896) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 123154362794068) (lf 7305676355290286866468) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 1026922981165400108) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 1117015860944044104) (lf 1728659) (lf 1728659)) (node (lf 3522841) (lf 936849886690279432) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1204363) (lf 3277151) (lf 6051207677487115059220) (lf 1204363)) (node (lf 35736342749213) (lf 1144013271599579160) (lf 7969885257028256448574) (lf 35736342749213)) (node (lf 106115691405495) (lf 8412634130898297126964) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018337) (lf 139654621511800) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552835717) (lf 1116976279532273688) (lf 7674737328758622568468) (lf 112711552835717)) (node (lf 8412526040113556504708) (lf 1144046256948903960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357547602052) (lf 112162668904520) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355549855972) (lf 114360215797796) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7748434236364146507923) (lf 12482936843) (lf 828759098794573850) (lf 7748434236364146507923)) (node (lf 96768634470540) (lf 1144026466007744540) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449747535) (lf 1026926274868314176) (lf 7449747535) (lf 7449747535)) (node (lf 25233924184) (lf 7231799291609604079624) (lf 25233924184) (lf 25233924184))) (node (node (lf 6789122479188201341064) (lf 136354072559627) (lf 8191327236412815376420) (lf 6789122479188201341064)) (node (lf 101716973740181) (lf 918828887621337132) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577667223) (lf 1080976068271833164) (lf 16577667223) (lf 16577667223)) (node (lf 3227941) (lf 7969885227341442498568) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 6051252713483388846100) (lf 9463472261)) (node (lf 106113677893777) (lf 8412580072309605793816) (lf 8191327257303536304202) (lf 106113677893777)) (node (lf 7084410014100092207262) (lf 1117012566435889204) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709622460577) (lf 9150666049822886068324) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187975) (lf 1026906483658555399) (lf 7969714098252183502870) (lf 1187975)) (node (lf 12416508069) (lf 7527082315773431414812) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 139651668459596) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090799) (lf 108863462883376) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810731505810817156) (lf 119859652853771) (lf 7231862355198526914592) (lf 810731505810817156)) (node (lf 11745452199) (lf 8855446047466539712540) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1144037463540105280) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 7453205256490795139080) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 1080989263955099748) (lf 8191327237512327004198) (lf 8043492070650799079562)) (node (lf 105015777091735) (lf 128657491591212) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 1053968770332934220) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 7969660049559096819724) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3416479) (lf 6494001592850987663380) (lf 1122439)) (node (lf 11476967587) (lf 8265060162915189489688) (lf 11476967587) (lf 11476967587)) (node (lf 869299194036617376) (lf 918836590779400246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848296484) (lf 87970325725196) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 2214731789) (lf 1026915279751708683) (lf 7674638250666331865110) (lf 2214731789)) (node (lf 1515657) (lf 119859250954268) (lf 1515657) (lf 1515657)) (node (lf 129207314768067) (lf 1080987068354396256) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372022478413690945710) (lf 114362497499206) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282159251) (lf 125353654517832) (lf 972878685319921696) (lf 12282159251)) (node (lf 11879702701) (lf 7527082324569524437036) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298487312) (lf 14630420552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244301) (lf 7674593206973476683784) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 7084252369413516525592) (lf 7305766433879904206896) (lf 88521223397517)) (node (lf 101717107974297) (lf 864793395116638260) (lf 101717107974297) (lf 101717107974297)) (node (lf 14698504347) (lf 128657893621844) (lf 14698504347) (lf 14698504347)) (node (lf 3309887) (lf 828750301761896460) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 909828289194442764) (lf 548875)) (node (lf 6375858207) (lf 1144008873553002520) (lf 972886383511928902) (lf 6375858207)) (node (lf 105015911211163) (lf 918833285130944564) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321375) (lf 139653010899040) (lf 15101321375) (lf 15101321375))) (node (node (lf 1269899) (lf 918817891967762443) (lf 936849887495585812) (lf 1269899)) (node (lf 125905692565667) (lf 8486511163792654336024) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 1053967669344895030) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941383) (lf 96767358402586) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1543675923) (lf 100064618414134) (lf 8191327228716233981974) (lf 1543675923)) (node (lf 24741897609229) (lf 1026906483658915868) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 1080969471201968192) (lf 13758980293) (lf 13758980293)) (node (lf 2040055) (lf 5903624711100845686792) (lf 2040055) (lf 2040055))) (node (node (lf 101715631349911) (lf 131950455947348) (lf 882806693040783396) (lf 101715631349911)) (node (lf 12148170899) (lf 139650460385324) (lf 12148170899) (lf 12148170899)) (node (lf 186922882998340) (lf 139653278367816) (lf 186922882998340) (lf 186922882998340)) (node (lf 3277083) (lf 7231979435594699227144) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3440993) (lf 7231799298206673846292) (lf 1597587)) (node (lf 53330676293657) (lf 918836588766134296) (lf 7969885260326791331908) (lf 53330676293657)) (node (lf 106115691372719) (lf 1144026467618357300) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457250336) (lf 1144039664710877280) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7527046280383705464964) (lf 810733698323546123) (lf 8191264177221939052564) (lf 7527046280383705464964)) (node (lf 10846928735012479320070) (lf 774704902646890524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 125356808634440) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857656139978) (lf 12349390886) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46731190542357) (lf 123157785698400) (lf 936849887898239002) (lf 46731190542357)) (node (lf 3288719403) (lf 128653330120732) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1116998268757901376) (lf 6375989319) (lf 6375989319)) (node (lf 136905708208312) (lf 5903651732698609958920) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7969822190145161576584) (lf 17047437451) (lf 936849888703545382) (lf 7969822190145161576584)) (node (lf 101167217918100) (lf 8855355984270085161004) (lf 101167217918100) (lf 101167217918100)) (node (lf 14966907031) (lf 1026940575498928204) (lf 14966907031) (lf 14966907031)) (node (lf 3227943) (lf 7969930263337716285448) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 7231844334202947633172) (lf 10000375941)) (node (lf 123708011454617) (lf 1144019868669444120) (lf 123708011454617) (lf 123708011454617)) (node (lf 9371810785588483047582) (lf 8855446060660679245876) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789635) (lf 1144050660229972070) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302667) (lf 1080949679992307723) (lf 7305649325995941199894) (lf 1302667)) (node (lf 11879637129) (lf 8412526031313100505116) (lf 11879637129) (lf 11879637129)) (node (lf 48933166948361) (lf 15704997972) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485287) (lf 130853695766576) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 30238247673875) (lf 1116998269764829248) (lf 828753601639006240) (lf 30238247673875)) (node (lf 16040452263) (lf 1053967667600064540) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 9150620994035402981440) (lf 53331750412361) (lf 53331750412361)) (node (lf 3449251) (lf 6493992579054663139336) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 139653278367755) (lf 891813892698193962) (lf 1286173)) (node (lf 105015642841239) (lf 8412724198492798189612) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287234073) (lf 1117021364139524172) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375413) (lf 828744804203675660) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 105562176487435) (lf 7674593213570546450452) (lf 1122313)) (node (lf 12013854883) (lf 9150503878454858579992) (lf 12013854883) (lf 12013854883)) (node (lf 106115221553312) (lf 128655344189494) (lf 106115221553312) (lf 106115221553312)) (node (lf 125909316706469) (lf 118756651761676) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288473609) (lf 819754097288069172) (lf 909828289865531414) (lf 3288473609)) (node (lf 1342097980609806346) (lf 1080966175620202524) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8634058123378647646346) (lf 1080989267377651812) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 202317723713584) (lf 130855843250256) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 18143619768341) (lf 136348770959432) (lf 7305793446681575456800) (lf 18143619768341)) (node (lf 16174686383) (lf 8412526040109193527340) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 131948912214088) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244303) (lf 7231889363602151653384) (lf 3244303) (lf 3244303))) (node (node (lf 10537361549) (lf 8412417942723020161048) (lf 8191237171017337569328) (lf 10537361549)) (node (lf 12416639129) (lf 119859251150900) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 128658162090068) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473729) (lf 7674566187574735667212) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 7305793435686459179020) (lf 1106053)) (node (lf 14966595743) (lf 7527082313574408159256) (lf 972888582535184458) (lf 14966595743)) (node (lf 104466155389082) (lf 1026919677798449204) (lf 104466155389082) (lf 104466155389082)) (node (lf 17114587355) (lf 139653279334500) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217805837) (lf 119856968171531) (lf 7674701299961603538964) (lf 42334217805837)) (node (lf 15369347237) (lf 1144037460855750680) (lf 15369347237) (lf 15369347237)) (node (lf 55531042054213) (lf 918839889582719040) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999717) (lf 91270202834976) (lf 16711999717) (lf 16711999717))) (node (node (lf 10403094675) (lf 128655074705419) (lf 7231844337501482516506) (lf 10403094675)) (node (lf 1351106279510458380) (lf 139648446300188) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 981896881838325824) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783927) (lf 7231790284410349322248) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954912905) (lf 17046339595) (lf 7305766427282834440228) (lf 88520954912905)) (node (lf 12550824099) (lf 8855301941074556616748) (lf 12550824099) (lf 12550824099)) (node (lf 14967054547) (lf 1117024657037197384) (lf 14967054547) (lf 14967054547)) (node (lf 3473693) (lf 7305793433487435923464) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 8191029990041315360788) (lf 1409359877)) (node (lf 87046201075363972785569808) (lf 1026922979823222808) (lf 7969930296323065118788) (lf 87046201075363972785569808)) (node (lf 140200686117023) (lf 128654940733492) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321425) (lf 1117021365481701472) (lf 15101321425) (lf 15101321425))) (node (node (lf 647185) (lf 864776894657298443) (lf 8191327227616722354196) (lf 647185)) (node (lf 11745419427) (lf 8264916049926136627228) (lf 11745419427) (lf 11745419427)) (node (lf 13893165251) (lf 17047175240) (lf 13893165251) (lf 13893165251)) (node (lf 1071985919098699946) (lf 96768432144426) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516071190675) (lf 131953878499339) (lf 7969876230037792391194) (lf 99516071190675)) (node (lf 3154468903) (lf 1008926173768187932) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 128657491755072) (lf 14027448519) (lf 14027448519)) (node (lf 140204243271902) (lf 7305604282303086018568) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10404098780955983101962) (lf 1080987064931844192) (lf 7674728331454972461094) (lf 10404098780955983101962)) (node (lf 1499191) (lf 1008900880974118956) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060246) (lf 139652608131148) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195179) (lf 5534689831825006821388) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 8191075026037589147668) (lf 13221666949)) (node (lf 8265006124671624773784) (lf 1008889885857742872) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 175926223028272) (lf 9150611980239078457396) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 81372987424776) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 102266124468235) (lf 7231871356900223533078) (lf 1433735)) (node (lf 12416589989) (lf 1144013271868014620) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 123159933567072) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 13960151120) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256632912558071889926) (lf 9060384840) (lf 7969741125347505913888) (lf 10256632912558071889926)) (node (lf 35737416622125) (lf 9150620974244193681436) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 1144050657679835200) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 7969732104954111623176) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 136355146424440) (lf 1071957877793341482) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 9150611975841031946284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 1144050658485141580) (lf 15101272217) (lf 15101272217)) (node (lf 3506485) (lf 7969669056758351577100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760533807327459983364) (lf 702645113813434392) (lf 6494019607249497178132) (lf 79791760533807327459983364)) (node (lf 8338730055520019054755) (lf 1026904284635758616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1053947878135300150) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 108861583835156) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 918833285130780683) (lf 7305793441184017317910) (lf 5436219409)) (node (lf 129204227498147) (lf 7527136358968959959068) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 131957100331120) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194289) (lf 6051162634893771505672) (lf 16175194289) (lf 16175194289))) (node (node (lf 48930482233367) (lf 1026932871938015243) (lf 7674737335355692335136) (lf 48930482233367)) (node (lf 16174686381) (lf 7084369473998944649260) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898670284) (lf 125358956118088) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178773) (lf 7231916385199915925512) (lf 3178773) (lf 3178773))) (node (node (lf 10537312397) (lf 1144000077459849240) (lf 7969930285327948841008) (lf 10537312397)) (node (lf 106115288703129) (lf 1080966177230815284) (lf 106115288703129) (lf 106115288703129)) (node (lf 1794205) (lf 1117019159478976596) (lf 1794205) (lf 1794205)) (node (lf 3162439) (lf 7969732107153134878732) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 7969885229540465754124) (lf 1597573)) (node (lf 12819095703) (lf 8412526029114077249560) (lf 1071975470918910040) (lf 12819095703)) (node (lf 35738356211743) (lf 139650056912948) (lf 35738356211743) (lf 35738356211743)) (node (lf 17114587343) (lf 136355147104376) (lf 17114587343) (lf 17114587343))) (node (node (lf 95117487743109) (lf 1026904284635267083) (lf 7969876226739257507860) (lf 95117487743109)) (node (lf 99517413499013) (lf 1144039659879039000) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 1026926280639807552) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040039) (lf 114359947362336) (lf 2040039) (lf 2040039))) (node (node (lf 12013723795) (lf 12482838535) (lf 8191075029336124031002) (lf 12013723795)) (node (lf 95119232770189) (lf 8412634117704157593628) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 8855355995265201438784) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7969660047360073564168) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007061) (lf 15705260043) (lf 7969885242734605287460) (lf 119309428007061)) (node (lf 20669964324) (lf 1008900880974020652) (lf 20669964324) (lf 20669964324)) (node (lf 16577716441) (lf 1008918473160163404) (lf 16577716441) (lf 16577716441)) (node (lf 3244321) (lf 8191237149027105013768) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 7453178241490100633620) (lf 2483134469)) (node (lf 123705863954585) (lf 7527136356769936703512) (lf 7969930297422576746566) (lf 123705863954585)) (node (lf 140200551866543) (lf 1008926175378800692) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 9150621013826612281444) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647199) (lf 85767544340491) (lf 828750302432985110) (lf 647199)) (node (lf 15503581351) (lf 1144008873821437980) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 1026932877709574220) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143398363182) (lf 118758665027626) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626117) (lf 17047175179) (lf 6125057710773940551712) (lf 99516339626117)) (node (lf 7449600047) (lf 1117012564825276444) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 8412724209487914467392) (lf 14966972619) (lf 14966972619)) (node (lf 1148553160883421374) (lf 6125039683181291503624) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073885339) (lf 139653010219104) (lf 7674737338654227218470) (lf 120409073885339)) (node (lf 170428463505430) (lf 1116987273641623596) (lf 170428463505430) (lf 170428463505430)) (node (lf 1777753) (lf 1144037464345411660) (lf 1777753) (lf 1777753)) (node (lf 3440941) (lf 828743704692031500) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3506553) (lf 7305649324896429572116) (lf 73735)) (node (lf 1335331) (lf 1116976278525247512) (lf 1335331) (lf 1335331)) (node (lf 175926222913568) (lf 9150666023434607001652) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 108860778528776) (lf 1876069) (lf 1876069))) (node (node (lf 1695919) (lf 94563637493767) (lf 6494019608349008805910) (lf 1695919)) (node (lf 1515685) (lf 8855256896282189807644) (lf 1515685) (lf 1515685)) (node (lf 129206375243971) (lf 136354073100408) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372026984762366017710) (lf 111063425695806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893331) (lf 14630322187) (lf 855785095008075808) (lf 10268893331)) (node (lf 62125695672337) (lf 9150666010240467468316) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 128656551280712) (lf 62127843385361) (lf 62127843385361)) (node (lf 3293449) (lf 7010510420318724866056) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305635340) (lf 139654620708875) (lf 882806693846089776) (lf 1279039888305635340)) (node (lf 9076653869361651826838) (lf 9150666019036560490540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070923) (lf 131956025983060) (lf 14967070923) (lf 14967070923)) (node (lf 3522871) (lf 7969687071156861091852) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10268844169) (lf 810731505138958360) (lf 828759098391920660) (lf 10268844169)) (node (lf 55528894341157) (lf 139648177963032) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 1053954475205165110) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 93468555034646) (lf 15504007367) (lf 15504007367))) (node (node (lf 14026940557) (lf 119858847449099) (lf 8191237156723686408214) (lf 14026940557)) (node (lf 6862972516324592599178) (lf 1053947876390469660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12248998395249496195084) (lf 139654084378736) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 828739306377019400) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233353) (lf 1117004865827602443) (lf 7969930276531855818784) (lf 48930482233353)) (node (lf 12953460881) (lf 918836590108311596) (lf 12953460881) (lf 12953460881)) (node (lf 1080987069898670224) (lf 17047437384) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3277079) (lf 855785093397463048) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 774702703623634968) (lf 972881985465417790) (lf 2214846487)) (node (lf 136901614280857) (lf 864790090139303988) (lf 136901614280857) (lf 136901614280857)) (node (lf 123159933714588) (lf 17047568468) (lf 123159933714588) (lf 123159933714588)) (node (lf 3293511) (lf 828755799320117260) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 7969786150348663422988) (lf 548869)) (node (lf 6375596059) (lf 1053936881005592600) (lf 1071964475802632260) (lf 6375596059)) (node (lf 9150449853405433594008) (lf 8855301945472603127860) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 140202833862875) (lf 128657894621280) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 352267) (lf 864774695634010123) (lf 882806691967041556) (lf 352267)) (node (lf 11611185315) (lf 1117012564556840984) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 1080983769551077430) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 130851950936086) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027071633) (lf 1116991672695062580) (lf 7674755344256643710998) (lf 14027071633)) (node (lf 1417261) (lf 85767544700956) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1008911876090298432) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 7969624018563054534664) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462613) (lf 123154631229524) (lf 7969759141945038684196) (lf 101715094462613)) (node (lf 12282405043) (lf 128655344107564) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 139653009899592) (lf 14698569923) (lf 14698569923)) (node (lf 3162395) (lf 972878683709308936) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3318163) (lf 6124994653782087483412) (lf 1335435)) (node (lf 35736342732825) (lf 7084369463003828371480) (lf 7969930293024530235454) (lf 35736342732825)) (node (lf 106115691405487) (lf 1053954475070947380) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 1053967672163467360) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552966797) (lf 1116976279800709144) (lf 7969885233938512265236) (lf 112711552966797)) (node (lf 30239724199971) (lf 1144050654995480600) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 12482936904) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407411962059) (lf 118758262374436) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 12483387476) (lf 7305703371390492999706) (lf 1220629)) (node (lf 95119165653132) (lf 119857237098524) (lf 95119165653132) (lf 95119165653132)) (node (lf 5302214727) (lf 1035933474257272896) (lf 5302214727) (lf 5302214727)) (node (lf 16712130777) (lf 7305586267904576503816) (lf 16712130777) (lf 16712130777))) (node (node (lf 7969714099905612644488) (lf 17047437319) (lf 7305703377987562766374) (lf 7969714099905612644488)) (node (lf 99517816152213) (lf 981896880496148524) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967005383) (lf 1117004865827668044) (lf 14967005383) (lf 14967005383)) (node (lf 3309861) (lf 8191246156226359771144) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 6125039689778361270292) (lf 10000343173)) (node (lf 123708011454621) (lf 1053947876122034200) (lf 8781623070961850581072) (lf 123708011454621)) (node (lf 9371810785588751548590) (lf 139652607934516) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1013431976446263456) (lf 1144046262049177700) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1302673) (lf 1026906486007955484) (lf 8191075027137100775446) (lf 1302673)) (node (lf 11208532105) (lf 810733700471226396) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 14631256148) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735783) (lf 111062486171696) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810733704834072708) (lf 1008911878707740736) (lf 7305649331493499338784) (lf 810733704834072708)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 1053967670015983680) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3318163) (lf 7674566185375712411656) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 1080989262411497483) (lf 828759099868315690) (lf 8043618172539944263818)) (node (lf 135802505339063) (lf 1080983768879988780) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972287513) (lf 9150621000632472748108) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244337) (lf 6051207673089068548108) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3383707) (lf 828753600833699860) (lf 1237127)) (node (lf 12013838499) (lf 8412634115505134338072) (lf 12013838499) (lf 12013838499)) (node (lf 106115624272048) (lf 102266795884598) (lf 106115624272048) (lf 106115624272048)) (node (lf 195719848296484) (lf 96766418878476) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 3288473613) (lf 1116987274648551468) (lf 7969786155846221561878) (lf 3288473613)) (node (lf 828759099600830600) (lf 1008908581582143516) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 1117015865373425760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 118760544075846) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 126452897726536) (lf 999900283084193824) (lf 12282224791)) (node (lf 106114751783085) (lf 810742496564248620) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 123151745450056) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293453) (lf 7969741112153366380552) (lf 3293453) (lf 3293453))) (node (node (lf 10805813403) (lf 702645110390882328) (lf 7305793455477668479024) (lf 10805813403)) (node (lf 136901614297269) (lf 102266661568564) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066955) (lf 1080987063388209236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 7231844329804901122060) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 936849886958714892) (lf 286739)) (node (lf 10805829787) (lf 837768496938385432) (lf 999907981276201030) (lf 10805829787)) (node (lf 102816351084699) (lf 98961684234292) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 128658163056740) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1400971) (lf 83571944095768) (lf 972878684514615316) (lf 1400971)) (node (lf 125906229436579) (lf 1053965468308340760) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 1080992565644099638) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 12349292570) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 100064618512438) (lf 8781623039076013375510) (lf 1812111379)) (node (lf 26941055082509) (lf 128653330022428) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1116998268757803072) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 6124985639985762959368) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394327) (lf 131948912214027) (lf 891813892295540772) (lf 119307817394327)) (node (lf 12550856883) (lf 7527136367765052981292) (lf 12550856883) (lf 12550856883)) (node (lf 186922882998292) (lf 131957099724872) (lf 186922882998292) (lf 186922882998292)) (node (lf 3293467) (lf 7305766411889671651336) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7305586274501646270484) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 102264782618648) (lf 8191246189211708604484) (lf 87045020344130017658339344)) (node (lf 106115691372703) (lf 119858847711284) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738332016672) (lf 9150621011627589025888) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 7527046286980976582794) (lf 819740903148535836) (lf 7969930269934786052116) (lf 7527046286980976582794)) (node (lf 10847144907794593103878) (lf 7527046286976412385308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027628456416746422278) (lf 15704997960) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857656139946) (lf 114360350015526) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801155093) (lf 125356808634379) (lf 972878684917268506) (lf 46732801155093)) (node (lf 3288719399) (lf 1080949679992766492) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 139650862317632) (lf 7449731143) (lf 7449731143)) (node (lf 140204310388927) (lf 6125012661583527231496) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7969822190145161560200) (lf 1026943869403299936) (lf 972878685722574886) (lf 7969822190145161560200)) (node (lf 828761849185206420) (lf 9150503889449974857772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577519767) (lf 128657491853388) (lf 16577519767) (lf 16577519767)) (node (lf 3260711) (lf 8191291192222633558024) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3539313) (lf 7305631310497920057364) (lf 11074117765)) (node (lf 123708011454609) (lf 918817891968155672) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371806279240076607646) (lf 9150593965840568942644) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789603) (lf 139654084771952) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 1116978477548142603) (lf 7674584207470803320854) (lf 1433739)) (node (lf 1450151) (lf 1053941279320604700) (lf 1450151) (lf 1450151)) (node (lf 48933703852041) (lf 131953878499412) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411994831) (lf 13154844740) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238650343447) (lf 1116998268757737483) (lf 7231871362397781671968) (lf 30238650343447)) (node (lf 16040583343) (lf 8855464061865049227292) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434569) (lf 1117021363334217792) (lf 62127843434569) (lf 62127843434569)) (node (lf 3482023) (lf 828752500516749320) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 1117019160485757030) (lf 909828291207708714) (lf 18143888236565)) (node (lf 100617327796375) (lf 1053965469650518060) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 139653681872972) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391797) (lf 7231799293808627335180) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852209157) (lf 9060286475) (lf 7969741118750436147220) (lf 40133852209157)) (node (lf 15235080355) (lf 1144026465739309080) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 864791188845625398) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 87970862596116) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957257) (lf 102266661404683) (lf 936849887629803542) (lf 5435957257)) (node (lf 102816082665643) (lf 1116994972639232028) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 1117018064396681316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792661942320) (lf 5460866824533992112136) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 13745439023113) (lf 17046757448) (lf 7674728328156437577760) (lf 13745439023113)) (node (lf 132504104607919) (lf 8855247897879028072492) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556881) (lf 136347495596104) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260687) (lf 7305676339897124077576) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 1053928084912439320) (lf 7674737344151785357360) (lf 88521223348365)) (node (lf 16711622839) (lf 1008908583192756276) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 1080989262411497556) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506497) (lf 7969714092754625363980) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 7969876222341210996748) (lf 1138821)) (node (lf 10671579287) (lf 810731501447970840) (lf 972891881070067792) (lf 10671579287)) (node (lf 102816283967642) (lf 128654940635188) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070879) (lf 1117019166055792742) (lf 14967070879) (lf 14967070879))) (node (node (lf 80999653353768227677749252) (lf 1008889888475185176) (lf 7305793440084505690132) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 1053967667331629080) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 105565599203392) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 96767761055776) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 7305631313796454940698) (lf 12013707411)) (node (lf 1351104630041640972) (lf 918820091528314908) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432077) (lf 8265060184905422045248) (lf 14027432077) (lf 14027432077)) (node (lf 2023655) (lf 7305577260705321746440) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349909) (lf 123159933149280) (lf 7969876235535350530084) (lf 101715631349909)) (node (lf 12550824083) (lf 9150449846254446313516) (lf 12550824083) (lf 12550824083)) (node (lf 14564352199) (lf 139654083772488) (lf 14564352199) (lf 14564352199)) (node (lf 3490077) (lf 7453367386077380771848) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 828747003763834900) (lf 2483101701)) (node (lf 88521357631641) (lf 128655343943704) (lf 8191291225207982391364) (lf 88521357631641)) (node (lf 105015911309487) (lf 1080962874132299828) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321377) (lf 139653682036832) (lf 15101321377) (lf 15101321377))) (node (node (lf 253963) (lf 85766739034123) (lf 7231817313704694988822) (lf 253963)) (node (lf 12282290339) (lf 8412490002516081475612) (lf 12282290339) (lf 12282290339)) (node (lf 15503777987) (lf 112162668970060) (lf 15503777987) (lf 15503777987)) (node (lf 1957999) (lf 12349423658) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 136351925075979) (lf 7453376403172240179226) (lf 99516339626131)) (node (lf 4228243499) (lf 1026940572277702684) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1080983770222166080) (lf 14966989007) (lf 14966989007)) (node (lf 140204243271870) (lf 7674539163777948139528) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1270031589404983306) (lf 1080987063388209163) (lf 7969876236634862157862) (lf 1270031589404983306)) (node (lf 34638307581975) (lf 1026915279752036396) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004269683425430) (lf 8412724216084984234060) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3244331) (lf 5903624713299868942348) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 6125057704176870785044) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 1026904284635660312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 175926223028256) (lf 1144039661758087220) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442819) (lf 82472499068936) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 864785690750451723) (lf 7305658333195195957270) (lf 1695879)) (node (lf 11879620745) (lf 981884784794320924) (lf 11879620745) (lf 11879620745)) (node (lf 12175202411205714526218) (lf 125358956822628) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203773452495) (lf 14497022040) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256632915856673923078) (lf 9328820296) (lf 828759099197227040) (lf 10256632915856673923078)) (node (lf 62125695688749) (lf 1080992563899269148) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 112155823800392) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 6272640657369000624136) (lf 3211529) (lf 3211529))) (node (node (lf 10477894764999764770828) (lf 136355146301451) (lf 7969876238833885413418) (lf 10477894764999764770828)) (node (lf 9076653869361651925158) (lf 9150620983040286703660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711884953) (lf 123159932829780) (lf 16711884953) (lf 16711884953)) (node (lf 3522869) (lf 828747003226963980) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205138888510980100) (lf 702645106632753163) (lf 828755799856988180) (lf 9740205138888510980100)) (node (lf 1351717) (lf 128653061685272) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 8855301946572114755638) (lf 13356277955) (lf 13356277955)) (node (lf 196819964190790) (lf 114359142055956) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 9731940489) (lf 918833289358835764) (lf 7453367393773962166294) (lf 9731940489)) (node (lf 129205167038635) (lf 864776895999770652) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 136355146842232) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 6124949611188743929864) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945346057) (lf 1026932874555457612) (lf 7969885240535582031904) (lf 48929945346057)) (node (lf 106114751766673) (lf 819749695013699628) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 15705260104) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162391) (lf 7305703361494888349704) (lf 3162391) (lf 3162391))) (node (node (lf 720662262378037388) (lf 6641602569237720039448) (lf 8191327243009885143088) (lf 720662262378037388)) (node (lf 136902151184565) (lf 1116994974249844788) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843405) (lf 139653412601940) (lf 1843405) (lf 1843405)) (node (lf 3211591) (lf 828753600296828940) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 7969930265536739541004) (lf 1204359)) (node (lf 14966579351) (lf 1053941279052169240) (lf 7305793463174249873470) (lf 14966579351)) (node (lf 11732417495893667069982) (lf 918833285667848244) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114587295) (lf 17047568602) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 1035911486239457304) (lf 8191237155624174780436) (lf 95118293082253)) (node (lf 125906229502117) (lf 1080992563630833688) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358017388738) (lf 128655746875456) (lf 125358017388738) (lf 125358017388738)) (node (lf 1974501) (lf 118757993938976) (lf 1974501) (lf 1974501))) (node (node (lf 14161207443) (lf 12482838539) (lf 7305649328194964455450) (lf 14161207443)) (node (lf 97318390243469) (lf 1053954473460334620) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 9150503900445091135552) (lf 5436465227) (lf 5436465227)) (node (lf 25233924184) (lf 8781316786604770230280) (lf 25233924184) (lf 25233924184))) (node (node (lf 101715631349897) (lf 131956025982987) (lf 8191246171619522560036) (lf 101715631349897)) (node (lf 20669964308) (lf 128654403764268) (lf 20669964308) (lf 20669964308)) (node (lf 14967054487) (lf 1026932871938080844) (lf 14967054487) (lf 14967054487)) (node (lf 3277089) (lf 8781532959386884407304) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 7674539170375017906196) (lf 2483200005)) (node (lf 123708011454623) (lf 864774696976515096) (lf 8191291226307494019142) (lf 123708011454623)) (node (lf 140200551866527) (lf 1026940573888315444) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272273) (lf 1080992568731107428) (lf 15101272273) (lf 15101272273))) (node (node (lf 647215) (lf 119857237516316) (lf 7231844335302459260950) (lf 647215)) (node (lf 15503646887) (lf 837768497206820892) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 128656552181836) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090855) (lf 130853293113386) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6641530511650192507012) (lf 17047175307) (lf 6272631663363885400096) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 139652607737884) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1053965470992695360) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 828750301493461000) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 139653009899531) (lf 7969885243834116915238) (lf 120409073901723)) (node (lf 170427993604118) (lf 139649520140332) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332287332425) (lf 1053967670821290060) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 7305577262904345001996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3539321) (lf 7674584206371291693076) (lf 188423)) (node (lf 2617548835) (lf 139648177864728) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 1144046258827952180) (lf 106115691389089) (lf 106115691389089)) (node (lf 23891583044) (lf 114358336749576) (lf 23891583044) (lf 23891583044))) (node (node (lf 7600842271574581133446) (lf 94563637493771) (lf 828755799991205910) (lf 7600842271574581133446)) (node (lf 1351817) (lf 102265050955804) (lf 1351817) (lf 1351817)) (node (lf 129207314784459) (lf 17047437498) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 130854635290686) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671562903) (lf 14630871112) (lf 882806692772347936) (lf 10671562903)) (node (lf 11215908654132681342992) (lf 1144046257217339420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192721) (lf 1080976068271767624) (lf 62128917192721) (lf 62128917192721)) (node (lf 3326217) (lf 7231871349203642138632) (lf 3326217) (lf 3326217))) (node (node (lf 1279038238836817932) (lf 6346382606463792283672) (lf 891813893100847152) (lf 1279038238836817932)) (node (lf 9076653868811560468630) (lf 1144050656337657900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070875) (lf 136354072559700) (lf 14967070875) (lf 14967070875)) (node (lf 3162431) (lf 6051252709085342334988) (lf 3162431) (lf 3162431)))) (node (node (node (lf 684626317392527492) (lf 819738704125280280) (lf 7305703368091958116372) (lf 684626317392527492)) (node (lf 55528357404677) (lf 1008926173499752472) (lf 55528357404677) (lf 55528357404677)) (node (lf 13624729795) (lf 1026920777310175286) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 96767089967126) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715081) (lf 1008905281906409524) (lf 7453376400973216923670) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 8855301932278463594524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12248998395249496195084) (lf 139654621249656) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635))) (node (node (lf 10330573015638421454868) (lf 1117004867103031372) (lf 8191327234213792120864) (lf 10330573015638421454868)) (node (lf 16174817457) (lf 102266124795948) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898653840) (lf 1026943867054456904) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3293463) (lf 882806691161735176) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 7527046284777389129752) (lf 891820490707484740) (lf 4228128799)) (node (lf 12953526425) (lf 981890283963154484) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1117024657037197396) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 7969759128750899150860) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155659) (lf 3342667) (lf 882806691430170636) (lf 155659)) (node (lf 4228112407) (lf 8855211858086892765208) (lf 909835988728627270) (lf 4228112407)) (node (lf 105015911276715) (lf 9150449850652492824628) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321423) (lf 1080987070501879904) (lf 15101321423) (lf 15101321423))) (node (node (lf 614411) (lf 83571943997464) (lf 891813891221798932) (lf 614411)) (node (lf 12148056227) (lf 139652607705112) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 1117012566570106934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 90170288537626) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 139650056749067) (lf 7969930271034297679894) (lf 14027202705)) (node (lf 26941055131685) (lf 119857237000220) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 1026926274868215872) (lf 14027432139) (lf 14027432139)) (node (lf 135255098540210) (lf 5534689829625983565832) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307280507029) (lf 125351037141003) (lf 7305703376888051138596) (lf 119307280507029)) (node (lf 12550840499) (lf 1080966176693944364) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 128658162090056) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 999900281473581064) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3342687) (lf 6493929535256949604372) (lf 1597579)) (node (lf 53328528777241) (lf 1053942378563813400) (lf 8191327250706466537534) (lf 53328528777241)) (node (lf 106115691405471) (lf 8855355988668131672116) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 8855464099248444571744) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 6346382602072256233604) (lf 139648178380824) (lf 8191246162823429537812) (lf 6346382602072256233604)) (node (lf 56628540137507) (lf 6641602571436743295004) (lf 56628540137507) (lf 56628540137507)) (node (lf 125358017388676) (lf 14631256136) (lf 125358017388676) (lf 125358017388676)) (node (lf 131407411962027) (lf 130852890460196) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004465171) (lf 14631256075) (lf 891813891624452122) (lf 29139004465171)) (node (lf 96768634421388) (lf 1008892084881096732) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989323) (lf 128655746039872) (lf 6375989323) (lf 6375989323)) (node (lf 16712130745) (lf 7674521149379438624776) (lf 16712130745) (lf 16712130745))) (node (node (lf 7969822190145161576596) (lf 17047437447) (lf 882806693175001126) (lf 7969822190145161576596)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967005335) (lf 139651667624012) (lf 14967005335) (lf 14967005335)) (node (lf 3162407) (lf 7674755336560062316552) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 6493974571253223391252) (lf 11074084997)) (node (lf 106113677861009) (lf 8855301930079440338968) (lf 106113677861009) (lf 106113677861009)) (node (lf 9371810785588751548574) (lf 8412724202890844700724) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15504023779) (lf 1144050660095754340) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 1026906483658555403) (lf 6272631657866327261206) (lf 1433745)) (node (lf 1368229) (lf 981883685282676764) (lf 1368229) (lf 1368229)) (node (lf 48933703852101) (lf 123157785346132) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735759) (lf 114361021104176) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 810733705035423876) (lf 1026926274868150283) (lf 7674584212968361459744) (lf 810733705035423876)) (node (lf 16040452267) (lf 1144037461124186140) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 8855464081656258527296) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 7969714090555602108424) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 1117018060974129252) (lf 7305703380186586021930) (lf 8043618171440365453450)) (node (lf 135802102669463) (lf 1117012565899018284) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 1144040762880344140) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260721) (lf 6272568601973985820684) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 7231871355800711905300) (lf 1368199)) (node (lf 15235063971) (lf 1053954473191899160) (lf 15235063971) (lf 15235063971)) (node (lf 106115624272032) (lf 1008908583326974006) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789637) (lf 12349177868) (lf 15369789637) (lf 15369789637))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 882806692101259286) (lf 5435957261)) (node (lf 1400875) (lf 1026922980091658268) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 139653010636896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856716849) (lf 118761215164496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6715326495144419672198) (lf 131950455947336) (lf 1071957877122252832) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 981883686356418604) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 125351037141064) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162383) (lf 6494019600652427411464) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 981870490874511384) (lf 7674728336952530599984) (lf 86322065875085)) (node (lf 12953526455) (lf 918836590645182516) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 1117015860944044116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408193) (lf 7305631306099873546252) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 972878683977744396) (lf 548883)) (node (lf 10805829783) (lf 7084360455804573614104) (lf 1071965575314260038) (lf 10805829783)) (node (lf 104466155454634) (lf 119858847612980) (lf 104466155454634) (lf 104466155454634)) (node (lf 140202833862815) (lf 1080989269525135460) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1663115) (lf 83568521052171) (lf 1071957876316946452) (lf 1663115)) (node (lf 12148121765) (lf 8855446045267516456984) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 139653681692726) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 111061009776666) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 6051252716781923729434) (lf 1812127763)) (node (lf 11068262641749675245580) (lf 1080949679992668188) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758980237) (lf 139650862219328) (lf 13758980237) (lf 13758980237)) (node (lf 17114783975) (lf 6493920521460625080328) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307280507017) (lf 136348502523988) (lf 936849888569327652) (lf 119307280507017)) (node (lf 12282388643) (lf 864785692092792876) (lf 12282388643) (lf 12282388643)) (node (lf 186922681532436) (lf 136355146301512) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391773) (lf 7674701293364533772296) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7674521155976508391444) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 119859250921496) (lf 7969903274725300846660) (lf 87046200935750735069642768)) (node (lf 140200686117047) (lf 1008905279020630068) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401054597152) (lf 1144040764222521440) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 7527046286980775231620) (lf 102265050595339) (lf 8191291198819703324692) (lf 7527046286980775231620)) (node (lf 10847144912193109417990) (lf 774704903452196892) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106405347334) (lf 131953878499400) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857655943338) (lf 118758396592166) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801187861) (lf 15704997895) (lf 1071957876719599642) (lf 46732801187861)) (node (lf 4228259887) (lf 1116978477548601372) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1008926176184107072) (lf 7449862223) (lf 7449862223)) (node (lf 140204310257855) (lf 828747002958528520) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 7305766428382346068006) (lf 1269787)) (node (lf 99517749035156) (lf 1144026467081486380) (lf 99517749035156) (lf 99517749035156)) (node (lf 1108007568621060294) (lf 1080983771027472460) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3309863) (lf 8781587002582412951560) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 7674566191972782178324) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 83568521445400) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1581121) (lf 1144037462734798900) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 139654621642872) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695883) (lf 139648445939723) (lf 7969732112650693017622) (lf 1695883)) (node (lf 1515687) (lf 8855247889082935050268) (lf 1515687) (lf 1515687)) (node (lf 12101460473106039095364) (lf 136351925076052) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411994799) (lf 13289062470) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84022336846697872777953286) (lf 139650862153739) (lf 7305658338692754096160) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 9150611967044938924060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 139653681774656) (lf 62128917192783) (lf 62128917192783)) (node (lf 3514795) (lf 7231862342004387381256) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 936849888971980842) (lf 18143888236557)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 9150666036628746534988) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424565) (lf 7305586270103599759372) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852274697) (lf 112159246352395) (lf 8191102047635353419796) (lf 40133852274697)) (node (lf 12013887651) (lf 119856968663064) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 7527136373262611120182) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 12349243412) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3288604689) (lf 102266662117428) (lf 972878684648833046) (lf 3288604689)) (node (lf 129204361732267) (lf 139650460254236) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 139653279072356) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 5682227753418909384712) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 48929945346069) (lf 112155823800331) (lf 7969876233336327274528) (lf 48929945346069)) (node (lf 12953460909) (lf 9150395803058917769260) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579089) (lf 17046339656) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293455) (lf 7674611221371986198536) (lf 3293455) (lf 3293455))) (node (node (lf 10805813397) (lf 8855139800492854706200) (lf 7969885249331675054128) (lf 10805813397)) (node (lf 136901614297241) (lf 1026922981702271028) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843419) (lf 1117018059967332436) (lf 1843419) (lf 1843419)) (node (lf 3522881) (lf 8191075021639542636556) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 8191237151226128269324) (lf 1204357)) (node (lf 12819095707) (lf 981883685014241304) (lf 999913478834339920) (lf 12819095707)) (node (lf 1564735) (lf 1080962874132201524) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 139653413552230) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000833945388945089052676) (lf 1008889885857349643) (lf 7453367392674450538516) (lf 81000833945388945089052676)) (node (lf 15369412773) (lf 8855464059666025971736) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021381) (lf 119859653853248) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712081639) (lf 12349341728) (lf 16712081639) (lf 16712081639))) (node (node (lf 14161191059) (lf 139650190983175) (lf 7453205266386399789082) (lf 14161191059)) (node (lf 97318390292645) (lf 981896879422406684) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 8412634137495366893632) (lf 13758931085) (lf 13758931085)) (node (lf 16577781943) (lf 7453151213295266594824) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394325) (lf 123159932829707) (lf 8191237164420267802660) (lf 119307817394325)) (node (lf 6863008549520194945170) (lf 94563637723180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564352151) (lf 139654620708936) (lf 14564352151) (lf 14564352151)) (node (lf 3178785) (lf 7674728314962298044424) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 7231817312605183361044) (lf 4630585349)) (node (lf 106113677910173) (lf 1116994972370796568) (lf 8191327254005001420868) (lf 106113677910173)) (node (lf 105015911309471) (lf 1116991671688134708) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179345) (lf 9150666047623862812768) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385035) (lf 918820090991050763) (lf 7305604289999667413014) (lf 385035)) (node (lf 15503515811) (lf 1053936881274028060) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 119860459159628) (lf 15503843527) (lf 15503843527)) (node (lf 62129856897071) (lf 104465013653546) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339658901) (lf 136351925231736) (lf 7674737332057157451802) (lf 99516339658901)) (node (lf 4228243495) (lf 128657491460124) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 1117012567241195584) (lf 16040730831) (lf 16040730831)) (node (lf 140204243140798) (lf 7969687068957837836296) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 102815008792731) (lf 1117015861950873696) (lf 8191237165519779430438) (lf 102815008792731)) (node (lf 1396149973036613654) (lf 128654403862572) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1108007568620961942) (lf 1053965471798001740) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 6272631656766815633428) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 128653061586968) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1441187619047604256) (lf 9150620987438333214772) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442787) (lf 87970057289736) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433759) (lf 918828887084204043) (lf 7674593214670058078230) (lf 1433759)) (node (lf 1450149) (lf 8412535038512355262492) (lf 1450149) (lf 1450149)) (node (lf 129206509478091) (lf 15705260218) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773452463) (lf 14899675230) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256632915856606773254) (lf 14630322183) (lf 7231916398394055458848) (lf 10256632915856606773254)) (node (lf 62126769446959) (lf 1117021360918298652) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 119860458258504) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227913) (lf 6494001586253917896712) (lf 3227913) (lf 3227913))) (node (node (lf 10477894764999764770828) (lf 17047568395) (lf 7674737340853250474026) (lf 10477894764999764770828)) (node (lf 9076653869361651925142) (lf 1117021361992040492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930329) (lf 125358956118100) (lf 136904298930329) (lf 136904298930329)) (node (lf 3359031) (lf 7231817308207136849932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907717) (lf 774702701744422923) (lf 7305676346494193844244) (lf 9731907717)) (node (lf 55528357404707) (lf 1080947480969510936) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624713411) (lf 100061195862070) (lf 13624713411) (lf 13624713411)) (node (lf 196819494158374) (lf 118757188632596) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 10805715085) (lf 98961684070407) (lf 7674728322658879438870) (lf 10805715085)) (node (lf 129205167055019) (lf 981890282352541724) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 17047568570) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 6272523563778688778248) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143619751945) (lf 128656551280647) (lf 8191246169420499304480) (lf 18143619751945)) (node (lf 132504104607917) (lf 819749695819005996) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080978823360118928) (lf 131956025983048) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3211543) (lf 7674638242969750470664) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 837764098891808792) (lf 891817192172601406) (lf 1302559)) (node (lf 12416622745) (lf 864790089333997620) (lf 12416622745) (lf 12416622745)) (node (lf 1843357) (lf 131957099724884) (lf 1843357) (lf 1843357)) (node (lf 3227975) (lf 7305658327697637818380) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 8191327223218675843084) (lf 1335431)) (node (lf 14966841503) (lf 8855247886883911794712) (lf 7969876249829001691198) (lf 14966841503)) (node (lf 1432179870104141854) (lf 981896881033019444) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 9371954918371161129118) (lf 1117024663613931632) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 112711552868493) (lf 1080947482513244184) (lf 8781532965983954173972) (lf 112711552868493)) (node (lf 125905692565637) (lf 1117021360649863192) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163408068740) (lf 1116998273187381312) (lf 112163408068740) (lf 112163408068740)) (node (lf 2040037) (lf 12349374500) (lf 2040037) (lf 2040037))) (node (node (lf 12013756563) (lf 12483387464) (lf 7305658335394219212826) (lf 12013756563)) (node (lf 792728653582860428) (lf 8855355975473992138780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 119859653017664) (lf 5436465223) (lf 5436465223)) (node (lf 3080313) (lf 5903633718300100444168) (lf 3080313) (lf 3080313))) (node (node (lf 119307817394313) (lf 131956026204272) (lf 7969930278730879074340) (lf 119307817394313)) (node (lf 169328347742228) (lf 1116987273641525292) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577667271) (lf 1035940071327039564) (lf 16577667271) (lf 16577667271)) (node (lf 3293473) (lf 7453376393276635529224) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 7969687075554907602964) (lf 4630683653)) (node (lf 88521223381137) (lf 981890282084106264) (lf 8191327255104513048646) (lf 88521223381137)) (node (lf 140200551833775) (lf 128657491656756) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101272225) (lf 1117021365750136932) (lf 15101272225) (lf 15101272225))) (node (node (lf 81605370723245044590002182) (lf 119857236639755) (lf 7305631311597431685142) (lf 81605370723245044590002182)) (node (lf 8486322024707295297670) (lf 7084360458003596869660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1080976073238118476) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735787) (lf 12349472816) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 702645114753925252) (lf 105562176553024) (lf 6493992592248802672672) (lf 702645114753925252)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 8855446067257749012544) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 7231844327605877866504) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 139653010251872) (lf 8191246172719034187814) (lf 120409073868947)) (node (lf 105015777091763) (lf 1008926174841929772) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 8855464088253328293964) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506477) (lf 7453151215494289850380) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3187075) (lf 7969732111551181389844) (lf 319495)) (node (lf 2885984291) (lf 918817892505059352) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 1144050656874528820) (lf 106115691323553) (lf 106115691323553)) (node (lf 23891583012) (lf 118756383326216) (lf 23891583012) (lf 23891583012))) (node (node (lf 1187857) (lf 119858310512651) (lf 7231916392896497319958) (lf 1187857)) (node (lf 1515697) (lf 918836589034569756) (lf 1515697) (lf 1515697)) (node (lf 129206509461699) (lf 1026943872825852000) (lf 129206509461699) (lf 129206509461699)) (node (lf 9372026984762365821102) (lf 114362363281476) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282175639) (lf 123154362794056) (lf 891813892027105312) (lf 12282175639)) (node (lf 11216124826914795126800) (lf 1144050655263916060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 1117004865827602504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 7305658325498614562824) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305586188) (lf 6641530511643681980440) (lf 936849889374634032) (lf 1279039888305586188)) (node (lf 106115288719541) (lf 819754093060210740) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569931) (lf 17047437396) (lf 14698569931) (lf 14698569931)) (node (lf 3244351) (lf 6125039685380314759180) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138699) (lf 102264782127115) (lf 7453277320681902964756) (lf 1138699)) (node (lf 10773132750418740527108) (lf 1026940572009267224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 128655074951222) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 12349259798) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456905) (lf 1026919677798285323) (lf 7674737329858134196246) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 9150449837458353291292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920104460) (lf 918839882200711232) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 7305541231908302716936) (lf 2023603) (lf 2023603))) (node (node (lf 10330573015638421438472) (lf 14630838356) (lf 7305658340891777351716) (lf 10330573015638421438472)) (node (lf 16174686353) (lf 119859251085356) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 128657893621832) (lf 1794259) (lf 1794259)) (node (lf 3326231) (lf 891813890416492552) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 774702704428941336) (lf 909834889216999492) (lf 6375612447)) (node (lf 16711688377) (lf 8265006135112823734324) (lf 16711688377) (lf 16711688377)) (node (lf 1576312652513787934) (lf 139654083772500) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3457353) (lf 828759097855049740) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p38867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0e046830285f7023417d42fd811a0bf217fc08d05fd495604692548603023418044b980d212e20b3c06502cd01f6031807c8153022405440a78112029a056c0890159493e045924e8387022c0e141c1811607020e3c08b038d4ce60c29338a497019c925536d82f608ba99ac065041e062c0b352e5a66a01c20c0c20f00ca060497241b1810604340e681b0a6d7195401747bd90961ef298ac0eb26294da6032820f0312059a3d8c7b105d54d9e321857aa6cb084c31c8250a6c715fc2f652d58d7e1ce23f1c1050aed1f7e41287e28f570cdc02f8203083a4b543d5884f0fbd4b8e10392e2900f1f9440353618ebe1e1642f8784a6bf0204072830d007602529aec10b02d6053a9adc20f01b9495e0469256a6b30124930476d868e1b8a156c05f055902fe3b680bea6af041c29980dca61b4c3404c535586d203721b5c36b01b94d4e31c85b4a6a31fcc3a9484d909a1fc43f7845a9023016c408534f87d60f5297ad2f5017d4d2e19992d49007218440147f7811a0cf406e44e9811e13a23b5c10304a112be33984ae8ecf02fc3b3876b10be213c3a987f7269612b29a6c3cf089913b604784ec8abf13242af53478406020c9a3534b800a01d29a4c3b525c54d1e08783b50e854d160188098a51f1d5c3da481186c24a3c96a4561902215823b8c771017d4c2602d817102a112be98484aea5b31d9c05f47afa5b20ab23b2c7650f5d4d0e02d93428f8b1d5c3e25343806a01c29a0c17101d20cb4971530188a20d82971c05b260220943d782ab001a000c971530180b61d6c3be9300a5eb4bd4157533f80b605c40aa47e190821f8299ed2f90f114bb600880bf25da1cfa3dbc8250f6d4cee06d857aa673044499047fd8fca1ff2986d30d017d1da63b480bea66f4cc422d5335a63608b2999c7570ec50ba604282e8a6274be43cd4765904a1d9218ec08901f20c74989533190aa1fa23a4c749102928769978a1d186604ac566532fa65e04a40968b2aa65f29d409789eca65b16e40c685ae8e9f1d3c40e528d8afa18a242ac85710a91dbe3b780be902f218c40b47b18f624a341ae532b87ce1192994c2c107a94c9e2b586f8a64b085c226532388d64bce07b92f2a61703d49854849818a032c424532180ca086c1e18166833b067422e80fd049d4c7e42f87b0a63b213c3d5531b8f361d5e4278756a62b017c98a474380ba1d0a98cc1050c86095a98bc0d908994b261cd8779a5921c7a3a1c0bf0ed61d0c3bc8156832701140c95315806601c23b0c8610ec14b46968835ea627013405347b390c21eca97ad2f50f554c46122846aa61f07e40e780bf012e4c363b3885f0ebd4c2e0448043014d4c263fe8749817e1d243b853078ed602fa982c84f0fed4c0e23984b0a60301c4000814ea5ff02541ae92fd8ec221843e152fb811e14c406e52f7a5ee02fa3e4c7c9017d4be64278778a5ef1de497ac84f0ed51f263b6877b029d1d163a287c8a5e702240f688488eeb217c3ba52e980ba4ba296fc05d006a03a40b88071259f02fc96787528f1721043c547a7a5be1e9a978c34907b14bbe42f87a68f0f21843c347f390be1fca976c8610ed11e5e3cb822ea5d703bc11680bf259e1e5a0e2c08b03894ba608792e7817e1dac3a1877902a14b960888166a5c7053c03892e18eea4b7e42f8752a5bb03bc96952d7811a4b5a96dc7450f5d4b663d780bf0e8a1dba96bc34505fd4b5613082aaa5a70d74968c0bf0f824b3e42f87669093012c05347db818e11323a6c74d1091111e14b92928393022c0e44445888e035c222475181b21122136c7510fb509ae135826d0e0d1d3e3a7885aa59b089c31452cb82be0f62964c8530f9b218c3e6474b90aa1d2c3f48452a58f0d4422952c5820a0952961c38507554b063a7882d0c514afe133802ea57b20b43a787ed08a9219611584548faf21943eb52bb902e218c41452b9845211523e7c7cf08aa1d2c3f452b787fe1caa95ac56f0df1206642b8818a5671c2439a47818e9e1e02958c41108260e4c17e52af8f224ab642b87ce86db0e041b680dca55700a40158658a55309c41a382fca54f0d1417d52a586860bf2951c71d0c4e15f642a8857105515ce2b980c90af94a8600b802b093d4a7e80a830d23d14a76132826308294a6e2088415011a098c1a282fca53310a420852978bea094c128821108c916de23e85b6a52b023c29c847d09d94a4e1f883a8a52319ec383528f8f4e4a3642f87c08fbb217c3ee528b819203641285285a50a16d20c9c06301fa064c03e477b90821dea944c4b90cf61a0c3835287870e0ea2942c2130e22187a941c0cf01aa00ba133c26504ce1c1a940c7290342176293fc54301b949f637d87010b6549ee07e820f0312094293cc1970bb1208642f8820a4ef060493ac111027d096606180d104a9094e12c80c504a549ce384872aa4e314d42bd526f81ae0952936c103070549ae1a086e08b6f023c29c84e48b6316dc37e85b0a4d314d42bd80c50c3d499e109863504a1497e047847724bd4996109863b0a6a187a931c0630a6612e2930c063020201f292fc5050a62139292ec5810b061c141d4925b85420a3401752598b9a1c8292bc34705fd495613482faa4a71c7c928c65f10a620ce4318832a49f04840e1524d86b21bba925c26906860afa924c3590621491e2a985571b71) (ReplayFast.packedGroup 6 0x84419f845f08855296230845d23c5011e023807ca947173c53a549780ca525aa50d48901ba022c20a549f8dd652763a68858a93705b40bc90e4a9331a6c25c549780d216c2a4ac5410e6541c6196833120e11a1e2cc84810e661a1c25c5493899a132487c549180a2050a346c68d057d523e100810f03654bf601d92fca91b0cfc221548ba6f21d8a9e5d33301294f160708031278a18ec2ba81cb27955226046834501b94a563569294a90f047c20481c90c261112a41c6352905521639f8754a90707c412a5481806601c2973c05d25cd51fe13082e8a8fb194438b8706a8f70dd404f8322a5fb13cc186809925fa0d7aa3cc6e706c1516e29c945aa8ef40c4819859920594bde0fd92f702a951d620592a6a8e71c341f2872aa84f509c3135471a55a1fa2a37c423071a103aa36c33f089951ae419865ea8d30dbc2355467826e0eaaa32c28f0751051e08981c08283051c00b8140a8c70f941eb5461868a112aa2fc0fb0af15176200872aa8b711f425c44a78e161caa24ec49d0036129aa2cc04f0a1a11dc24f54578faa0e6aa2ac7030cdd514e201872aa8a30e1c20a544f90661972a26c4950a01512e14e83aea8930e1c1d7544787e60ec2a22c15f28871c642dc54418e320f5aa1fc297076150f61c283aca8771c640af83d6a8730bd420a54378c921aaaa1ac24508cd50ce4148626a86318bc2bec57d0e4150be40e885b0e4150b61be846aa8570d14224542990a61c82a13c829102e1632a12c22b0c5d508e326864b005d508636480dca83f1c84a0ed33108a9506e1ac8312a8330d3436e5417825e0772a0ac41708a9504e17a86aca823184c39b540f85ea103aa06c26305f9502e0438081280950261b78464a80f50043c854058aaa13faa01c0830102076e11481daa80321543905325868a102c99253ff80be1fec98292db260e002415653fd810e14a441753fb811203dc06e53f9809e02a29e2c10527891076197845108394fde32786aaa7eb1f7c20e53f3a7e247bc26591e4a7e312fc26291e8a7df17bc2fa81c3002e02a29f6c04301514fae10a81190381179e2f3924ea7d31c4439a53e788a207f497253e5840e0ed40a7536b8cae4daa9f1c6870d161c1a9f0c7130e650f1e1e083c708ff120423f8706a7bf14540f880a8a7bb11ec24f53db8a6612e29ecc6c70e651e9e12e93430f4e0aaa9ebc38507514f56032821b01b94f4e38886090e6d4f4610e8166a79f1b4439953cd8d7e1aba9adc06526b54f2e2778096a79303840188070a78f036c2ba53c58c7609529e1c21f08854f0639485d8a77f080c0d953bd871a10529ddc42701b949fe10f927e8f6b097c17487b505014ee609f8147022a0ea29dbc6e10dbe4ed632786b0a7671b0406e53b180aa127a3ccc22f012e1d843cc53af88f6128a9d4c54327514eb61e883cb0e0d49fe1a6927ea7571924358531ba63608ba9d4c73127394e9e27b8096a74b0e6c3e687e708a54e8e2998574a74303ec0f9851501514e7e01684a0a6274c4c0a84797905e1e5a2b0c82f0ac14e761a686e0a73700a41515399826a0a1c017539782a24cf40d95389a712110a9cac30501554e36130938ca72716a4944528fa51e0ba29c8c541271f11d425c538da63e0baa9c5c44508861c449c4c34d0e654d161e19344a70f1c44399538584364e0e0888166a70308040a8537f8e620d34225537d8052046c1d582a2a6f719b42515301821e07e4980875ea6f31d5c038537788ea128a9bac0710f631d4c3ba883e80070c24195808525ea000c3d85373a5f205429aec10504a14d5e9708070a68f17d412a447b88f611e43835345a642046c20a9341888611141a6930f8e22182439947b58f461ed2986c32d2613039401d830d25e94c0e08285748f5b1eb43bd8156a6031e140d947e18e320f521edc7e10f590f4e1e986ff07b54bfe08781568fc31f8420e47b186561ec297ac08125fd4b7e040930c8f5f017c3d752d980be4bd294bc0e3261d4a26034928890230cb4408486383f64b7a2afc0ed0abd2186197930090bf14bc3004857866e4d1a427c5272605212e2fc9296908707ec9ae484180d24d5a41fc1fb261120f60fd9340895b02049a2407580b601d2038c05b00e101ce02d80728557017c1554099810202620d9c083036506d604181b4812b020404a406180c212b2258c06109610ac602f82b0855f017c157415780ba055a0a8c05d02a1054e02e815282ab01740aa414f80ba053a26ac08709a9025e0408096906f155427c42eb810a0baa3ecc8570fb120d642b88349013218c40447b990c61ee23c7c8630f1d1d0642787408f47213c3d1482f90be4b6239ec85f0e79200642f883e8fe3217c40047ef8fe21fba3eac7f10fa91e0e3f88782905b20bc416481d905e2072407c82f101d1e564178794904f212c41e480d909620323ffc84b0ffd209642588368fcb1f9441348158fca2052411c82510851e9641287a48f432104411479d90821e7239fc8610e7d1d1e43087a080231d1c00847418e82004239fc73f00211cf639e8010a5cb03a402d92e4a6e3016c0fc80eb02ee00cc0e692e4a6df0d1435f842906054d2e02f934a836307e40d8419d84220672954c08d25514a9604692a4a54f023495344e5811e1392057c089015d02ae04480aa89cf023c27344eb811e13aa15fc067057d)) (q (ReplayFast.packedGroup 6 0x18c040808710de3bec2868f808fe70ce41968f890de63dc2030d5552af61ca4030806900c6008400987f31efe554c86847f380c6008400984c309761fca257d0d11efd0186abd87f52af61ca403080d101860074009816904ae052c2579557028512be0688061018605a412b957b0e525554034806700ca018c02c886d127e242c8af914b1e7a42ec8b2851f076a03b40a6915b26fe459c19c84ae8feb17544434061aaaa01843fa85d52af5227e1bb846a8feb1a8444f88868fe7554c7be4061aaf6035406880c300d2019c032801d002605a4394872500c2553caab83d90e0a050c2dc861f029617cc128449780c63df2246c4c902da439a154c0690552130c2649094855301a403182a79e2a12ec789414b80ca018cab94061aaf61ca4031802100261fd434f80610946052c4af8983092e26b20a5d57b0042004caaa869f09461ca4032806300b21a6c3f9886d1216254c4b089650d420aa415389670aba153c7908f7d029a052c24647f38aae1a84031898b1386125e2498f7c891b125c24692ec80c3555407687f50d3e55ec39485bb00ca008400984a3274e21b44af890b12a6258434d86a112ca259c15482a70a9e5314034806500b200dc24680752b0a1d4c3f980611d0156160a6814b25d95316873944f02e253129d3c06921a3130c26491fc8feb55ec39495552b0a1fd403380210026554c8d347f581da05a406880c300d2019c03284c9006e43448d4817102da147c237914b20ca018412881ed0fea072c7fa8761274d561603380631eb156060968590aaf75374abd95552b02129c1ff80d10186095c03480630042004c350869f113e560c7d184bb09463e62ac1c06900ca130c880817122e9227e44a8557113d5606a6e957b01a2030c0328063003a004c44384a707fe0fe412b893f21863d1c0b6814320a155fe9a18753055220baabdd4dd2af5555e38683e52aad55ae034806700c613042668f5eaaab5554201956aaafb515c32f557980d2018c7d886731f454916068806900ca441c91d83b50ce648949bf9244aad755acabc955501aa0344061806900ce0194031825705be0b6c34d86a10af655ec7d59107238248ec8cf917b23e605c449f832d10ce22742558862aaf755ec44a88870b7a2232abdd57b0b8a17044af557b9306172c4a9557987fe5552abbcf8502e63c82ab9c7ad2ae63c4403280632aeb05ac790557380ca1eb40318f3c8f5b1eb40b8817720511eb6824816d21750ac63d682b0aae305b4876556f818603542bd85750dee212aab6c16d02e2414aab5c7292aa924fe4af8887045624faab4c10b25cd559e0b88177205d5596956882aaac717e424f5561885211a2aafc06700ca10e4aaec38d07b9556e034806500c643a47bf817122bd556614e9455a8aa0ea2aabc06700ca0e141ec55558d420354061857b1da5554e34f84a2a867546ca19555181aa030ca7c554f80ce019421783d2883b07f420e53ffa5c205529b0c32d27fd1ebe19687ae83670e3420840e781ce08140e893a726c206caaa6c25d06720ab2aa5c04301ea01f2aa4c5410971551e32786b2a69b0d249a655458a1a550e23b84e4aa83040c22f8255049e18e40d441b3821a07440d9553f8e261cd2402c4d50d72208c402553d810a020c7b7840b1e694bfe10092feaa7703dc0f180a6890b16042428706aa73079c0a353978402043c0e6816b272d54de115941eaa6b14f4352848509cd54cea99953513d604b45945535825204bc539553394362b2c0958c30aa63513c42946c58d8a54be3878732aa5b1c64383552b924a0e72a94c7d5073d549e1f192c2aa4b1c4c2178736aa47516c2dc552189221972a8fd51f104a197aa8fc7d1073d54761089488aa37124ca275519908a1bba27cc65d09f2203c41c55178e3216baa8ad2ad0739544e0528322aa23013c05753b5811e02349da550fa40a3e2425f920eaa1b09d432f4835906a211aa2bd4571075542e044808d053a0c92a84c089011a0dbca83c28f063d541614783b0aa0717f43155501882e1cd2a7fc30d1ff553f6092858ca9f7154c37454f98de215eaa7bc69b057d53d62e884a6a9e7092c23554f18bfa1ad439c54ef892a1972a76c81d0b1540d624a858a9f77412481a81cf1f7553ae2e3812d29c553a609794e3873a1f54495c85d0e41249641287d091df02240468377064522c6094839c91030ffc49b83fd07e22204477892b116204a41ce87d3103a24942e3858c925723bc44094e3048a24ac92c88530f9a0e740968924a9cf1634a72c39d0faa207aa71c08900460054045814303e9538633c8706a9bf1754a6ec403094d536e3a686e8a9a7023404494d284db0eec136871ea9b3023c04594d78afe184c2f654d5811e02349e654d386de0c8aa68c28f0649533e1dd872104db09b442e54cda85e1632a65c6bf0df14946928871ca9931c2c2ea872a9fdb07447f6493d811e022c494857f0bda184c49e54c7a11a44b40e8900e84df09bc1388706a98b20a431454c3810a0cac3b754c18a861cc43704579820e15e239ec05f04ba1cf2a5fc673096152f627385f109d952ee0438527105d52e619b820b260d52de07280ef1de109fe12e827ea96b04e41d854b3842e102c0e054b184220372a57c10304260372a56d20309924852a55d08b0992421218bc33d062e52a613182faa94f) (q (ReplayFast.packedGroup 6 0x19cc858496181a2030c4b05065898a12fc7ec90ad2132019c8358065205e01840108013003e176494084a320ee05a4827865b20ba03a40fd8035268609743a987550eea1d1c16f8155107e0a0484083b5021e0c141839093207a51d483c4fd981aa030c2ba857b2aa214440339067213e19cc19c852d09de1b942839169212d201612c80d5018601a40338fd92116421c832857b0aea12fc37284ef210a1414aa89089211e149423983390ce620127eccfd922ce065c8a2516784b20354061806900ce459c8d6920b242a12fc2bd85752aa2480c37284ef2436141429683390ce6484c8b4c4731009459e034825901aa030c26284cb241247f48adc5110ae9451603085d89fb301840328fd902d2172c2ec9144a29f439c8a5c17122b94516877817122c53f6612c806101aa030c034806700ca018c7ec81ab1146172490590ef235a48548b184bf03f615ec2ba80e924061bc437b850524364784909852d0ce611cc9b084b0a2734a8c451511589de01a4033806500b212fc01b91a921d2457c8ee833901d207ec03887530eaa1d6c9fe87610e8a481c1b085090452025c80450bfa4123fc625f92009fb30964033806500420074009801f1e2612fc7ec9217235643b48b092010b36164c07481fb094641dc32d8667231e1c1c01a934304ba1d4c3aa87750e8e20fc0aa8283021e0ecc1da839922560e5c20491f89fb312fc06a80c30aea3f647f850778042004c9bd4ff181aa030c2bd84bf0042004c4af80d5018615ec033806500b2469c873915d2aa21bdc07481fb240a476c038852d067219cc3ab93071fcf4d8400584b09fb300c401a8fd90a2a401a7ecc0210026128c289866d1fe13c4e06a80c300d2019490490e922be15d40748899224e043c41f877b0eb201c401880372012144c8fe489981aa030c2ba896701aa030c2f8857484b30184034806700ca018c010801d0026007c2ac882304b23dfc8d490e9241a1334868920b1132421c2ec9279094605a42cd859322be196c333866d03f61c1c8c68035268609743a987550eea1d1c41f81550506043c1d983b50732449c1cb840923ed226612c80691046018c7bf84cd24164344906806521d2019c8d4854b0aa215642ab806101a204940b6810b1e261d4c3aa875b0eea1d843a293e523ee3f648048fe71132068caa081e32702449a44cc82300c601a412c8f7f00ca43a40b688989fcf019403490e900c6049403391a90186016400991dd065a0d7c18280ab014e14349038087105e176410081a303c6449a7ecc06300d23dfc019812501a2019400f8097095a072c0e981d1060a457c89394752a82472c18491dc9e27018c0348f7f00660194874816d00e127664ec911503a23f9a4ecc1d3039a3f624c5c69d094109664c584cd00c209640b489d91e26270cac14f2b82e245aa789c0d101863c260f782509ddf487442b913093b309640b4898b099a208c030806900ca27640b685d922012766411898b04b213340b4806100d217648524785aa621c8a12cc98b09921334411854b0aa215642ab806900ca008400989d911320964251878484b3096426484cd00d201943c2d22b055243cc0d0803302164dd48b54259899a196c034806700ca19b412c81a10f0a43548a790690066042c9ba48618be2259a3c2c1a10cda199c32d806900ca007400f89c728ee42fc88190cb0066166c2c9825d26861c1c3a987550eb61e143a3874505060e6443090f1077e0e5c20481b1216d2186034806510c20b7c87049c78cb601a44e38eef060a3c2403487530eaa1dd43a3815100020034085828120b53bbe0348eef0ea63c269a1948120b53bbe0348059003e1dd40a88155000e042c08783b5105e40e4848833328ea41da4e3c1a101a201a400e801f0172081c10081fb22d2451488a91770b36164c3d3870707661024a4383f3072d0966034806700ca018c0099101237a42940d2919b0066042c12e93430ea61d543ba87610e8e05449f282810402488c182913908ba54ec12c901b0396025a44cc4c9099a208c2a5855900c201a4451872310a6216c419882d0c52197444c85d9138e48aa740c4dd0d5527664c584c9099a208c2a5855900c22764451872310a6205c0928e5b8b222232729c3b5066e4bda4ecc0690042004c0cd8195245645d425189c780ca01a488081fb00ce46f400f865b0cda466c01a934304ba1d4c3aa87750e8e20fc0aa8281000e043c1da830510c644e4911833328ea47624c5c0691046018c72d48238aae018426084bb104627643918853102e262a3d7c6a305be0b6c3388f731e9e09743d7498b8b16262a4e1c19b0bb125860d08256920b4a3439148238976130c2a585510ab2155c030806312c23df47cd8063097601942618f2309823e642ec928102d2066c2cd8f3f055207ec08581510eee1df497c880310461e6c48293971e6217a47ca847309a9241603180651e4607ec0338f5d01aa034400e861f13863cc40e181c90396557c1168905089e3e2c9bf8f9d067219cc35d49c38106215c9748f8b06721cc47ce496781a200742fc81c292cb1c142dc49618042004c4afc69d0945254e16f86f8920b01641da833710d24bda472c8e5120a09ec4e3493f90a61f341cd490b80c6394a443c86f1e163bb40e78f0890df21bc77881d11e5521be0e981cd1ddd21b613d86648feb) (ReplayFast.packedGroup 6 0x45b2348c02100261a444d984c313863c24786cfb1093d3c260cd819722c9270e91a864322e126ce0348021002648b490689ad893e20f60cd8fb08d231a440348065003a004c074883d241a440c0cd81fb028604fc1d381cb0f5e467241ec691098618f441e495f85be47aa41ec0e900ca00740099235242e44240cd81fb20ee04fc8d081cb0f5f4c6c9a146918042007400981690d223c2424f469180d2019434884c3245a43cc31c8f2a8d231a4491a90f70c7205c48b646918c6e190c87d817122e105560078061136e05544d685bb0e3a214c40b8691097e16ec3d7469180c226b448589c3001e01844db8691135e26b42dd871d10a6205c0aa806700c63d643398f892aa23e0c25d87af8b22260a348c9ad0b760554007806110e2242c06a80c300d2019c032806300b20084009895f0f5e270c80e8f871e4249e42ec84a30e2a3cf40b486910cce15ec4d9868f1f06156c28f8e531ef61cc44dd47af921605544d6895f01aa030c03187af1efa12ec84f8f828f5f003c4858155135a257c2dd8061136e21c403280630336225441e901d1e463c347cb851f0d3226cc2ad872310b61e040bf81fb0d2a1eba786c0d50186427a41ec9ad121605544af869901aa030c2bd84bb1079257e01080131e1a130c06a80c300d21a642bd895f217d26b60aa800f00c226dc06a80c300ce018c4c185c31ea63d948208f990976124c7d59031135941060078061136e260c2e184891e2540c62bd95510d2255e44d74f53801e01844db89830b86055425f89831e273d4c3914155801e01844db890b01aa030c034806302aa260c2e18f131f4648ac2648493247641044d64f1380c201a403192790bb205a40cd8f7f21a23c4a0cac7192ab90556007890b2062151c03089b71e1e21c4034806500c6008400989830946170c0aa89d31f46482c88082db138e1a7416f89b323de1534196886322ea06547d841558042004c251887100d2019c032806300b2270c93c8f7f2ab646a4874915f01da07ec83b918d26861d4c34e86950eea26cc4d781550a9a55fa818c00f1216008400984a301aa030c030903120831a742bd503d899e1ffc72e50338f9a0e72818c9b700d248244e1923b0b86260a4e9c06900ce46f4ab591ba938f466c2669198921740c4485806900c63c544e990a3210e133485287290bb2003c485806913a6428c843903102d201a40318f15099a429407682a900ca40b403390690042004c83b84a30cce271c2a6869d136540c6485806900c63c544e990a3099a429431890a6914f18244534f5390a6205c2c84f1d85523c3e0108013093d274e034890b214e18cc007890b0a8e018c0348f1501aa030c2bd85750d3a26b44e984cb0a2242524e9c061136e1c7442c87ff099e124c4c1490b921612fc261800f13a63f6485784c509860344061806700ca40bc845906b215a3c3c44a8171209e095c22e83e721260ed44874f0fa0f20ff416f90672101274e48584bf098a130c4e94f0d8d2a128a4e9c06700ca0164010801313a642cc857906f206642742e98643093e41dc829956d0a0a4184074934310ce17bc855803504ba1d544b384732082043c39f49d380ca0084009860313a640bc84c90ad20ee127c31c905d12ce413c81e80e92ace043c3d8934293a7018c0328021002618dc31d909b206241440d2849f02e2144c4b38fc303ea40fc0e7887291cb018c0338f0d065a201616f8f0e8ff31224333865d1359003e031862104b2201403088e513a63c4478d85d903423c2c0b480631e321884005c06500c63c1c0fd80d5018615ec0338f0d00d23c5402c86f72aa23c3c78e907101de14b433987f90962002c00792e68ff31fe4982877b260e001c0a849d391ca1884030880500d2018c4e98f7f13863e8a72ec8590e392396310806111c9274e03088e51ea6397412c880513a6018c858914585b63d42858c0d501863ec42ba4f539cba018440280630bb23e1272ec06104b2201406a80c300ce018c7a98f831eb215ecaa88e5d1f113d4e0cd89d3100a018c16d8f52a0cb1c84451501d80ce018c7b289c31eb139ce38086fb0b69274e06a80c3100a274c2bd80610dee39cc4e1827500ce018c1724fb1803a004c784c5f9027d39ce06a80c3100a274c2bd955104b20184472806700c63ec47b28e5d8ce61a6483249d384b220f60318e5c900b01844028e73138620f24afc061138520f612c883d098a4a8c4af49cd866e4d224afc83d098a39cc402825900c20354061806712be525c2bd91c105b6467c01a825d05be47cc075832d139a228c03887a707fa0fac3a9924525de0ab24e6c06723820cb4032910701a2030c0b4817122f6094412b81cb03da113c984901c92bf20f426284bf04b2018401080130d3227344e9895f1d5f48ccaa8923893a7131433980671d5d20f6030883d11cb17242de898e907b2014739825900c2035406880c300d248ec2bd95510dee49048f792a305b61a748cd883d22ea0654784483d806a01a403391bd01d60ce4032910101a603440b881fb107a228c9a4807107660ff41fb92230ea6274c9c688e508860bd48ec509f8d3215ea832d2a3139939ce83280691ce5425e2848fbca0cb201412c9064a0f30b6c82e506780ce41ac19680eb04ba019481780d112c2413cab381fb107a4d0c9a483b30ea6424c977937f055a)))) (q (q (ReplayFast.packedGroup 6 0x1dc27d9c4cf0506417403480631f663dfc7be84bb0c7a3e0a7dad4b31e5d17fe03180691efe14ac2ff4fb3899e0a0c82e801d002618f42fb82a9033604fa78ac06500c63c8c777c4bb1e4d0aa603182a91e3120f637886e0899f41740348067107a133c8d489ad20d1133e82e8eef0c7a3bbc41e905d099e3c540348f1d1e0e413278ec0d5018615d406881a11e2f17e41284f15907a4174034908722be065cab744cf81aa3bbc061857b0dca15d42678037107a4174007806900b2088407481ff1e2a556caa886f700e2483c88a87530a5e0ce4438882e9e2b07fc07480d5018615d4034806500b23c1c816817120fa5544854852f00e21d4ca5d882f2142020484b4f0783364f02777c4cf099220f482e80692412428c4d6c19b0e5226b2776c1711cb74c6c03849ad803a004c09f89a78bee1762427c30d0131133e41e828320ba003c03491fd212a133c42789a70c7e45aa4d3c06923fa42540cd806521e605c44d6484f80d248a429080ed03360194879884f136618940b88894909f01a403391b100ca43cc06880c304ae094422e81e11ddd133e0348283107a47f482e909503364f04141883d00d20194879905d0c8645ac0b8854723fa42540cd85bb099e1ca43ff8e5d114520f641e85f5109d26561969296907b20f40b484c3097e0a0c82e93c102d201a403290bf21ce55bc8a5483d898612fc007852b0506417406a80c300d2019c0318059134e082441e90bf234e26542bd95510dee543c8ed867301d63f9c00049958ba626b241ed05d050612fc261883d0336174c72d483da0ba213c4ca93c10ad620f273ac2df23cd396e7ec9098932b417414184bf0986035406189ad0af6426425f899520b926b62dd85d111463c4c44647e58fca05424cac5bb0e5226524d3c5bb00ca439c815872903362656451872310a6205c0cd85bb1cb52396321915c909f130c25f828320ba201476f483d898612fc1418ede900b0354061863d0ae90a0e00980210506127a2adc06700c63d8c0788f3a85070a0c82e883d13290a0e007828320ba26542ad88e50c4214ac03188051e323c5428986431dda3c2c07189ac900b41744ca800f0506156c4728f07041214ac16f8805109e144c73a484f80ce01647e08fb71f7214143218fbf1f6a021c0b88000900b14ac2778f0704120b7c03380590102038440285050c860b6c4d39063208e41644278171268655fc9ff49a781c200c4040806700b2269c0b8800100e241543aa830d0ec202624d3c06700b241144d39042909f0164823907f20b205c442793512685201640290809e0f13bc032902f0a26190c7d9902103fe3c1c16f90269e0f01940318f0701c200c4033902500b2269c16d902291cb156c14184891fb239d2402c0e10062019c8358059134e41e22adc00f050614ac4ca905d00c6130c2ad86210c4a4a04785455b80c63c5447280651e0e082427780590ab61d2407988048e931d242b1455b8ab626b278ac081010e3bb42868f16935b018c47280651e0e082402c90ae8507265482e800f00d242744d690a305061884312928120990a0e03480631e2a41f43948065205a082429080ed00ce41a402c802100263c7485393070ee21d5c3d1931d102a0a0c25084ef0ac61b94351867105b60ab412e905a8507196c336905b006a09749a1828310c60aac0b48399209a0ecc1da840508ba424278ec5f11e3942be2ff8770a1570974155507d80ce01a4834832d05be41f2853c0d500d202040438fbd2a8a42824d6c99520ba008400989aca13f1bec2dc509da0ba18f406a80c322b5424e40184d49e1b3c4484384c321151f963bf85ff8fca17fa4cad05d001e01a40108013093e17d428885f1213a424c84392091e1a065c4ca862522bd427603180210026127c2f885110bea3e0c7888f0d032e26543128f3ca1270084009849f0bf2144400785fd00d2019400e84c32116051483b83a920e31c14837c6ff0b71419e8308f7f099647f2830c4c5097a3df23a7c74f0b15417600790538bfa525a000c0eb065a20bc9738753000201c2827c4c321593cae0348f2b1217242c262901d89864852485d20b02ab1334904400f82aa003c485901d098612fc2628f53246e18cc919492587422494332501d82aa003c4858069203a413c26584cd1ea648a2827c069247613247a9922a9317262c2bb501d92160554007863320394106075806900ce45fc7fb803520630c34a4584aca03b01a491f84cb099a48b4318923c9f63486416f91f49eab081c9a4490b801e0554034806312163d547d18fa1098e3d4c7c94f5580c63d547d584bb1ea63e627aac063098212f47a98f969e1b00840098f0c9ea7008400985f5093d3cae03480631efe3e142608f828f871d1c3e14f098aee0084009898a934f0cb412e830d25be02642558763263a0ab2195c06700c60cb41958f549217055400787798c66525a348c779073918c601080130a22127a007c1550c7a003c48580630042004c34886311f5a3e1c25d819b1e1a3e6a318c63102a91ebe7d384f51e0506ce0dd81b28d231a44007806300d205547d28609134d1a46007806300d205543018fa4801f0554485800f0d2212fc26484890c7a01a4032801d002642fc91e90ff033618e40a1813f22e60e9c0e580e902e207ec3d791988d230554485800f0c621a424d9d16b0986) (q (ReplayFast.packedGroup 6 0xb7c034856305b61ca40d085bb00660494032879901da01c43a987750a920034870810b27ca52948f1896110fa18e41d991f1131f08240a7454980d20b6c39482df00660494033806521aa4694085806500d2019c86a80ed0342219c02c80710ea61dd44c791af065e081c41785490a3a2224820850d2371263e032806900ce43540d0845d10fa25841d98639029e08248df400d81da228c1108125065a4c543a9875b0eea4bbc3a282db001a0ecc38e885910ba209c3f7887d11060974156898f0cea1154a3c498fa5de0cb412e82ad10ce016433a94790a46106c417488380d20194865919302164f9243ec0d301a21174221944908090036034806510fa1e9c15583e72196003444193e5283d1e6605d85630e52068445185bb091240f22b1c0bb032a01a43cc85632502065403480bb0f3218fc2b1498386b2116a40ac63b292d1e6616f879908ba20524bfc0d501a2030c0d0864310c709442fc8574902b01a406a80d10186019c03286410aea17e4128928102d24fcc0758863099643cc8d888152439218e075806900ce019488091bd244620561968f548f33035406186410ebb0aa42ba45638ac6133426592288ac748ac264923a8553034406185f9268d08ce31f89608447081c4e640bb817601a474c40bb80160654019806900ce019407481770552088c3cc8863017607ec86a90ff21c213243d9931521e61d543ac875d0e8e1e7440a823300ca01a403390d50042004c83b849f0946432c277865b04ba158c1ac828090c70654005817700d2019c0328863237643fc8f688c5821625fa431c195001605dc07480330f66396a3ccc223032a03a4005803300d2019443187b305be1e6487447b38c421eca431c2a9032a002c032806921fe042c0bb885781d200cc9ba47b182161ec2111c2a9032a002c0bb80e9018601a403380650026072c0e981cd044646ec87f9019226e07ec053830510ae0c7418c919923ae4d0c12e8333251d215e00e806500d243fc03391bb23da226498a93490ea6488498f94b328fe475a111c00b03a6072c0ca817701d201a4061806700ca016400984c910ae218c87490d51f9e43cc05480a70a1a0c1416f90fd21c22264043851d262a1d4c3ad882f0e8a088c1ae4863803a072c068800b032a132442b81c103a601a40618067002623148d48ff7236202a405382df0a1a46948dc80870a3a260c3a1840b22fe46bc197886293070b7c16d8320918b002c08581cb032a132442b81d302ee01a4462900905be400c4bfc7b126292316068801d0386030c00988b98be202a244cc069003a0cb419b833323c652cc8e34857839a072c0bb80e900d2030c033806500b2004c4ec911f224e42dc89880a903f6143489a82df010e14748929315065a4b3a3ccc1fb1dd90aa615481fb00ca01a40ff910303f242dc319889885530654005803301aa03440618069003a0aa42ba857b09de1e642fc85f10a22070c4ec88b910ae124c34e88c490af01a4032901321e644c498084ce8f33035406187718a2a15d2154c195001605dc074803305524de43cd42a98c420654005817701d208bc06881cb003a01a400582a913b217bc0e142a98396030c00985f501510656034806300163dfc1548fa3032a3d043b887990c7a3e823ccc62100c601a40328f2503f6042c0b5815125f21e6c06880c301e208bc0e581d3039a3bfc9f78f328ee3018c03480651e4a002c7bf81951e8207ec085816b02a24be43cd877d0e8a1ddc3cc8fa101e21ecc11781cb03a61dc477f47b38c4a09623b8c0f100c601a40328f2503f6042c0b581510efa1d143bd80671ebe030c02c8013014e0c143d98f6d0ee20c642ab854d1eea21c419680be8f67018c03480651e4a07ec085816b02a21ddc3d980671ebe0ccca3f479980c601a47a080d5018615d42bd86e50bf21e6401c803f1dfe144c7c9479989de1d84031806900ca3c9408580671ebe01642678eff0a263e4c28487711f3e3db423885888ee3030c00980a7060a019c03480631ebe0c647ba832d01de0d7a267c1d3099d1d0e06180130636029a2c4c08504c21cfa267c0e3012d0656034806305523e8c0328f25021606544b0844f00c601a40328f2508ba3e3410380671ebe11847ba832d076a055c9fa877c832b01a403182a91f460194792810b0bee0684033806900c63d7c0328f2501a2030c00e9365049e09447d2846108ba190c1048f751f1a3e8419680f3076a148442b87431e6621a40ca81c08553018c03480d10186008400982a90b7a16242e18f93093e1dc426785f504aa094420089b6899f018c03480651e4a05bc2dd812501a200740d284cf112a3ccc2d8860303851dc61548021002601a403185892ac63e4a154c2a912fd133e031806900ca3c940b785bb024a3d040d281cd10e50aa62dd806900ca16c42fe860300c20a0e4c185c9131d039e01f80e6801f074c3cc400ba0ba133c7d982a9001e018c3948f1d1e0e3c2c00581690bb1003e06a8fb301860aa42bd84cf0506003c034806700ca018c02c80131e223dfc7ac8f211efa14ac104846f2aa21bdca878f710ce612c43fe877127423bea154c4cf050601a403182a91efe3df425d8f8285530a0c26782a9135a41727e0c06900c63efe79f8f4509763d027dcc4bb1ec53c0e78184bb1df93ede7b984bb1eed1dc6040832d01ca) (ReplayFast.packedGroup 6 0x2c037816d0666018c005812500de052c0b4800d092e12ec7c186432add0cce01080131ea6127c037800b024a052c0b480d101863c5a152c0d50186158a037c00d00160194031806f1e42042c1528f830976147c7be833304121ae47b885ff0f161cbc031806f00160194790810b054a3e0c00684bb1efa1dec3bb80671eb2016483b8f4d04ba1cfc239850b1f011e2e031806f054a3e0c00684bb1e1e3df2397c06f00c600341528f8309763df43fa84ef1e1d1ae603180651e42019c7ac802100260cb407992e70fea13bc24f4333866601bc031800d054a3e0c25d8f7d1e5616ec0338f5900d201947c3863910461ae448783d313761cc43978f8907b219cc381868f135d1ae603089b700c63e1c0328f2100ce3d6403483b50d723dea3bdc33300de018c00682a51f0612ec7be8f2b0b76002c0328f210216019c7ac806927ca3dec1558f870c72208c03089b70d7326ec398872f1f1219cc4d7868f0ff218c64128e5c866701bc03182a51f06003428f800b00ca3c84085812503463cf443381fb01e21ecc9b983328bff00f416b8f4c8667018c0328f2103f6019c7ac8059003a1e6c983822f066e0ccc0e581cd1ef63ed47b442a580c601940378f21001a002c092863120c23e14152877f0ef61ff435c81a31e7a219c0fd878b0c4218dc2ff8f868f17018c0328f2103f600340338f5901aa030c03480590af655443f986f72a1e3dc429680ef017d1ae600680631efa11bc8308f8500ce3d6403486432aa2543c29694be854b018c037800d0c6241847c280d501861ae4321857500c601bc28a8efb0a0e0a9235cc06300de002c0328f2102163cf40fd8150854b0034031806f1f02149404384ef001618c47be846f20c23e140328f2100ce3d6406a80c300b2080c8498f3d0c8615ec3f986f710c23dc479780e504021da2101c0390102042c0fd84cf01c61d8c3af92f90e8220bc152814e832b07ec26793730ec502ee06a80c30a263c22037c0bb01d203ac070800d098606548ef8fff00de45520cac0bb01d2038400684bf098a035406181950dee15dc2bd82030a26239490142039fc6190c80741958176038400684c300d242fc13f900c8177002c01980710176065410180210026142c24f420380160034261806521da042c03391ab0ea600cc908808708e61cf483b918e832b02ec0ca80d50186080c2b1c64322b5096615182e48407018c005812500ca080a0cac7530eea1d540058033001a1314092806700ca018c02c81a310ce158c12c916321de46b4119884303f6042c909852508e606522b1c00b00ca1d4c3ba800d09864584876854983f6042c0a84195832a1cfa12cc0630016049403281a30eaa1d8400684c30066131406a80c30c7a15d444a84ef0a26152412c85fd2aaa44e22a4d0bb099e3f2a12cc00b0ea61dd4085825922ca0aae104815084b31ec40054195854a20ba05dc7530eea003426184bf098a002c03292032402439c08580bb0c8620fc8ae40bb801a12fc03391a7098648043a9880101aa030c03480630af6554437286f72a1e476c296867306621ae2006c00b01aa030c034806700ca065405d800d235243a40b682ab04b2434490486430aea15ecaa886e50dee483c8ee833101d64c543ad874506c2113c154425981760aac31f800d032a002c032806921d205b40858259241a08240a88195001a01a4005803301760194874816d0556152490480ed0ef61d649a19077231909660068069032a002c01980bb00ca43a40b682ab0a9248242dd8067235217f40308259136e158c3c58417076a0f4c487478b80d2477411091f708be251422c93310e45158e006806700c60d4483b82e48a93019403490e901aa034406180590c8601bc2ba857b2aa2402428286e50dee483c04080e1240e01c48ee83310a521d4c3aa875b105e1d843a2820906c2483422793c485570654005806500d2003405d8063024a242c101c1a9102a55ba006c0bb032a002c06a80c300d20194010801305be158c0068203293647bc26691ed131601a4037900301c200cc27782ab0eaa01c2155c0e100d201948708067234a00cc00e8761012e026416d81cb03a2461c892830b1132471c3d394b3076a478a101c00d0ac602ec0058195040609fe28b8f0e846700840098505093d080e101816d01d600cc034863113a64c543a987550eea1d843a382db138e08cc80c84cd203508ce12e8021002608cc18684ef0502196c250423380d2007c04b809903a2213c182830911064474a3a9182840703ac019806900ca4404266817921fe01c43aa875b0ec21d140378fcf040613bc04c830d05b6432a101c06500d2019c86a832d01aa030c01080130aee1284372866d06be0c34865406f8186004c9ef400d8ac6002c0ca80bb05be01a403281a112fe1ca416d800d02da01bc87f90e1219608cc878827f1f9e1e6410181e3021a42da13fc06500d2019c0b690d5034200cc061805901020c3415581cb02524d9413f91030f461484a5c42ab861a09741969309012a113c3b187a3263a09fc155839907661012101c06500d2019c86a832d12fe43fc0d080c300b2004c3cc81e30a9242dc3c6878b0106080c3a280bf0a9a14741af90fd060a1434055479981a2030c31f82508a93019403481cb03c64efc85b423388ba08ca04ac30d012900360ca800b0176))) (q (ReplayFast.packedGroup 6 0x8ce3bb815084070034030809900c602e47db832d000a01bc0d08fc101de07ec0b4800b0216030c02c801d002612ec28f87b3040611447c58333045e072c0e68f3129663dac04281d30e923c0c27780a8840703bc0fd823282630034030806301723edc002806f03423f0407781fb02d2002c085813104061ecc119d3130461080e04c832d03423f0407781690216080c9f283b50efa1f7c20e420380c63e5c01f846f03423f0404c81691f1e0ff40fd810b00c601644359313045a0aac1198f6f0b121da2098c06300c202e40068fb7000a01bc0d08fc1089e1144098851f04663e3a098c06300c202e40068fb7000a01bc0d08fc108a204c47818099065a03bc0fd81690016030c02c801d0026080c25d87b31f160ccc11781cb039a029c798830529663dac13082e90f6e530a199c1fb02164c4a101c1a11f82114404c832d01de07ec0b480631f1e080cab442ab80c600740e581cd29663cd2101c44f01a60344031953d07d6110a098c00d00c2026403180b91f6e0cb4002806f03423f0407781fb02d2002c0858059010200e40e99313045e08b43d9844f08a23e5c7c7846f046620bc1018773091e04c2119c06301a60344296852b1f5e3eb4a60937f0cfa19e41df85930e0d02e616f806e8133019c0318fb91eb90186002806f034205a4006800b097e08cc0308099017602e416f91568173019c05d914d0216035406193150ea61dd415591710c6e1dc204cc061001a12fc0058033000a01bc0d0816900ce02648a68fdf05b63c3c070913b09de0b7c8189148813301bc16f80610466001403781a1001a002c199809901c203ac7f040999e1e141427781a102d2042c06a80c301724c543a98775055602641af8fef0dca18dc2bd4099a62a1d543b080330952026205cc03302163f8405c82db227d0d7e019810b262a0cb43a9875b0e8a0d7c2548fe905b6021c239873d1fb912a608593150ea61dd49f287550ec200cc00e80b9012e0c240e581d105b6450489e94b3221d0cce030800d097e002c019800500de06840b4810b1fca02e416d914280c3002c0b48060855307ec08582a925f21e6c11781d305be4002156c0e901764d5c154c2ab12bd08ce006800b000a01bc0d0816900c212fc2618033021601a403389b322a208cc7f582db0172451a119c23305b6451a119c06722a200cc02c825d1e1e143416f917922b2021c2399485262902e612e808101c24d0c3a9877525de1cf40a884a901720ab20d2c00b00c3042c42b400580c2003400284c3098a12fc0d28f5324650696030800b000a05b4085812500ca018c15481a520a6229c11942a583a607347ed4233801a131425f9237046602ec15242a9902a0182152c00d001600cc262806f00ce470c80f92431f62020423993150ea61cf416d91a280c3414c00682a506660014262800b02da130c085806f024a019c032806300c2228c0d282210c5a20c43f782a923820ff44a582df23e64c543a9877527ca1152154c061098a12fc06a80c30aea019c154851108ba0fa48da921f076a2452199d57b136d0a9606a80c3054a15ec372800b000a05b400684c3097e131403386f706664fc48da8eaf262a0cb429686730ea6200435d433381aa030c8ad82a5801600140b6800d098612fc262806f00d2019491985b10bfa4a8c44a80672382008400984a307fa0fac34a890f248a26ba141c82d0c5d001615280b3001a0a9425e84c100c600147cb8283066600840099552866701a403285b10c062682141c2a500d201942e185b10c122642002c00b054a00340028815016701a403285b10bfa018414185bd0b8626da002c16f097a042c092806900ca018c0d285b10bfa12ac30183331e7e07ec0a887770efe4be43b087fd0f3602cc00243338042004c05d833312ce127a255c89500c217244514333824a018c43781f510e5001603280690b6212f406a80d300ce018c7ae888d0b7a170c44a88a30c12001444e8673107a3e72002c0d50186018c3388697096215dc002847309de133c7ca85091df902ce03280690b6212f406880630042004c05984ab113a1c5444685b50b7a170c11788a30396073434985e709463cc2152c00b02160034092806500c60a941998f47034a07ec2b1851f0a4a3eac0a88fa90eee08cc44687611f32123c01f8889099e14247824563854a018c005812500ca0ccc0d288671e8e01bc0fd806700c63d9408582df1ef20cb4230c0ef25cd0cce031800d06663eac25d8f991ea601bc00683330bfe002c08582a500c63eac28f846101a2030c12a85630d724b9c0688063001601bc08582a5001a0ccc7d5851f08c2030c12a820103ca3cda2ffc06700c63d9419685fe8d73018c07985ff85be3de22b1c08101063c140f18f3688c3019c0318f6500b2118422e8f791f220cb407983b5040e1f2443383e910d10cce03180671eca01bc00588150ac611747c88333076a0fa41f98241121a22b409788ea8ac7035406188150eb9125e22d862f105a1fb2152c063001a002c0b4816b1e8e0a947cc84bb1f561904199c0d501a2030c43142a580c6002c0b58f4702d20344061802100263d4cab1825082971bf438283dc80df002c031806f02960a940b6816f1f090a960a5800d00ca018c79084c521dd052e005812500de052c031800d00ca0ccc79084bf0986439c15295708667) (q (ReplayFast.packedGroup 6 0x163a438c8450dd121be3948f3c90d70dbc3bd48698e161c1a433d08f0dce422a431d4ab1e212186097812d13e5201e097880690af00bc1ca884f8b061c1a421c3730df120fe0978b369047160c0b19442902b124ca984811825e04b44f14807845220161ce947108b5200622d87ffa6621c7a3fed4ad1f091fe62b387f58a7a1be23f9c5bf0b211f961ba83268f930dbc19347b78b7e53a23d9c49b053e19ba3d8cb5b025e37f23d1c20d01b91e6e1bb86f88f3304b409789e88f1b0a4c337478b8b7a16fc6c4477f8b7a16fc6c7477b85260c9a3bcc22714851dce11481d88ee308ac4ef434384d20d0c18147658e721cdc387827e8ec71c2439b475f845235423aec12f0e9f53942c84749841a09523a3c371064d1d0e1a386de8e7b16f42df8c188e5f1734a9b46878b3e1a1a37bc29527311b6e088937c8db3039497a40b38a7a02ca007c0e3001d13e624884f88d7703a49b6400381ca000a35cc0eb10211a5e01d884e8d1b084ca41451d8bee4fba061c51d0185016610c80588133086404c467984364d32316c0eb296d17fe1a5868c895b0fc4a1f40e181c212b22f4c387081d179e09b95268b131004a6445638432179a2adc04b2741149635392a88a3f0d0c92a44d5a55e0e72268c5550c4d133e37f840e89570d4423444a984f60c52239c8550e3d11c6042808104f6118618a841d8f760efe956839a86bf0e341ea4333885e54fa195c47f27b50ba637782ada93a1c8a155c70507b10aa61c38410854b03ec056427f8a7a0d1c35486dc8467150c10f87310c3d08b6388857f0c2616ba0d2c051028906561528fed223105466f984951b8901be018806e821f03d49f640d58ca600ba068c5bf24a1030e23884f109a902ee33f954881671aa4a5e409584d24a92037c0e1279601c2031c44927c2110a02cc53b0bd2187a01fc1192641008632a84db0d55007e36c80db0db5004e17a8320801b020c087820125d9002e024807c800b54c438f400181aa030c0338065001600340378001000a004c2628033097e130c86c90f9220e02ec16f8fd321ca038400f85752aa213bc886867305b6433c42787652a99007e03280050002003400984c50986441c82986332215004e03280631e5213047938779016500160328063000201bc006803f003e00149408f1e800b03540618021002601642ba849f0009016625f84c301a2030c03285f900b243040d0825080b301944bf85112179007e01f800100de00340058151006612fc2618095032a13bc032806700b217c44b3801f0a22141c8698fcd216a43d416f80810a4a265486f401f89de019c032800521ae3f4485c850b20ee0204267810d220a007c8664195812a09fc28a8004812b05dc07484c30066019406a80c300ce00840098575000a435c250865b0cda0b7c86690e304ba4d0c3aa87610e8e025414093951fa10546031800100ca395204ac1d3012900fe31e8001001a3d4c00240118ec61e8c140400580ca3c5425f84c321ed00060068069000a00fc0ca84bf098600040088151136618e44e1820904590546037800d032a12fc261803f0002019c8d9800b02da231473a4011800a01bc006819509861ca4005816d002216ec832885b105a06940a84001800a01bc4bf8011000a01bc9e08011001606540b68867001a12fc019803f000a042c03780670c4218dc00081fb01d208b48db88c5055a0aa2116c621001606540b6800d021614ac3f2400180ce01648b8914d041214ac16f800122ad0656008800500de4f0431e800b00de0014008803f032a05ac9e0863f1f81080e0f180a8832b0044002806f2782004400281950ba2228a0cac011007e002c085800d032a12ec28f862100c622443018f9b04121f920cac0050b761c8c42c87ff09a20044446848f0bea22220a8c5bb0c5e2252098c28310b502e63a7872080c3205c2c5400f8072003a01fc00500de00440108013093e17d49e0401f8ebe11cc39e4011801a002c037800500c2007c05c803f0a3e151c0d0806700c600442ad8f3b1ec21ecc043813105be3d5a098c06300ce068479d81fb02d2042c00e815125ce4be4197832b0f363d6c11781cb039a52cc7964011800a174c006800b00de0014030801f017200fc28f81a102d216ec08580590baa00440fd80f10f66054443889b725f2394c973879b065a08c4069c74b0e4500460108013093e13bc28f810b00c601647a1808708e641dc79c803d04ba004440384d4807f00fc0d0816900c63c3c2778e570072042c0ca403f834205a4085806700c6034c05d8f011de23bd4043852505be00fc77c40d38342018c7a280d305be3dda069c0631f4e149404380671ec605a4085803e8173007c0108013093e142c00f403f865a00fa04cc5e9038500fe0fd8460803f01bc0028061003e068400580d50186018c01f863d0aea17e42f8896710de22f201fc5151009007e00680610132018c05c8fb7000a01bc0d08fc101de07ec0b4800b0216016409886e504063e5c237803f01a6007c9898233045a162439f81cb03a63dbc12e8f030e863d4200fc063003e0214041886b1ede3cd41f486f908d24dbc99240d381a60344031801d003e113c2288f8f0556021404380832a7a3dbc7d38f350606072422184490bd21afc1e287328557018c7cb803f08de07ec04c810b00b208cc39f825d2289) (ReplayFast.packedGroup 6 0x43cc2e185c714ad43cea518d68877f0efc3dd83109e4743dc79184c321e546762da93d10b5d18c63189520a33717dc7845199830216d28c9c0c7018a112a8c3cbd504f6315a8c1c2b507b145fe5d6827b185145e62b48571294145de1f8942ca2e30cfc225516da27a0ea28b5c581090a121a8b4c43927a5459e35a930ea2a312548a846c58c121b128b2c42927a545863dc8314a2b70b1c1ec515987ea119a409c8031025455e2eb945ca2ab10f40db8410a2a3124c6af5023892a408a8a6c43b0d921cd28a5c60d0e71408e2498d568adb10ec811840e8acb15b42b280dca2930db423551478be638128a2c7150e0e035632880d4a28717f439c514187ce3d4a89fc4390e263ee289ec287052a00ba89dc3fd2859428e38c90a2a1cb1ee43f3507f8b0251f2784d07f21f217cc70285f3178644d487285bf1e1217cc79d8c3e9e13439406882750b7e0e1c78483aea273186c39950e5a1ca44de2f98e1aa26b17cc6ec51318bfa1ad439d512781e61b9c19892d0a24b1244002511fa00203726aec495092635726acc495092635627dcc38d1f720d7a88ec83b10661fbc4228453217e1baa88cc12d073943f62de90fca22b17cc70e510f86b2425a886c7e71305442ea7b82e4a1cb17e48725109a49a4416a358844892f08ac24b510386b2213642686eea203435422950fd8aae50ca438c5572a3621c287dd2b30a861d8a872d07f21f2439487d90fd21ea12442f98f27178543f62f98c3ea1f717cc6ba50f98be6383287ac5f31b5943c60928590a1cb0e1c1fc83a9075607a494d50e38b6616d429f861ea1c3012c0a150df825a1d3a86cc5552849435e2e58d6ca1ab1d343f550d381b215d2867c5c5182115e62bc810701b60e0a866c6b50bfa3cb2865c34727d143063878734a17f1ad420b92b2a17b16044dd50b987ee519a85bc5810e0d42d66d185571aa942ce2aa85511ad542c620a9461082142be1ac86eaa0ff1a7c83f50258852409283fc5f320fd42a62bf8706a14f0dec23450a387d64b2a850c5fd0e6d427637f8734a1330ff40d650978456116a84ac5fd21271c4480f5091901a206a83fd07f1c353fde2118ff6a11f0064016849ea0ff17e46ec8e050b7e50a440b907f0b1542062d38706a0ff36b42478d74a0fb0d643a55079893219ba832d06514b541de2df85c30b8e294a835c5bf0b863612834c0b91bbd41962e085c51b05418e6f485c91add41868308d208e7b1cf460c8c4d0b7a30da39ed0630e7a172460650639822170c61750618b92340252dca9114b616f453c505da082103a82dd0ef235a3e148f0908d23f60cdc1da816d01d64b8a82ac64d051219ba829c5550aae302a274c4e9208f14ec29e8f2ca08b1044209808d2081410e045808d082541061c98395005d40f63268272a04b104c208808d0dfe4092776ceed203d40c62148466a05f155c926502786b2114a812c4292562104c811c3470e69408620785250e0d407e2148736a0370e4c3268706a02715542a88d76a0070b5c3375001848611a27fbc71906bd3fbe42c855329b51f3e3e7839a86ff108ca37871906fd3fb61c6843908213fa61c68439081d3f9e097839c9fc304bc5864fdf89aa077a402c12f10093f7635a86ea9fb7155404984fe9fb320642c6480584520d644024fd38282094c7364f5ba9d22d623b2c7651eb53f461ac827b27493f3e13a92c89f9b08a43144fc1844e0762053c04b01f2029a7dcc095081d3ede20a8411068a0bf2400c22910013ed6381840e9f6704a426a81dc9f63014c2504faf8126076a7d6c7150e0d3ea61c68435081d3e9e13d8de09f4b0d443a5c74b0e3d3e7e225840e907f20fca664f9da9da20e27c7c4950926356a7c6c12d0b193e2e2de84930b153dee02a84a29edf1254a274f0b857a3c2a7b6c02905f93dae17e840e9ec304ac5114f5b8852133a77fceff10713d5e13d92529eab105c9634f5386fa11927a8c71707b13d0e2f587069e7f035c1274f3b84f622421bfc09506fd3ce62bf8f378e32057c2d94f358122077a799c37d0df10dfe1f3835e86d70dfc1b54f318452089450c4f2d8e121cca795c27b2af93c9e13d8f1fa8ae198a566c5f3159921ce02680ae8743125443983a09e3b1edc7154f178126140278ac53d01b93c3e1c6842308213c2e38b835e9e130494a664f07809a02a2782c37306413c0e07d80a89dff20742c84ef584ea0e6a3fac5310fe93bc624a8eae9ddb1bfc94c4eaf825e3a661ce887390e61f4a73ac4950009397621c87130e6d396e23e853909cd395e14983209cab11dc3c644cf899e1cda729c20d0422104a4e9c38d086e103a4e6c40f042e070a4e3c0a30645270e2f8899a93771c4438349b78452089454447798ef22be24d7c9af1afa173c54449af8b92173452a49ad81b2112a4d0c22913d926561f383d2932308a44c5c5570c5d25fe092877292cf05742d84961842e11224afc02b0036050a4a5c5bf0e4525162c0802e927f4cdc38e491586e60c9a11ac23501b9210e2b58842921f163c486c81d1071242e387868e91d7174c2d748e58b7e170c6bf48c58b7e170c6c048bd8e021bec2d748ad87ae229e10a81190385228e13a889d891219ba44cc1050af5225613a8891927e1c8a446c7cf07391d9621487649113214c38f44ed890a13b2441c12f10fb08a40ef4873903a))))) (q (q (q (ReplayFast.packedGroup 6 0x3782abaca2104f62a62ab9cb2f025a2b421edc5bf0b8e2a3a19bc16700520afa157c337076a0f6c15755718c9e1ab29d3c3f11ea53bb6109820d1dd943ee21490fb0ec64acc9d39030aadf193c36586acaadb0d149e1556b951a1b2c9fb870f0e66176c53e5569885e5022ab3c42908c9540622986b52a0146f68de9232a73f00649cf534381d64d0aab1c04b015d557e13a9252aabb1b2c199555b81fa0942aabc4c923d14906920802ea74b150c9d250c58d963cb2802c7110c3a1cda102c219200908062bf848283f308040fc82052189555638c815f0b69554e2f785f7038502ae02180aaa5c7057c0d44f439e86105204cc2f50826103c381811f01321ac2888c5432aa540e632792e28d1b40e43469110a2270f849eb503f8d7a4fda81cc1d322213f9600f86dd0a861cda7ebc347060507469d08736839b3f5c0e881cd1fc93f5e7eb81d322253ef681c8fbc9f873f0c81f81cf20a140e682681cf207144467f181cd1fa91a360e8911080774fb4377401180760c34008868caaa70d3436f47c78f3a1f1a0bdd57702f605c48775551804e1282aa7c26f05f5550629d9542aa7b09bc953553b866e20baa93c0c501b215daa8bc0931411543e016802b072e11ea04bc03b012d095e07e820f04ad53fe02281429a87005c03e4b01a9fe350c5258227160153fea7f8b47044a2a4aa7fc22b045227caa7bc52f0a46189a1dec05d00be0ef2a76d54b05c94fbe125860927de1912a72c15f0355536e120913aa98b015415154c3a44200bc09983aaa98304ac2c854bf8e221ccc30994bd8a761392a5cc7050dfe16caa59d4b3140616fc4ff54b797762f3c2e08a08a96717342e38bb2a95b154c24888358dd220d432e54a58fea1b0435554a38472526e2168462a92f0dbc009548b852e520aa43c3e90482118aa42c3df2585520e1ef93d6a9030ddc234545f8a12517aa3fc2f705da3c22a3cc20d038151de17f82fb04e21aaa35dc62303fe1aea3a1c6a90e8551c632486aca8c31afc356545da35a0ed48fd5457882e4282a22c64f282550fe2f9861ea8671aa427354258b9a4f02482c5bf120950861fe81aaa83b04bc2c840658e2201a403293ff8afe184c2dc53fd8e061bec1ec4f599eb219cc7bf534581520c9a34bd41305ea3ed22a4c16b0a911a36072869686eb03dc346407384364d1201bc4c9006e01ca1b2c37506ca03729fac053254204fa9f9c7090e660d343b153f1808a01f236bc70f0dae1cd29f7d3d3261e10cc218853701ba041c23553ed88e6211a2ebc7090bae1caa9f2c053093d4f861c583aaa7bf1cd41a3856d0826047c0e1486d86b2447443653cb849a4e829e2d41d0e3d115e1ac8456a78304a4a7153bf8d8e50829ddc5ef19054e9e23293a5868252ba9d0c433086203729ccc24d08d123964728d690b92378a9cbd08d1f0a05b487747e5813a1f929cac0c701921b7a9c6c0d701b21b7a9c0c6ad0a3e1a3a986d1e12322403c98691aca6ff058c2da92270b654df60b183d8a6f7022c8dfc0890182032c8df537982b20f629bac705288149069079240815703d40554245848a50b29b9c64d05124dc615a82728eab1e1c3aa536f8f5a28e29b6c21f08914d862988574a6a305740d5534d912231129a4c05302854d1e01781b920894cde2c08486a6630e348fb50b78e3242da92dc2a124b54c7610890b0a63717346cd47ad8f5a3cf4aba8f10a62b12e430f85b8a5c71af4356484f8e2a213a8e4c08b011a10528c0d1c529fe46028c4c08f25c5461630f8059200b087c2084ff39fe64724802830b23113ff611081f49fe73fcc183830d1ff93fce7f9830923094c4e2bf952ca6134184a8b5305867a0d043565301867a0bea869c0c521a54bde8c8900f061a478297ac38707554bb610a92e98232059a973c21703914b8e23b802ea5bf11dc3fa84e4a4ab495465485c3198d49562df9254a59f0ddc19352cb8b7e28b2899d16f1f3247a484d937122654b1e2b386f8a5630ddc1908469255f0d14181448389061392954c065023a25128d7c649235d4a5e1a686e2a44f14fc25c51f58b7616c28bed17d244e11448fa51ed9eee479c25f91eca4b7496c9109296a54b1c5c9078706a52f04d41d5528f806601ca946c475244149562e48ca4a48b0f64921c11d0e0d490638c884ea47f1ac436182faa47b04d40175223973616fc5cb522187120e2c017520f871e483a1e0c3c10e0d48765cf8bcf0b7a2eea90cc0d90971485e2d185970e0d484e0ad81a2a35f46bc356520f872200ba903c5350ae948169028a4f0b9a3592902c5c70b7e294a86bc22b20cb15443174a5ba0ca296c86b8de6a3b31c642c183910e0d41ae8ec9063a0d6418a8fbc719259547c60af83d2a3df3e14037900ea3c704dc1d851df8e321c141ea5061a88a1762682cd051a1a34ac2de8d409a0b41842e185bf1a0947666cb8e010b7a38e28ebd1fb23c211448b151cb82ca510a8e3cd950aa237428e1c115022e1c1a11fc0c901b2095a11ac23f046946fe12b81f4a35f1924358853d05260c8437991aea37b1ca490051a78aa2469a8dcc5c3187146be190869524d546a66138551182d355e2ab90131aad469e24785bd2465469639687069cab17cc2fc82f50c921ac4356853d1caa13928d1c4252775468654385c51af5467e1ff94f4a1ef28542e78c0ca1e7) (ReplayFast.packedGroup 6 0x58f45f85663aa3650a2b30c12b0b19597e11585c10c51597620185d6915b1c4c7f6838d087222b2a4fd49f0e3d1b7e2a186dea1e31224878565b82565332b2cc5d30b612436486865ca47717bc61f406780ce0f4a7d1cfa32475395e1b78e56a9c314dca705657acaa037430c81d0acab185c9e7565382360e5a863c6b10d560d1c3704fc78c864c0a7e2d0c71f8a3f1ab28d5a108fd593e2da81112339593617c82728287014c9508142ac9749cc2ce8762ac930b941a4c349057d112e10b844a87cb0f949eb564787521bfc3955645885e0f7a946d28d0e6d590e211838d28755906214928d203d3ce63098f38ac7f091cb1b563d8c26407a4fdd63d2c7e27ec2df8621243927ee2e089fb0b76100c9398ba0ac7f2e5cb1ec5bb0c4216f42e585c9243a27fc20192731779532613d946a87df0fbca64563b86da11a2b1cd1d726194fb69f686e89abb35746b584911b4558de1bd846aac6b04a40968af4ac674e8480293beac631c3c30686d58daa1cca946c46708ca4e9439a406980d24a327cacf9709e63e5286dc05312be128a863c0911f8a431c18690daac5f0064014813e9e7f031c79f562d982658ae6058495181958a609d813501a9589e02993aeac4b1afc19956238e1e1cda9c4d3890e6d58860c29339200a059ab0fcca904563242b0ec0c101960952b0dc2b523ed251608b89448ff71fec4ca561987d60ae421591f08edb1db494b840eac2f0fe4a325615a8460a7433756138226070a781c04b1e05584607b960f809602a2b06c3e52585355e35f93e898eb355c8098dae98e31ac4192853d2a8931be63a8c71106e31bab05c02d05f60c041a38020ac1313749e6560787ee478ab02c2f50649580e2aa86e8abdf04ecaf7491585222452b00c13b289157fe35f8734a767108c787811907ce0f5a35ec6bd28891b0e36193b2abfb48841d755fba9060144a4255f9870a0f8c09c83acabef0e141f1943aabeb0894a0f55f3870a0f8c8fb55f1a2021baa994c28f22250f7e1c2948307be4ca423255ef85365122af6c02b003604f2af5c12b025a2b22af4d5e9025604b456755e9965a04a461a53979e2a2c940948c2c9e2b04ac0968ac680cf023c033834b1e2940a6876908b02da3e0a0bcd375288505be9cb816f205205e4790416f82ea05bc78855e794be298c2df8a6aabcb0ddc2324fa39f5613247d155e38c9e192435155e1841a09427e4c10724e105ee0bd8fc8883b0e2c09a944a861f107418755df8d6a51c2aeec2f50d61576e26e86b0abb30ea41d88115009607cc09f55d78a42082c41754b1869a52c2aeac16902821eb2983c0ef260d1bd61a086f507051e9600f86e10a7a1ac23b3ca5b21191d6e2ee81c28503016c3b3407584ba00d403a82810f4a1d6aae9c06901ba009c25c530786624c1aae8d45b0d55573e324866e8b4719fc9c780bb0d46120433743c18322059c2cb85a307814d9e08286f10a6e4d9aa5dc475017515de2bb85f50af51e860ff94ba817f02fc3d08600ab9b1cb43538706ab971ccc37d86aaaa9b006c03e54e18dea15eaa47c26f06054d4e3a28360a5b7040c9ad47fb8596118a3e1c7c3050114b623f84b885630d3405d8541004e0372004c00700120ac2258c085066a4c1a237c46f0ce61fec96d954c80eb03b403a446f8ce611bc29684b0a67b4d4c2dc52ffa5fe4cf4a47467d8cfa53829ecc0dd277e4f6429a86f8ab931c4c21c87350d7e3ee27d5cfab1f32130c9194fab897612fc7d54a5b94b6481690290770b9e172453850c987524b0c028813e9f770dccac8468d8d1a3eea85dc59f0b2a1c1a7e4d1631e7a05d485d4fc59f8a0c2c1838fc89f8b3f1418490c8ab8f34ac57f812f180d52dea5994b6ab8b218453d55c3a41e5102553d5c32b8a2abc0968aa6ab8b04a40958b64ab8727fc4ee812f13e9570630693d8894b015425255bf80960512adec0530289568ead18324ab77105410b840eab7308ec32255b78c824c0a7b0c2190bba0712430c8611ec22b4aadac0fb0a2a481aad9c707080e1ac2ad8c37304ea004aad7c11f0381550628585db2a8156b60498fdeab57024c73055a98aaa18baa68c093025e077a7e1c089011a53420cac1951f85569e47791c91e121c0ca2855a58112023419255a3802a0094ad15181a3023a7c183830b1ffd220622e8880ab470dcc151505986160c2482c5547885e4f4a9decf4912794ede047808d2a8d3ef604985029e97022404683229df34edc3574ef7811a022c9de49d993b23ef2779cef71e963bcc1838ef89e970c241858f4aa8a3023c04686b09ecf410c49e4881811a022c20988809e93023404594509def3bdc7a4830d1ecd5686016802b072d567e14791e2ab3b0c6419f8415042e0372acdc64900560bd41ca94132756105429e81bf09c95666046808f2755565e17a80132b2b0c9407c80a8ab2710343835591851e0c82ac7c613270d4cce29e939c81c34ccc070558d81fa011a0a9c15300e1562e26b86aaab131a3c35152e1885224f20a9c10b25c2054a3e2c7c506c1447e1b2911e951755ac54555878a1203ec2988576ab0b0bd4a3755838ffe4ae2abfcd65025e2c22abdc2bf05c900de0768036a277092c89d4b11825e2c42abcc61b27b155de5a2812f1bcd1e2e6f7878b1c514b8e2e195769afb0fac9714d679afa1e2c6b355778b92)) (q (ReplayFast.packedGroup 6 0xf8e56e82290c420fec65896ef17ca246c48e8a2902d20f8c63092550e4224fca0f885b0832106c41683f70c5218bc74b8ed50a4203cc0cb819f105e39bc72c8753251d0f8e51496ef17ca0f8cb0f4a2995ba08a431083fb1962113c51482530b9a176474e561fadde2f941c28add045218842278e9704a6587c22a84172875587e1fd8cb1194e32cc3f7892b0b763ce21fdd61f19665bbc5f283fb2def1754939561f994e17cc51496ed089e587cb778be504a60fe474b4cab9956188465196bf0ae61274b79c4951dbd5bbeb768ca5195232ccb778cb10e125bcc51496f5825a1704867839cade73294b7987cd073a04bc56e85f3194d5bceb768ca919665bbc6588cad0fce20a4b7985bb2dea17f47e6862715ba151cb7c92b3082e114c1a886f92dda5bdc65456f98d7e5bde2fc96beadeb5bb46548cb32dde32c46538763082e115411485f315b95bceb7794dd19615bc630985b2addf32946568ca72dda4954448872104ea214c40b858b0912573c65584950be2328ab76c5ef194d4af695e862e9ffb105c2058ffd08a948f620581c49fdf000409d923c9f2b3fbc38e4efd9f2a3bf2b75c4bf23654b069608838a20b09ec88256e9888e1a8ab73c2d707515b961f9824b08cd5b8e14e8326adc304b474c56dfa4f211aab6ec24108d55b6e2fe854725455b6626896032daf17f435a8732adab3cf47c386251f05039e7888f2f1df63df40738f86a99f053410594ceada7171cb68c12b2d1d45ce25f9172ad9f0b6ca24545d8cb61c6c33886a2a2a7145419350ef814a0c9a861d153076a430a4b6c41725a92566a2e90ee80cb0aaca21400180022564032896cad9b1c142c296cb85f21052b64c42920865902b63d3a1251958fe1fe963eab130b1cac456c58d561ac41a3954ead870d149ef56c181b65acab5fd6bf1946155465756bf8aa2155c65f50bfa17e114ab5ec3912cf95aee2209004ac6758cc9d093e88def10e4aff401d80560074b4886f722255ae62e995b88f47022c3d156b7ac5a30c42478c228a7314e410056b59c6e23146f256b38e6611322f2c5e50a76120ab58c0cb1e9211222dac7190b6a39cc3829241a16e490288dc7070b0b161c2c2802e83f305240fd81f90412446aadec1a52b7a19bab57c51727f15ab6aee853d28251e36324878cad57089c5764d818ae21be23aacd0b161e08a46c041b183621d5403856a98cae0bcc35656a785ea0c8aa19c53d28655a9610b84092b5d5a8e06280d90af55a86214840ead3f516c357566facde49f25cdc5c30b7e2e6ab4ec3cf06915a6e2bf85b2ad3357a44f7812f143d416682c8e60ad2f111482090b0a74b1cd49d2873680e300cc074817700e15a56083857a93f727ec5d9569385ea51c2b48c3e125855a3e24a8eff29dd5a363799470a6e30bcc32b9370ad171c4c3028736ad1309d43e756878cae09ca867c7cd10c93036b438c0d219e30bab43ca11143216f450a4c0d8b9617046065685897216e2b41c21903895a063888475267e12e2b3fc5550ddd59f60af83eb288159ee39b882d0bfa3f329fbc6cb27ed59e61089004aaa30054aa854578972472a432c8290fce08aca2b8864acef2d1c2df8b30a85f50bc7c55457a8ae18a2b3ac4171aad571692f86aaaae71dd42a4486190c25714ab98b30ace700ac00d8144ace3058c091566fa44e39ca978c0cd241e4bc2b36c285052200ba3e3c0ef06ba1f1c118415b835606b40ad95beacd74a84ade52f18e324bc4ae15397a72e29bc0978a1693c359ac4f08a0cacd704a40958be8aae704a461c4c37acd655cc0958129186d59ae53c89f1025e28829b7c25326dd4c6e2e3931aac7b2d6471a87b71bf558866dd8b230f6e369ab08cc47159608a460055b58456089457249e1ab6a2b8409689e0ab6b04bc0948a2c95d72bac66655a7ab4e2b32575caeb025e2fca446c229025e2232ad3cae92b3f04bc665557999923f9c5735569934234f45a08225151953865478a47045227ba3afce370ebe2d6aa51c10f05c9525692582bf069651c2721cb4d18a237b4a748e429e3b37c478e8b50a8bf1afcac753df8dfe1c14a4753b398ea3b4a99fc61b29294bf62ab85531b514b8606c80db019e41049078442a57f0e449d952458222588291dc1fb267d48ae9708f66a453041ca70520983324fc2319c6332b691bd608386f4a30b17dcad3512787ee567a888c7312221432e1f395689f570ddc19042578312095a298c53128bd1d0e29e87429f470fa4a5141ed83da58427d0c7112af13e5e21d93de9f2714ec8c24c4987224912291c523224d003602e800c81cb039497e4073807e01ca61fc43121951b6e00b86da902703dc9fc420381ee080a3adc051257d157e29384f10c4a030c409855e8943013c23b850d094107a610c811303d21d6a619c3470d525032155c6fd0555309661284bd9f56131426084bd1f2d30966128c330996131c7d04c33a45213347c94c259f4648aa257c4af241126864d0822704562bea4d0c9a11489305624a85bf0f09300e419952086af0d5c35b86ea959b48ec624966d184a2b342a88c14959b3054b35966d184a30cc247923b189258f46018c3f0b16205c414862f04522b32b36c5f1187d59ae91d8c49186616f460a566987ce4a32b33c70b256d59961bd824308d5271e20689c7208158f662c8711187e) (q (ReplayFast.packedGroup 6 0x56cc0c89522923717bc04b48559ada45446c447f1827217623e5c0970c26025ca2f882f0d451816b5287068acb30446058565182d09b6000936a82b7175c01b83e30872105c04b85f30e22184c0ad8c1917be2b04302969b029209b2302c5bb283e08941148a110ba630420adc09702b618143aac5ef0bb1181676a81838bde296a0adc0970c261c441f185f30bae00dc21c841705ee1814092839d0f961f4c3ea87cd0fae20743f3845308aa0d44110875506b204940c185bb2d36056c0a483bb18f1060e495858d1ad9056e1f1969b0292060c1dd815b2d4e2dd23aac5ef0ea9181604b85f31cde1fc43028d6b025e2c3a3f8cb111ad9181604b8e6f07c617cc2eb84170c0a16ec2e9892b112255fc3f7827508a64ae41a88359161a004c5554605812e184c38883e30be610e420b8ed52d36052430285bf0bde55fa302c26d18ed175e01b82f717ee175c17b8d0d012e18142f78d048c0b0bdc04b85f315e2538c0978d008baf00dc17b8bf70e120bdc1f1843918da342420b80970be6184c5788d01025e3f9c3e587d30fae20741dd858d029216eca5c85d6806f0f8c04b82f7070e00dc3028d0d0be233fc1fc869f075649cc68381250b765a3c68046058e2218123adc1330955181620b82f707c610e401b8c6d0e3e21443eb83bb029221541c385d7012d00de38883e3070e00dc38d8855012e578c854403790aa0f8c1c3843d0872025c302870907f20eac01b93830bad181642a83e31b2618141a88359173e0bd4ac846059b261c4420b84530fd61d347ee8d93012e18146c186ef0aaa17c46af45d78afe184cac7969b0b721c1c368868683331b2ca22403780020e1c1d583a900a249cc2f88f4902d2175c09981990ae64f7472c8ed31d9a00dc3a987f101863b44271875b0bd65b3242ac2f71a12363448d88551b1d246e1f182f71a120e1c20b80970be62c3483e8b9d278a519411283f714ad1816302873290ab0fe41f183870752519416b8b9d06b23afa2b2c555106912ae000916c86770004143913d0caa446a04bcd75012e35dc25585651ae20bdc68188550fd220ac19d83510df2151c48d841708a2540c96a491b90aa1fa46ba80971aee15946b882f71a0611541148b071aae00041f18d75012e35dc6b184ab10aa1fa419d83510df2151c2b28d7105ee340c21d843d123635e42df94cd254604942fe87332b961bec97d86ad01f63ff248dc0970d4235da42ac0971aee215438f8adc867735d404b8d7705ee340cb3a8452812f0bdc68184ab012e3cb419d8d7507c60d441ac8b9905ea504cb5386af0caa143ca5e433b812e15946b882f71a0612ac959841708a61fb441686e50fd61d343778c75012e1c242b28d7105ee340c2558f2d0bfa17e45838fcd0b761cac5288d62812f1b9425585651ae20bdc6818d7512b6255c1f18d7912361c7c429885910ba1ee43a687ef2bc6504c5cc8359249a260c22990130a9e15740fe822906761da4356876105ce492404b83128957000417b8d031aea25741f186b50da61afc3688d7717ca35e42558417087a03746ba83e319222e6417a837106421a7cac882751ae655f46074c91a15e0d648804be59aea1afc6bb86b5123512ae5f28d750d7e35dc36986b50aca35c417b8d0307c612ac06282130432329c17a8c9117320e0c8aa83591d2a08a45834ca788260f8a651d105215d2946b2f840314a132466ba83e305ea2e648578845070e303ca64869f1ae512ae0008d750da21b4c4ae80dd0aca2f9435f8d770d6a35c417b8d0307c6537c528822b18c22e641b884aa97cb35d435f8d770d6a1d8c48d8d788acb1c446ba83e31452159430693ce945310ec36987348acb0bdc6818a291af22f946bb8565261e53d400086b5044235d41f182df18c22e6417a96a71ca64fea630c98321aa42ba2b2cbe51aee28a46bc930f0d6a00044ae83e30d3e35cc30485d127a619146b1843d0a8e1594811883497cb28a456ec6a11af128a600082f71a0635d44ae83e3145235dc35f95ff082e10f406e8fa51b0128a600082f71a0635d44ae83e30e3e21743f7891b0d6a1ccc39a821f082e0374229835106b22e6417a96a728261abc04f891f8caa52f248dc71f10b21d3417b8d031aea0f8ca4f90af06a22e6417a80132b2209d49648c0e895702641fdc09d2d4d0bde00083e30852410c1fd891b0c0a183c3068d75123e35e417b87352bfe1ad43698d7701ba527c12684aa85ef00041fd891b0c0a35d4306860f07c610a482186ff2d420bdc06e824d214d246e38880011236247c6bc8d751ae20fec2fe83e30852410c39a95ff0d6a150c3698d77293e1c7c1a8885b08d220b411096790c5203742e6824714a1247e00083e30852410c1ff90fa923b0b9caef491b8c260fee84983e3994e0f8c1fd482f8d9654ba1f1ccad19660f8ca2f8ca687c7329c2f883e28c47184c3b143e3994e32cc3098cb32d7e18842b98ca3195e0f8c6538ee90c4620bc658958f0d6a1c74a4e9602905f329434f8caa87c732cc1f18c91194e20bc658891b123a1d8cb768ca90be215ccb5f891f08ba3b4a48fc5732d7e3a6a48ecca70c2632ca48dc82f0d4232c2417ccb3195a329ca2f80010e360f8c6488cad194e32cc48f85ef0be232a42b996bf24aa3b9c74d85d90342091c38896552d8d0f8e65385f3194e0f8c1fdc5ef1951) (ReplayFast.packedGroup 6 0xf62afed621185557e621f80dcabc7012c19355df886a10dc06e55c38e0a0f342dc559d8b8e170c508557f843e0372a97d5250a860cca854c2492151548e2118466a6f30e449bc41b3887206caa8ec359127d3c2e21183e71e15539e1298e969f731c4c21c8fb91159530e21680dca97b0a54afc54b19b0a4902949cd850e0d44161f892f5070e4a4c1438295280225147d6911f220a193c099949c9f5b25147d654af8b02447aa50c24d2c6d52761c3929307e2522614a929b25ea51ce089813ea8c7138caee544f844e56a2a11c275292d50461fe94f2a8030e1c1f89464a7f7171cb2d47db84221f6c12853ef8c065a6a9ecc4e30d554f3e1b794ed0f914f2e09786908d9b1b3436780dca56b229c1ee4c6d9cba51cc2ce8c6c923f1afc48f95fe87030e0495a50c5a40e4314ae5495d8e22504248fc95d123d4efe1ca919ca74b0ffc92d41759f8a05d477953a187fa50229cccd03063d4e067f28734a6d71c3c92d5355ac7e49727dcc33b1f7149be1128982a4430d8c1b880dca423031c93751ff8e7208440314f018e1e1b2c39d424f819203641274efd836e0d9227bc61b01b913d629b851889e7117c91044f189ea13dc27984f1200d13de8ff84f720151ebe77e87af09e213dc78044f5a01a484427a9200a68f24f47ee46d58e22186c36a41c9a5ce40140e452bd8e123cb49f992bd27114bee26e93f6a5e348649c152e1843616e296ac6dd0e754af606c86dca54b0ffc87d514b8c1e452c9cc8d96a54758bc1d7514b8702452a947c42920864a3680090cd9f4243328a5c36d1b2e452a93fc71107fa496a7fec37b1ff940862b181c3072a40823d1c0f90159000600087a28b6b00042da525d80025b1a88dc001223516160008584a4b70004b64524180024902910c0012749483e000966ca3470004978518980025a5a8bcc00125c143ee00090faa2db0004b2b515180024a328a4c0012c81271e00089c686d700041b55145800257f289ec0012c292516000894481ab000406a511f80024512882c0012c514406000963a8d87000436150cd800258ca158c0010561431600092faa1530004a5850a78002570a82ec00127b14116000959ca083000488f502380024a92809c0012845215e00088569ffb00049aa41d1800207427f0c00120b90d9600083649fbb00049d04fb580024f2a7d2c00127dd3ba600094c29b2f00049df4d8f80024d1a11ac0010469363600091889b17000492d4d898002468a6c3c00124413616000920e9aff00048a44d75800244f26b9c001208135c600090449adb0004a8e47f780021fda6b1c001295d343600094889a0f0004a504d0380024fea67fc00124fd0db6000836c9963000492e40dd80020372017c001005d32ae35f82f5195531de0008c76995f0b5c37c4cab923e1cca653c27502b531de30493d3261e174c21e93bf0ae231da648c001070e1c447d0860927a6174c8a6843d22f2528463bc2490c8931b61c387090872518a60cc5bb29b9305e114898298270e1c21e82050ec5303e32a90bc981712545264bf7871a10e4a1d4be5870e0fdca324bdf84da504a581c49516052e7e35f84dd2c123a04a3b86fb068a57fa5cece5b0bd92aae3898aaa97331254a278829108a1344866960296eb184ca924b1384ea2c46092943c9613171c4ab4b078dfe1c0c1c495ff254e5182578c3031fae0d1439a4add8c9e4e02560cacd161a53a46c74aab800210bcb344a578e265912528c2752c0d25761a29477123654f248fd3cd123e51824abcf6f2851246e37e84830bca4f3a41ac5b11057086c9c447cb848617ea2b2c6d11e59025e8b390ae806f025c34e80371af617c42b245d785ea3ed4aee4565806e35ec2f785650d42025a2b2c0371ade362c6b084951b2e41ac3c243e3815e544402695ce85ef4c1407c838282b70fdc943409782b600dc6bd85f1012e1a7c01b8d8b1ade36146ca8d610ae612742b24097812e00dc0ad906a812f00dc6b78037012e306c17b8d96812f00dc6b7803707c635ec2f98b13070e056c6c28d971b2a500404b882b1b1617c46b095a90452111c68742f79af6533409785f31625056e01b85ef1af5025e928803fa99a09d40929448806f025c0ad8623006e0bdc684815b0e12025c1f18417087231e448d8d7f0be62c3411484550fd21f641dd803f029216ec2bf96f0807f0bdc01b8d09082e246c6bf80970be62c346b4888d159a0f8c01b891b1afe105c0ad80971ad20bdc68485f3161a08a422a87e7102e16341fc812525e900de04b803702b6184c2dd87090e561d8c86284030afe08b42d9945b007e4d8a01bc15b0d42025c30980368acb1554b79403782b61c2404b83e30ec6431472e843d006e19242bf89bb2b660e54a2d822d0b7217540b3403782b61d8c2eb8037082e3cb435a80970be617c42f788350f96159241acb051ad635946aa82290aaa4af23e5c7cb161e2c245858b030aaa125441a4565982658b42b247cb825e539a0adc09702b6363c3e585ef11c91f2e0ad8d8f1ad2025c1f1872110a6205c2c681250f96361c2f98b0d025e2b3414b94488f9704941f1925304ea51242f98fe11599056e3e5869d02b61a543e5415b812e184c0ad87cb0c92025c1f1857f045a26eca2d85ed081a4eaa0adc91b012e176438886130e6e025c30987110afe1f2c32483e302b6)))) (q (q (ReplayFast.packedGroup 6 0x2d0a3bcc9eb136e1de469d4687a67e1a1a3adc3870eb5191e3239654a20b3d2488255c38dfe570a9a3c429268d002605b8008a47b085c91e460b8c165ae299fc711267d432620396c298e331c435645a38a82168a822c38521913e5e04490448ff7035c7cb42af87ce1fea004c0b50011081e10382ae9f4b174c7d2521d9736487289ed50b22793f868218fe09b17362cb8249eb95f227ac1158b3e8ee31dc456452238aa649325cdd223173617245d955098db60f62a83c0532771245605189149f5b2c744ab8b2a902b205434a8fad17ca541c2fa9756aa0f20547d683f728ca1bfca828be52c465dcca84836f22a211acb6181ed2a0d5dce40a8fad2c461a541fb946517ca4ca4bab97538ba64f4c3049341043652e2b11c8151f5a2f9467b4fadaee617e440a828f25465dcc3a3975328920e1c38d97770bea3eb40518327064a1b54b1187f69f5b0e1c7a4813f1f5a044c08882a92eea10f421d861b1a0d1d1e04f8746aeef205414792a32ee65d4ca24928728020e1c7a493290e3617d4bbb80a32ef30b7c1935777827e3eb4089811121620814bbac5d924f95dce40a869526521c6c01b828f2ea6512409292872ee65dd42dd8a5b261e1824922867f0b615dd639194cd10a620cc6f595211b415dce01b8dfb2ece5332bb8d4cd1bb13e7eadd8f9eaec71c5438197631b0d5dbe051976d864e0c94bb5c36306055d4e34a9752a47348cc8f486e72471297e249849114bd205634a8814aed311ec9f248158d322052bb3c5c30b9e29eabafc493092232d2ba0c45b2ebe28e2b36c71b2cd9268630d9354902b268440a96ef19e5268640a8e4d13421c3c1f8925b102a33ca4d0c9a1102a17bc70c49a18e3600dc40a974f0bb25d044d057658ca242f2b58c0cd2d615d8e25a868eaec30e1438b83e1057a0f640b1907f1ae95d7e1128aee902b2054baf881519ee466cbae575fadde33dabaecdfb16b24fec55051498af6146240ad149070a0f8415e91f721e60e141f082bd0e1e0f5421c8815006d5c7e14a8053076155ae6999027178526861298e9d13425c7cab557598e3e540642e87ef10b21d341ac9501215d45268a483f72dde5d649de975b8daa4d52b77cf492ddd5d668a4870f2eae58c43049389018a15dcb5c5757806e239440acce90e3a205466551498e1e5d5c1f893bd2292454436a934706f611ac121974aaeaf00dcba99757261e1ad48798f94ac4f0e1c9d79627052a51227cacf950bde17d46d657578e36296c2ec8f0904a63a744d0956b16824fec6f15753aea65d562f78cd6aea700dc38d8a5b19d2332ca178ce0aea3512416d92f4ae9f17242e7956aae9b10f421d8d06a91352249435623887a0814b11574387ee361cba1574b95d2332c9fd8a34ae934fa430d8fdc84e70adc139574784425582ba2c98315690a3614692a2ae873ba401484aaa6ab1c449aa57418be63862b9fc3f12c6f1c3cb1896369e6b1c8449f885306a21e3c79a83268eb70fdc3ad92f4a88f0a5409c9446ae7b18249e9845d0c8909ce17882729c6338c4b7c509984964262b9dc36f28215ce6113862eae6f1a344f55735845256a2718cdf70b7e38c2a0cd3d328324c3ab99cc4b0b7e30d2b7cd6f91bed5cc60d6811103555cbe15485e9036e51fc06e421d8e021c0c37d8123043a5cb610d8736ae5718749c357298b0616e2b93cc470b7e30c2b92c0a112295c8e04d8914ac5306f4b1457219bf631647f38b58a68b00641429344acaf595c7d5429b853604e4a24571d8e225c72b8fcb41044a34f2b8ec0dd27aa18742d9571b9f42433406282431afd1dae81895671dda1daab8cd61325355c5e8028d9727d15c562df8cc8ae2710f480257119bd638943db8b4aa2971cc48a5570fa2a257042198fb51afd5c363908853102e162c6ec570b9be2171c54d57099bf616fc71a4147ad4a085c0a383aaae075c1414a82872e05581eb039707075e04ec4a2964eae0f1c141c5919cae0b0ea41d8813b1b0d5c0e7f78d8707555c0610f821b0b61440606380c50192090c226910088970e1c943970108964a6ab80c387250e503420752a387124a8ab7fc5cf27815bf6b2b8320a5a303dc1915021843240822acc2972c0d152e31785590a964b429c6d38d08995bee0a08e60adf32b34a71812f16a958de8a8925d1f6a58dab79c5c3006d5bbe1fb8387250e4bd41438295026603547d656ed8b9e170c53943f387e6109c6c482471afd5b3625a8d86ad9351c49d586d109c95b1e8e1813ead7f04741eb56b587d61762b2cc15f2cb15a862c1937ead37184c66b5697887e1b24a9f5679852e444a1edc3db1bca173453b567585320a2401754b1893252c2b36c5c92d6959a67f79690acbf19248ec537f8e324dfa962d0d32589595e7838322a2c73e14846817722c55956325966eac8b15bc2b380dcac83516c966d3db0a313ebe06480d904a91e1e95591c28c1f1c4c220860f0e6d1da61c290c90ac34aac8ec410d8b9a1c8442e87ef10b620b4429878f04564b34317893f08aa1484079820b065e4b442b0876901263ebc3c381df021a06d2b1dc373002525fe15492f5035e25fab19cf092c5b195492056298b0a17b28a0c4232281587e1c28823219151de35586ad09ca00b417d51cba8ee1aba30ac57f0c2a472ab0ac5f327d64d8ab04c0c50192187a0d0c1a1031a) (q (ReplayFast.packedGroup 6 0x353c04b883317ca066e66594ef19d106160cd81851e0715fc38896f09a9f353c7a5871f10a61f347818acc9e9732446a78f358bde2cda781cfe71c3317bc6ec4d4f99222b34699871f10ba1fbc42987cd2e4237243888d4f191f2d046478b2a9b932c747f38da09a9f3f9c6f18dd92572184c20b87369a67353c2f78d329a9f353c04b8d3d1b92349c2df871d10a6205c3f98c9c9b9334f46488afb159a370e3db8d269a9f34646a28d099cea349a648c5f90bee43d48a39135191f16fc38f8853102e162c63bc48f006d2f662aa96032b52134437794f7066207fc9754b5581120c92550c29d075e2a845a1c70320f1269e09281390266269c2c84aa1853a542c1d791450e061eca54ec6951a492a56046808915291b1654e80cb0d892a76388860919224e22362c7112b821b149e986090ba631dc9c597530a5a5c0254ad5a306452a0695485b082b70a5c0ad489d9e925124092813902661644809889c948b1c0c1c583890cde28d624c849b005d289e5f28096940b1bfc7eb90c90e6927ae1b586f88fe70a7414d9449024a04cc3f989a7891244f24bbc3f72a09244e781832692231054add9612902312646c347b58ab2025e04b87b514ea16fc54685ef15011ed604b85c70b9a1ed46938b2b1bc608949e2841727a637ea3dac0970b8e44d23c0c5bf14611b2651e85bf1481152e50a85bf1431148e9f185b8865f08944db42a1896a0a362ec919c850336742aa8de0841732d42aa8cc682ff0a341c3928725ea3edc1509472829b2044b1a8a3c821b30bc4ab8c20812f025c513817f012e04346468c73144e1c8c42e87ef0e360534140820b0a46323a140cc8b18fe255c2fc8c7a84172de44c1822b1685043634e8097144e322c08696b902ff2b64b2d8c7e821b1b9404b8c73144e1c8c42e87ef10b620b4429891112260c140bf8ad9044a57d422d810d191217d47d68c7a821b0cbc1128fcd021a082c2a5417f86e6025c0a6828f0bee43bc6448c7b182a31fa0a6c097144e2b34a758c7e812f1c7442e87ef02fe0a0404b814d0f021b249e984170bde55ac70c46c98e3a21743f78853102e55a4364858d0f6a260c50293fb156d1ed654e812b16a91e0638e885d0fde39345ec8b5924de2a820a6c097050205fc0a6828f0f021ed4bae930f0d6a3e5401b47b59bee2a74b2d8b548f0355a4ba5871d10ba1fbca24845b08aa0d4420b83270552012ca39414d812e1c7442987cd159a4cbc1ce4097850205fc0a680968d9329d45db8df7221e378a04bc71d10ba1fbc364871d10b21d348cd8cf3170a025c67b46c99e1233cc5c28a35221e33820a6c71d10a6205c38d86c9051e05342918dfb19ee1074af7944921e244f20a6c6c9050205fc2fb828f102a0c1438e885d0fde053487783510f0228d484b8ce08f030a3c87782df250d053638e885b105a1ed40a68a951c7a389486c8dbc829b1c7442e87ef10b620b43c088590e9a209c429895714ce25dc6e48dc312f236dc1ab951b029a04944f547b594ea37dc6d090d91bc51b2618281cb05021c7442e87ef10a61f3438d8405159a0e6c1ce8275007a0494364865b0d2a53b41a8845b08a6088420c87b5134e0c148e882e10632458c8f746c98e3a214c3e68acd0bf2588c2f986c91f1e3762364c71d10a620cc32e90f8850329141408afb2cb6349a2f4c0932c0d116695589ba85030a048cd8c9c85031c6c14084591a8a148c6a7445988b2349a140cacd148a1c7442987cd2232349a0bfc17f05021b2479a85e90d3a3d2c2fa8d0919d13d2e38e8853102e1e3c2fa8f4b214209d49298deb2cb62a52850c387254651247db8125035e16340ec822514e917a60bf8f350d920a0438e885d0fde216c416871b2ad2094c22a8417214217a4154809525da176486150a195d2338467b8fcd0e22428279ac69d02fe3cd487c919b0bea342279acf0919d23c242fc8d09ae3a332a364c71d10a6205c52286c915f6598469346c99a4e1a746a2845992ae17e468c428182fe1c7442987cd159a0e74997919b146a4464665417f9a120a040bf8815051e1a7479a86c90bea1c744298f4b1b9a3eb46f58a95044a11627d6c8331ede35a66d095211ad13d2e7d68b4a8d930a3c9518fbb0e223e8498793d30d923f5c21e90c91a0e5124b9187878f0e04fa79ac28f06e60c9c7a5871d10ba1fbcab48455082e5d5c6fd8b59154204ac79a57578e225c5c39b809f2d33184c2fd428186e61c6c34e817f051e43bc14085f72d3237eab8ec95719795a662f98e051c1a30546d6417f8e3a214c3e6871b159a0e6c13a869902fd342638e8853102e2914b4c8afb0d3a3514693812b0b22124c68456998d321a746a283730e3a214cb4c828f21de34647b78d26ad331c6c5668fcf02fd57a6b4c95e914ed581e2a985028cef1bfcb8345239f860a5c38885f70bb2148c16f94551b160ea423a97068a4710747e182972dc643bc050913d211e127c23a960688b33cd40958a9a85033e841478373064e3f0c2fc97250bee02740f991450bb215d4b8b85810df20d34b8e417f880a5b0a0a6c22b02fa05fc3178629029a03b429082810cee19d41da852308b113de30e84f6ad870dcca7656b9a33631aab2ac48f0b15588e6f5911915293cc692582e48ee33cc43b854ed86420c9c92594ec96874eec64449eba89232f24dbcafd0456) (ReplayFast.packedGroup 6 0x31ac26384cb099a479a263cf77098e3dca635cc6b1ef138c691284c9243d276638a92912c9d221e98785372831073e0e78a26854f193c79141cf9c623efc0b582a6839b276444384bf039a398477781cf206d3c9699293629e47213ca57802e9e33550c8634e3182da38c47774eff8992130c8f242a7854e3c62777d04b097e4132718c17702e240ac25f902c9c4b1c0438186fb0c96191c1d792f12c9d386606c93829bd71444a5d86f89b0700ac2514c89ab1a32226afd483250e1132648d10729263ca252ccd931abe15546c14a538bf21272526ca59149a1554529415582aa3242534ca69151e154c5314dc382da43a2513cf23144e370a6e5c31d2645372625780369b873bbc7924dbd9722118a534c5510aae29a26b8c08f09b65d0a6adcd89254e1ac269ec49d094611dc010802b0caa1ac41a38d3c9a9f4bd42264d45a0ce1f1269ec2fb027e4bd2306cd3d268e1b44219860d2d6534f698089a7273a1ab2699c69b09893466ae78d8d275534266c686b0995b32b47b184cb236532b626684c71eb9329e9238dcf1bfa469c71b4c91a41640747c24c8f8f4a1ab2646c34705f5322e35686af011e09b21fac3f508d532260c983b09907014cb634c7f80a6128a63dc24d1b2d31e624e8c2498e719049ae4c6baaae47ca634c50726c1319e1d483890989318e6318f6498cb4634261918e98c746d426491c0979b47748ed84bf1ee12b666fc848f1b952b065608ad882ff05fc67b4bc38056006c09f4bb7a7720ec25c8c0c701ae09425bcc49928a92d0e7a4838722352cde2999694961b0ec409c9287017e5b8c19080a9018e523a56ccad91ec52bee1a6938c95b33d7425d8f5e95832b0426484c323612b06b7591ba956f3dcc25d8f74944f132425f90fe898b592423244af895e289c7f88f8282ab05547c184c11efd05562628154954315cc6124a8b87ea45643b1846502064d92438c703090d1f164389202867315446e740eba4363e148f091ad201e0ce407587c527912946b4a889908d5289e86884bb1ef9269e06d931692ff0ea41d5805124e924be1a086dc918b17c46e5489d8aa6123c7de48719f0a12fc905486fa4e215ec9b396c090234a2c44c47f3aab20a743dad50707611e5e43896d721f91e2677f865c8e8321bc7a346c9918a59b46b5441b9a2a125469041db95162a4a04bc6c90b9a171c690403d883600f4639841915b2025c64482290f12076c3a08c7f0b7e1c8c429885d102e1fbc3cb8b7913061a746464797934e2a820edc03d1912025c645874118fe16fc391885303b631aa3c4c03d18e6106456c8c89045231ec63f85bf0e46216c416906518f11d0601e841915b2322456687b718fd106e01e93ba883300f42f98c828697170ca74400f83fa003a14dc34b0e6909e60fe8796817f2a84a85829d2ab20ea409c8810807f31946338c69182a318a01ec0bf007a00fc04b815b2ea906d655b812f176d02fe5668691017e00f479a812f1c3102fe2fb803d807a06d401f8279017e1c7c42e87ef170a2ba4670822913061a746794279993a02fe05f803f02b6025a0dac0bf0f6a00fa05fc03d0e3e02fc01f8185993a21643a68b8519c21a74679924d0aae32b205fc03d007e2b3438f88530f9a3c240c280bf036a09e47f385f11bb109e601e803f0e362b3438f8185017e21643a68b41165616fc560869d205e5be20dac71f10a61f345668dc9191e3f9c6f1880106b21a7471841859a7a370c57d403f807e06140cdc5ef1c19061604b8185007e09e438f8853106617d40cd403f830a00fc38f885d0fde214c3c7803d012e06d414d8b4b1c4a08a422a841719d20fdc4bf429b84f21c7c42e87ef10a651ac5c28ae919c208a422d83f7060e3a5c75a921105fd09e638f885303b7329ca3541b5807a3c246748097030a1c7c4298a5128d5066e0cd8cbc830b1c7c42987cd007a2b340da81850e3e214c3e68f57156e3f9c5db41b58be638347ab8bc2830b2d2c7f38dea817f2f3455b87b7176d00fe6a281850bea351405f8d3d1a4e16fc38e8853007e32720c2cd091a31049eaaf9448817f00f45c88f57159900f60c285f51922049c01e8ae919c21c7c42e87ef10b620b4429878f0452500c22d93c508361064665892f0b7e18bc48280f30a4202fa093cc9d007b289c01e403f8b7e00fca35403d830a17d4093871f10ba1fbc429878f159a4b2413a8691030a00f40da812f1bc64ae4400841706a2332c19380910146076c0d78411168635c20dacc91030a17c459b4127959a324414d403d992206142fa8acd0fe61c7c42887d7077a21743f788530f1e4b24348803d04ea2274093812f131237ac6f182792572200420b841b06a2332c19380910146076c0d78d7108da1d043c481b4913b2d2c595871f10a6546c58647f3959a0a6e57d93cb1a4d061604b871f10a6205c6a78dbd053a06146d08cbd113a170c6ad4185812e3244699871f10a6205c6a78dbd0fe61c7c4298817030a5d5414e829b28920494099913d0912163c70c41858e3e21743f7950b10b620b40c28ccb19c233dc11485bf08b64f14ad48351082e33ccbab96e2830b0a7438f8853102e0a6ca249287024a04cc89e848911ca163cb8681851bf51fce5958ae90fe63cd45a04dbd8e3e214c6a780971e9636f465e8dcd1b5a51ac13a9449030a4a1a7a5c71f10a6))) (q (ReplayFast.packedGroup 6 0x8f43b594f5052e0a1c4a286a30e2a0572233c2d701cf029c1f8817f06de039a0bfd3bd07521bfc38283b108d6319c0c0815d89964cf2073d3bd014e0fc41b480e708be05fc2e98fa5284205746af417f87e2029c073817f014e0fc4943975482ff4a1c2f7836929424ef41d483890e061bfc38283b10bea5b1c00d860d2e7e269c27296c481cf0da41f883b1250e0ea41c49301014e52849de87030dfe1c14a7a96e527a6119c0c0823d267a037425b945b0966552435986a307e205fa053c3f1014e162438580e729060e1424640e7814e1a8407385f10ac11f6e7af83f48ac3029c34f85608dbf136c9d5456187e2029c38585890dbe1584b8f87b52c4e0a1c69e8cd68dbf0a3caec87c88ac30fc40538561094e162407386df151610c421987db07ea39cc4088d030a32516c56c47dba77a1c2c2c4837b05ae03741d883a90c364cfc9c189648dbf4ef438585890dbe0e1c97a9287293a25fcb17829505ae2514b6383f508ca1954945842726291b7e9de870b0b1232b452889a117221f6c370846506f60b5c6b192db04a20ec41d492a310921b7a4d0d3bd0e1616241fa915906d20dec16b926b28da4f541d883a92546212410f86df8e0a1c0c9808519252a16e22b0c69b014d0356516822715c1029e053932901a90aee04482ba81d74ed415340d5814e0e14afd948529060fc406a8d6122ed035606a80a714ae1c641c295fb290a520c07383f12cf20a1c9d780eb0ac24114afb95f302be10b416086df1083022404780c1019e452236fc719128a17c4b6f90e281d71c641c296792bf64ebca418287290a372c15d80eb24810aee04780c1019e15dc28c40eb8caa1c04ba1826d0bb24dfa06ac0a707e2520cbb082bd004657cc82240a7814e0fc436f846b01ce03546f5884128b60aec42593bd08ca08442f880eb288e5d0c15892f50042335a15dc56f01ee1462075c0a707e2210436f8c67052a0a1c14782c701aa516c07384650be211ac9de82bb042237ac372844f24f206041d292f3128a49f428c89bb18e61bc40b4906b01d5210634c80a68dbf0df4053c0a71b7a4ef406a83f1096a1b7c1d883ab071635d236fc0d5014e0fc4265c19700a20e94143867b1e45065e34282e4814f035407383f1166e4ef405383b107560c741c580690a3211f46ba40a781ce03549de84cb28b60da41b780a7032e0a5c14a93770a325a8c4204197a8b60fc41d4819700d24b32265c0d5096e5a541f8836906de029cb73910501ce035438a83f10e0a1c0c034954f0a3219fc2f89294857708cc37c83812e92499206ac0e7277a035415d85f107e245dc1be93a70422319c143829509964bd41d587050dfe0e2c1468c6b13421b7a265d279099606044a28233258e4a1236fc9a70c3d0aee9de80d501ce5ba438286ff07160a34a2397431e6a065e1f88b790d45035634c871501ce0fc406a8287052a0aec1d587050e060e2c6c3828d2eb64414147960b0d2a1c5416b9589032e1ac457d8464832f44142f8819685771c541d28945223e04cc2ec964e81ab441401b871507e20ec41d487050e060e2c1c48f29051a04e477785f1134249a415d836f2602035468484ae85770b9423182bb043e113206ac369059a1b7c06a419789b6335a073c3f101ce520c1c28719032e1624246c97f22b5065e073819707e259e43518385057a57cc4bf8f5081cf065c4ec8f5d1eca0fc425385990b421c2c2c485730d3e1a6c16b828f052a12741fa846510e64a2c25c802b08fe04fcb5280371da6039c534848d29553d961f884a70b321c2c2c4928707624ee400d80bb0e6632b4a4c4f63a1da47e41da91aa9ebf51b48ac4f5d93b2065c2b9869f093a2b661f88dc893b3065c4ec8ad91eba0b5c9de83f1075201a4a2a86a29c3317649dc801b244e12e470c85b29ebb2b644ec836f06d24ef40cb83f105ae1a8c94383b1075232c437f838b0712553c14681391a323bbc4d08cf69ddf3bbc2dc4ad993b2065c1f88f5d277a0da4882871506de15cc16b86950cf60b342d183b10752127401b97630e0a04e4aa785d914b61ab440a8ca715b248ca7aec1970ae60fc434a8f4b893a37224ecc19713b236f66de84ad0d4536f66de8f35852e1a8a6ded3bd07e20ea417287050dfe0e2435183491b7a118c09c974328aa11d479449d9a77a065c2b983f113b20ec41d584ad052a127401b8d87096a12ba4ecd3bd1e6a01441d28287128a447c09985d913b13cd638a83f107520b94382868508d63ca693c91989ddf061c2d74e73a51611aa6dec3491b7a0afa0cbc6a1032d32b64d3928b22b1065e1be819698d7132c1d587050dfe4cb2265c18124f216c206ac71501aa1a3a034d71f00d1065e1f884cb032e520c1c28c6382be31aa0cbc3f108d6132c12384650422065c49e90cd089a269c1a693030df10fce6568c62832f11ac123846504223d241c383f325ea4a1c09c819703023bbc73984b32e8539ce2d88e730a861844a52879b2e313bbe9d192070b61132e2ec84ca81cf039c76944cb87e211ac2659483290a57ec1c28d61a4ee31ae38c915a89970fc4232846b04222e44265844d0ed63c0c2fd476b83024f840b344cb87e24a1c14b849d07e211ac94593030df21194108825101824bd49438051050e2514a00876b070e2e44681813f0056044c9448415184a30cc2788d60898f) (q (ReplayFast.packedGroup 6 0x2a441148a4881ff029c07f82a701ce031403b817f070e4bd4a3990b0854f19941c392f50d0a4a1c14a8f4901fe029c153813f1786044c8588411040a0844427864492ab17bc35942a78cca0e1c97a9287052a0a5c14394651e9203fc053813f178631fc089929b21620a9c06c84b90c7a3722427d4b924fa16c4255884f27b511362268cfc8f6b168425746a5807a393a332c17f01fd057601e8cfc81ff4ef407f9465070e057207fc0ff02ba0e1ca44415d99ee03fe053815d28ca0a3ca8287050dfe1c0c1c380ff0cca4ee43da801b00960c9c1b886a512aa094c0bd8a3892ab4e0cb2780d92d4612e434d895194b61ff401b46db9c623e42352c5d90d4a1b6c34d895512a232ca4aad27127b616e24a8c51928b612ba36dc5d90ae632cc257869b01765742352d3832d4616846e44665851e1a64b6140ff81ce552c07f83268c3f12d4863415d82ba1a8433241cd8d4217620aec61f052a07342b083ab027e044c015897f052e0a1c69e80a70d4a057434d86db12aa104236dc69b052a04fc08b802b0fb61c2cb2746a5827e045c08985f10056176438582a712c61f6c2dc92692c12011c3524561870e361cb058560839b19943508665094e187c14b80a70cca0a5405782871a7a1c2c0e686db1b0e00bc1d582a70b06044c4b18951006d258e85880d9040a5a124a8c2dd0ae612bc2cc945b26c633723edc4b92a92516c06d91ca8db7029c14a802b027e4bd416e936e839b094c976897f0db616841c383a502ce031402381cd1965199630f82950bb205743328a5b050e029c12989511b0e00bc1d582a702261f6c4aad18924325c023edc2dd02f60b5c16387da92a300ac32a813f07564bd437f886f08fa5c1a332c97f0e0a1bfc38183871b0e1994b83415d8c3e0a5c14a82870d4605746c382a682bb16040ae86a290df48fc35547dba3ae2564512476b81ae03141c146b3838642c2342d2ed270a10420e6c1cd15dd187e1d883a9250e045438286ff0712187c35093b9008a0a3470c8197260240e230fc7b507624ee4022801b014e4a1c1d483890e061bfc38281150c3e031c06280c905f6059c34285f10d6612e42b986a48d67029c9438253147205ec34d85d88d0b438c35685d90d361b8230fc2530c3e17c43428a390ae605ec2ec869b0d26036c25c86a5895e32ca349c3832af51a1634281668c3f1a140b390e30bb2187c06d83832215187e30f80dd0b724c140cb84b88d0b035c06c82fb07061ab417286810dc1199623e96c48cc31c4436891388c1b184cac7858526c6138c3528d8713751586381848d1b0d14fe9288cd48a771bfc382821f25c113ce17d8c8e8997514492044ad8caa322c94186e0891b136c35844678e321232226d4cd19a1111e29d86ae87eb00144d743f18be2388a150d253135d0a7638e88531066205c33085911be104de6458cf681cf011c03e80450761029e1f880a705ba029c1d8819305c211aa053c0a70bee029c0738137290a07bc8bb4181984a00da09bc0e72916039ca4281250e32029c1f885e7070a57eca4193af026e009c044808f0182033c2bd85190302129c2dd829d095e25444b1968f12a9060638c93af0182033c2bd802704ea296c2ec8181184a0a7638c82c727260f620c0c96b24a2258a09bc0e72bf60e1405383f1290a04d4a41818105ae0fd2073c0a70bee029c1f880e7054204dc14e841d2ab2542c65891e3250e0ec41d497050fca11d437f828d0d2607bc22642a186ee227caf288ef03de07c41918237068a5c6c6a74137a77a039c053912701ce029c1f89703051e51941b7802d0056160437f846681cf039c34f93bd014e0fc40738d8b005a32c409b824102ba0a8414b84c48543029c1f880e7277a09042ec82370ed6090c1b4844701ba1bfca5c853f2e0d04de1f8846b01ce12b49de80a707e2039c6c5864b026e176416b84470dfe5c1c034866e82bb00ac38a82a081cf039c350815c896f07bc97a415d87e2029c0ae80e708d6090411b876b277a5c6c25b83ab0e0a1bfc2ec85f321c512de1f880a703de11aa073c0a707e2039c1d5813b026a05749de818107eb07bc1fa41818d4652bcb8140e782ba029c1f896dd07120e1c1c587030dfe1c140ae93bd014e0fc4b81801b08ce09d407384a707ea11942dd8221046e090c3b5953d10de12dc24480691a1216e488885fd2e9238d46c892c10cca060472244b7896e1c0c37f870524ba411c99f8486896f119438189a7096e11f46ad8cf6896f1bfc382943f0b71119e69982e5051a1a14351415d85ae05720c0c5571da505761be83f1014e0ea437f93bd250e5c141bd815d096649742f98cdc82bb0fc405383a90dfe4ef48f192872e0a0ec409a815d06f60da434d8705089a08dc0c084f301ba16e43088cdc889b45649c285b92752087cba487da82bb1bfc38280e7896e0a32053c0e707e2029c0ae846507bf108caa3817f8bde33720aec0e70e32057422f83de82bb039c05383f102ba174ca72415d8e320e14a41897f05820f62073c3f1014e0574a79846b047a093407393bd02fe0a3c639844d293a1b0c799444d814e0fc4235824d047a4ef48668465089a0d3437c415d86fa039e07380a707e24ef423394f308d608f43b5815d07561c1437f838b267a0fc4a7a82971aea12de25a86a282bb029c23393bd01ce01441f894f308d6) (ReplayFast.packedGroup 6 0x2207fc02307f21a92004c02307f2029c1fb82df05b60b3c475867101fe17e4a24883d070e176452d85f1001207a48c981e10aee00dc129883d14b61764612867f03ee380410387790ebe124c91c4207a2de45ec2648f4683ef1c8c429881729fa377a0f4c4110226070cb5186db006d0026129883d0d0a176452d8417006e1044a39811303d2070c02581f72d46131c1f98c91065a18b41da820700124b64228917d0a4245ea07fc0370bf203fa475c023059e0b6c16f80a707f20fdc2b98a5b0bb2127401b8c250cf619fc3418955007a1c8c9db885312b20e1ca24964d08fe3fbc475495999a233bc7b78493247237424aacca713b248ca475c25316023a7245ec03719a233f456c966319dd21c637186f88303516c3ed802d030121a65828b03161521265278c0b14a920f65e18c7e82f7195c0bd460b806e03fe5778cd101fe294225bc1a3095b3ebc44c417b84da12b40468c8a81ff04ac51c402381fe17dc011415d948628f4b478a3a81a3180c475402380460e1c07f8f492e06519c97a868528ca3c2432a80d102ba1aac2f98f9308fa07342d8415d804603fc1c394651e123d24b81865502f605720f0c0db135905ee2c0886882bb008c94382971e920e1c07f8287052a5c0ca328f090caa3c8c3514137870e3d24208972f03ce078408440d181fe034435080a70d3605742fc813682bb4e741a689ac826f03fc01180d10d424a1c14b849d0d3619dc7a49703070e51947848655081e5cbc3a18541266d034607f8023070e519c52d85d925ea1a1494382971e925c0c16e80d10de217e425b849d02f61ff452e40d18d4619fc33e85f908f2182a011c0ff02ba5c0c04680150046034409b46a78d3220f230fc70510e1057667b80d10caa057435540d181fe034449e970281cf09d4092869281a303fc06886a7005a120430f88490d42029c0734849a07e21bc41ec28f224e5b0a30fc0d101fe187c33f801e8c3f120435385410c3d1ace14b95ce8d4f023c23e970281a303fc2fc80d08897195414ed60b0919034606886a101a21a7c24e80d10d360a7422580fe8cef031c06486e08897007c22583a907560a1c14a8135095a514457d9702895b007c13686a7019a12b2225c7050e06112a073c41919f9034607f80e7053a1564a3387050e06478c13a893d2e06121c2448cef19fa33440688a908897121ca28970281cf1764073867728c9039e05380ff0bb2111407386b28303195443740e78de21a7452d849d006e309422580e707620ea406380c5026a1c1437f954f02ce0602359c0ff0bb20a742b98cb30d660b7407383b1075203040638077272a04d4382870307125c0c17d8d09090d1ace0538c25093a4a84b8f8667093e423c23c8cfd052e00f41d486ff12c51a2e16e84ae8c172a8401b44d983e60c9214ec0ff011e0a74b81444b806e0b74612429d82ba33da0c0c1810de215ca0c0c0a7184a552c64482e105a20b748eb89591fe62dca0aec4e319b903fe0ae83871e9203fc3ad818100562f94053829d0042112c06b88bc853b06042f880a701fe05745f284d903023d243ad829d08ea0e1c97a802b08fe1a2c30585190a821acc06b883c8f17359c971878a8c17212445e429d814e03fc0ae8f490eb606040158387053a22f41028966853b13640ae8f4901fe1d6c0538a590302182c37d933709121c2c01583870b76166c14e88bd8be21aca14ec15d1e9203fc3ad802d09b24bd4092928704ea056c52c9629053a388a26cc18102ba3d2407f875b00562f941c38a59014e35c426c844b01ae1aca305cf4925ea00b44a283871dde061e10281e9216106060c381808b3f170c6ef418782ba0e1c7a480ff0eb600ac94380a705ba174c0c3860b12a9061e2f7864126a21aca0c0c1810d4205747a480ff0eb60e1c0ad849d014e4bd49438a5905ba00dc0c3847f0b3e16b40d592c520d61ff20c3c037093a061c61290d30bf642c42f185dd117a4cda0c3c02d093a061c4a28f4b21a617ec85885e30bba427c99b418181fe05744d0928702b63d243ad838705ba0604385847e830315cc24e85d503012bee385916a934303fc0ae815b13421a8a548c0051c55268607f96ef02bb03fc52c89a128ca541438286ff0e06057434e86952a165564ba1847708ea02fca1b8afb218d02fe52c828f017e2a44a3283890dfe1c14bb58b0c96f333f46688cb315b23c4a57dc5431ddd05764d0828f02ba591c07f85d502b905fe487865c82bb05fc0ae4a91ab2a0c820aec15d151717c466e4a5199de33f46688ad909263c4a0aec0a7151605724ecc9d914a237ba545c9a1051e2a2c1b98fbb064e1a640878f30951703fc52c89a11f865d0ca3287030bf6138c3558705051e12742d18486934326842fa80ff14b22a2c14b83b1075204cc38286ff0e060e244b18cf6951733bc4d094f5093a2a2c01b8a9115b333f42e18cd095235d7c7704a8b81fe174c4d04a59852a52d24d0c9a129be03fa4d0c0a70d4a2a2c07f89a1052a0a1c6b88a5914ad2a2e67e89a1052e33bc6688cc3182a339a52cc655127a3ba252bc6b1191a1aaa528c48f092637024ecc491092636924d0c3a90e061bfc38280ff076204e467e80a7007a3374b62808f09c65d0a4b5c599173925969238a5892c7573c6c696c4909f089c1128d408d274944a668df08ccb035c0628692854f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c09396ed006d049e698941f14fe089459a400d801a049c0048d57087a3d2421d86bf250e32bcb228387026205f66079702824f0b6ca248009001a05f42f98f491aae10ec21e81270d7e0e1c09a813b04da1aac48d89ba82fb00247a4800d1aae10ec21e81270263517c2fd41278d7e59144a9400d9e9200240068131024e5c0a0b9c6550e1e1b2c23f82c7121504c6004817d28920a541438275014e0e1c00690b91e9217cc0ec92530be626bc098841702e5076604b92511a6105f61c38009181e00341c38f49027604d413683a7005e0b3cb264173981e363a098ca7f2a6e380a02ccc0f1fdd003600483871e920164006841708224bd408984ab024f0e1c6074059870e003420b841107ee029c0048059024e5b3c1c3841708224bb4129840f035e0494098832f07b6105c49594070f0607640be8adb076a3a4c9258b390c263c02098c9ef151e1dcca0385bb1e062a0a093c387001a105c208805907ee00240988127070e105c20892ed035e04940b982770b7617342e38f031ba909dea03892b299a1fbc13b8b27044a076213bc7730456260c557417382e616ec7818a7d0b7e29ba0b9c92b299a1fbc4ff89e5182e29c2098c05907ee029c3bc96cf024a06bc4d79407125607643f7974480b3029c1fb81af00b2025c92894070e4609d44299449102e04942c68a3d1a423f0457a4059948604c42f88d30801b029c006817300b200240efc3871e9209da02cd4e700b2077c1974173801a029c1c38f49001205cc13bcc0f0eb505ce94392f5070e1a1413a827704a639fc74b817324a21de213bd2531485003605383f7001a01640ef832f07b6507a02cc05929c24f120efc72f278a41f41128ab280b341f4501958313b9003605383f704a60164006813104ee2bf45c98d3f1a36089c2e68093280e077c731812510e6512213bc71f24a654c442d8275105a5124092841b012e5334688944f15e904c66a387791a76345c2e692590aaa04c2006ca47148227e44f18a43144a28ec38f85550126494c429885910a254c401d827504fa09dc3c788090e9a1f5c245835b06aa51247ed960307760494294800d03b9016605383f70be228fc02c82751a5e34c42e6925080b317c4a2481251a5e1734a668d1e8013002434e80588aef08ac1128b4480b3016401183f91179131e24a8cc68977172401b4187814e324a07fc84f0ebe08ac5a2405980b2029c31680fe80b3002434e80590bee008c1fb83f914b6016401183f90be6061c71142b38b16377a0c3c0590be617e43908853106612ec01b40598566008c1fb80a700b2061c1c3876d01b6131c2bb92a283ef167c01b4187801225542f7802307f20acc053838700b21b041fb860b05b65124092818703ee47d44758e2292ab008c1fc83f70bb2029c02c83870c160b6ca248187178602ec2d8490f922209c417e405980460fe405383f700120acc16f82db00b21a9217ecfb705fa584a02cd449070e182c02c86f9030e2f0c31e93db0b6123aea668dde80b351241c380588ebf29244278afe883b3efc102c9b3099245ca02cc60b17861764b3786ab28b616c4102805921610bf606b82fd2b750ace34c8009814e03fc00482b319f50026159802307f233f415980090d2a1acc324852100460a5c16f848907f20fdc38f8853102e1d7c47596e3083a43bca2c80a1093e50dc8638cd108f203642a181670be6243c837944a921f04948d0859091d712243248b79024a0ebc38286ff07120e2c4b184f30936036c2f98f188ebf23ac01180090d2a1c7c42e87ef05660b7c35983f70ebe5b8ca2c94370cee5aba475c0a719420ace01183f9056639441598009052e512405383870d66008c1fb871f10a6205c4758d951546173c48785f31c41243e551805316ba243cafa48eb9a16291c2e781250912164469442b380121acc14b944900a6029c3248387056618b4acc802307f20fdc4758955005e2f0c2f98e2292ab0fc4950490f882e51cc20848eb80a6566438f885310b2217440b874d0fde243c4758d8d005e50dc24c86b5215e2e84a7d8bae91d70e1c09a81130822105c475490f8912343c52585cf0b1634b2475c45308aa0d64505822515751d7e5c583592e811a0e429883319ba334467794ef0be2330a33dc495121e53ba329ca6d14f63054549462d870e029c14782f500260d8c7cf42b3ac9a0be41598f9e8c174bb4858821b0821180e1ac8e9484e7194c1394577a81a3e7a29cc58b1bfd0ade7a48fef0c9e0ada290d45b27221aaa0fbcbc30971002601183f90d46008c17181f70bee0022263c0db03c23daa15bc2b72c9911461c38f490c9e0a3c009941305ea0dc4add86cc83ef008c1fc83f705b607dc22843f3814600ba0fbc3f30046029c1fc81f6897736cca908e1283ef16ec35287150746193c383857f03ee388a1f9c02305b60fe41fb83f308a3512430543f380460b3c16d82df00120fdc1fc80a70c1620f41d184bb006e17d422883f32a4e42c42f7961287e7276441e83f3098e3094196867b0cfe1a0c72d96c7009614e42908a9e8a7348cc8ca90152472039491744518d0a1142290c5c51c0112ee342883d007a00dc2fa845188a2549c85896130c0616c434193ee88a3193c612867f0d061c1c29c86aa8013008c1fc80090d450a9e25d8036840f130401b41e9854e27c2004c02305c6) (ReplayFast.packedGroup 6 0xa5c32480090e225b1c1d74137801a0a5c053803d0d3a19243598009069e0e1c943815b28920b7c16782e300a6593495093f527ba36342fb94370ae61b443968136869f0034053803d0c921acc29080090e360d3c1fb908f2542106e20d87110d5a1aac98782fb051a036c100441ba542423c38886d30da20bec9d582012a8617bc14643ada0b2415a1a7c00d014e00f414b86b300121c44073c3b100a61924acc908f254225144b140738c9256646c583a908ee11e437f96c4801b039c34c800c808f0d3c9ad402189023bba006c021008e00341c280730e360b1c8fb83ad2d2217cc09285f714b65dc21d6c00d00e60e1401082c723ee011c3b442a18e320e1405394bd2bee057cb58936d2482251401784810b710a7616382a0808f0084023800d00e60a74150c295050e0e14053871909960f641ea865502c65ac46ba429d858e00820efc48f09262c6a0bec26d053a00ba0accc8b011a09b49ec802e808f039c00680732b921c4cb4b86bf29aa57fc2208021195e591413b402180e64f5c006c0e7014e002401e86bf00424c3c006402180e6039c053803d02b205f400486bf195e0a5438d81df004215ac2b784a3006e06040238a5b039a1f120efc277001105f60738009014e00f40399287160e0ea20acc0e70012029c01e94d50d7e1c447d0945f27d21b14b958733001a0dac221891f0df20d1428393cc81cf05f41c28073014e039c38b82bd1ea220541ea864f0e0e312483f85a90d1e1b2cb5884aa81cf039c0ef815921e5060e23f955482b305f4a5e818301ce16ec1c28073014e1c64afb95f302be0564b5882b50b6a11fc017418383be05f4039913f0542077c073871b0306335a150c07302fa039c2dd85e703be029c15080cf2be65064b0e82d129c90a860be8073070a586c0be8073070a318c0be8713070a01cc07385bb02b252f4017847f287a2514aaa4159870a04cc0ac83ac83bf05f41c2807303be3d249438287052a132c32a970302fa01cc1c281df250e119c039817d070a077c7a49287050e0a54b16875a83bf0a840ef8cdc8543039c294841b04ea17bc150452983be05f41c280a7297a106c1438529026657dc26596b104d914a60be80732585082e661867b19a1077e0ef80a70e3605f407381830415106e889817c84171c4c20d871e83bf05f41c2807303be4b0c0998c0f125212aa0acc15926f20b140d440e782fa0e1403980e707520a1c13a9691024a082c7a496690d260d6e607913e8417082c0be838500e60ea413a853e841717cc073c20b00e60d6c94380e725e90d6e294820b80e605f4105835b115a3fb40df904486b705f4039860b06b650a2305c20b02fa0e14039860b2626536432b911325860a54a39860c8d07150c863420b82fa52f41058073250e4bd409980e70c5b4a1c7a483851f710d6e419881719aa197c589835a8c1705f40399429106633a432f8ccb04ea2c44a66420b841614a634187228a3f029cafb95f30afe0ae428f844926da258406c86151e6e17c4370969f12d5082e0be80a70e26082c391841b99b2325ca808b7e8417082c2f7872310ba1fbc0538cf3170a32745748c1719c1082e0be81dfa97a0e1460794d92e8505f603980a7001200f41058f49070e05f41058387001201cc94380a7007a106c14a85ef25ea24440ef9473027e104408b95cd261d077e053820b0012077c01e420b8836082c2fa871f10a620cc32e85ef198a125465b441b814e00f400685290bf217cc20d4529874e0024053803d0d96193c38d800d0a524edc03992550e3a21743f780a71daa122c2ec857f13762964bb145298a3e55ba263c7ff091733645bf8c9715c6305c669441b99aa331465b8c1519a50ed630987111e065cb49c443a78e361a8a0c3c5732766334a04bd74f006d01ce05383e1007a00240398097030e09de35f871128be09da1adc58d19890d5635f8277923e1cca0c3c187014e0f8401e8009012e1c6c03983f70bf2296c01e8b9f05b6325c01e94d50d7e1c6c7d093e92e560dac20b84430df20d142ec93cd283e1424ada8ff313ed061e05383e1007a0024098809787c2029c01e80730012061c04b420b8bde33520c3d3d30bde105c66c8b7f20fa325a04bc0a7012e0f841fb8009007a01cc2fc8276812f029c1f0803d00e60fdc0c3809707b652cc1ac803b0416171c3c04187814e0f8401e807307ee24ac3f781871466326c6758cdf221e2e0a0c3c0a707c200f4039872110a6205c0c38cbf206a33320c3c72110b620b449587ef014e54c41aa8c99192a30540c3435587ee0d5426384952b5208ac516435596f632e48878a2a84ef09dc1aa809707b652cc388975886ab24ac3f7835519361de4675898317050d5613e83551932325460a8c9286ab0d544ab8a2d16fa56d44c1435596f62b7c65c8a2b044e260a13eccbf19c6305466642778be2331457193fb145d04c635f930e80e700342fb8072824f0b3c4854073801200341fb83871e92029c093944904ea0a1c14a85ef026216ec3888609261e4f4c607885724fa14940394131a4a6375c53f965b1669049e00685ef024e002400683f717860494053815d026216ec00492450c124c3caa485b083b3216438f41318bea04c49e98417299a2c94afa8a6e82bb1b2c987413182ba2bdc68996d11a3d049e00685ef07ee002400680a727a6)) (q (ReplayFast.packedGroup 6 0xa1c17e83e5053a008a1f2c059017e4a1c1438f4925ea0a544a2838728ca24444dd8525261e17ea05fc60300b202fc01193290ade1a84386851f05720b1c1f2456f817e003467e42b980460e144bf83d8854304cc15a82b9054114ee4ec8854840b13cc06d8f1881cf0ad415c84f2817f0164053871101ce4ca4a3283890c06184c05f853b040a28147dd86a28a77184c38287110cc21cdc9c4856f097214ea05fd4650e061c14a8287f32ab202fc2908eee817f02fc3f9460380b212d4a7a85fa81cf039c00682770d4233d2073c05901ce180c34f92730baa1da430180e7014e0814342468b808a15da102c7110c26081441587628d0b039c66b463d8e2200bc03e8487018a16649c4460381ce003467a45778e2204dc33282e52712186c497948d0e69039e073967900b2180c0738385181e016433084b90aee184cb0f457780b2039c1c285772cf2198460784b90d0a127401b85730d1650f20a3c3ab07621c0c1c596c509c635d2073c05901ce051c301d6f70d45051e02c85770e22003405386030cc2051c5e184b90c7a4ffc342c12500b2039c183463da70a592a0a3c0a7001a15dc02c86030c7a184c3b1938b028e0eac29d945b26c518f62bb8059030d18ce2db84ae8c0714a466d40e78e220a5c07386b28aef003402c94f50bde336a233c6bf08ce57fa22cc5570aa62c6220dc6b10d561b4ca5443a3ad9211dc9d5430799aa32dc33d8cc4853758bc17e421d8b061162102c7110c2615fc1da93890e6e16e410b896a82eb0874091859d271104de15f83490535035e37d946080b304dc02c81f301ae0b6cbbc405981ae04dc02c82df05b60f8400483f70e2205d434e95e30f0d05d609b83f700b22f0c16d92a307c200241d183f9001a15dc02c813701ae0b7c16d83e100120fdc1fc96e327ea012c054866f01923894a0c85d881af016416f82db07c200241fb83f9001a035c34e80370e2205d42fb849d13b2176452d8f09232a47a45eb8693060e47520bac0d707c200247d087110d3a00dc09b9245001a01641fc83a305c60b7c16d83f7014e558c24e92a31786196425c89bb0afe0bf43498b89153e3bcc7e2871102e205d47f985d90c7a164c342820481af0f841fb800900b204dc38880d7083515de32c89bb0afe386a06bd383267204449e880d701b24b5220dc3f90d460f840048711026e0e8c16d83f7083604ec9ee85f70bb2191c337441b801a01641fc813707460b6c1f0800907ee029c951841b0bb23c0c70d441b883617bc17e44a18aee180a09bc3e1001218cc34e805907ee0fe409b868f0eaa3c0a09bc711094204dc1c58458826f4f4409b4693a4ae4b5c39a468f85b6512466b4685a712084439b463385b6512402c83e100120fdc1fc80a70c6614a466b463385b6512402c83e10012029c20dd41927a6182406c938a80b30b6c02c841b0bde0b7c00980a707ee0f8400483f90a5317641da441b85b6016416f80130a51016602c85f307c2106c1fb805900120fe4319945f0d4518ce9fa86b288370b6ca2483e100120ebc58386ff07f2106c3514059859e0b6c1f080090a523d241c394490c66580409a826d2c9a0162319c2db0a5251241fb83f9001a2f0c31981251b62384433d8ddc8c674f94359441b8d661924290841b07465da220dc64905b61acc1f0800907ee0fe41d783890716106a30cc01b00321b4c36882fb09ca1ac2305c6ad0d5e1954272452987f212d60068cda8943160c2d38137a6421cda075c1c5042e086439b400d814e0034994828f001200f47e181370d9655c49fb82ef01d61d1c26b80dd0d965caa075c00d01d6541414783a9014e4ca401e8009026e4fdc32786cb03323f0c38d84a1059a242c2db930f076a1fc4bb144a1801a0a3c0539329007a04dc34a8fc300121a6401b80eb0752541436593f70c9e1c3c19395870942012c6c3847d0d1e0b4425740eb896a00340539329007a002409b86cb2d523f0c14782df059e0c9c051976301d512d600680a7265200f4004813727ee193c36582cf121612d4a5f41378a5204dc00680a7265200f4004828f0d7e0dcc8a986f88adf138c2b74529814e0034994803d051e14a43058387289250e40f396048c1700349948009014e00f429485f7051e04dc35f83731f761be419382ef21a618cc22187388bcf137c2acc6d10d5514a600680a7265200f4004828f0a5204dc35f837312261be229fd59700965812294c0a7001a4ca401e8009051e51241d786ff0e0614a409bc137074d14a635f95ff28c255b43994467a7861cca09bc00d014e4ca401e8fc30d6604dc24c849b1b0e519416f85172dc504de006828f014e4ca401e86490d6614847e18009026e014c29483a90e0a1bfc1c4838b292a3634a1b86d108ce156429f92210c3a3bba2b7c6190e6e051c2f6453f851e528cb714467814e0034994803d0d660a3c09b85290752014c1c586ff0e0a1924290871b08ce2eda294c0a7001a4ca401e86b307ee0b7cb7181f327e904de006828f014e4ca401e86490d661484004871b2a0a25dca2582df25421c1437f959105de04dc233c5f705190d3e5348a4c826f00f495096e328961bfc38294490c92148438d93f9018a110c9e9828c801b003434a800d2cf204dc2fc800d014e00f4acc86b3026e126424d9743001a029c01e95990d6604dc24c849b1b0e) (q (ReplayFast.packedGroup 6 0xa9437c40699f9a08a42fe896d08a9008638f885319aa20cc66294ef196d00765c88468801b30fca544009803a00847a48069003a1a6c0048021070e3d2400e976501660034075828f04e63fbca2440eb803a00841c380092eca02cc00680eb28920adc8cd40eb80423d2416d970281670074010838700125d9430980eb082a4d8c05985f1297d03ae00480eb00420e1c2bf89bb0c26007497681352ee9003600e802100120034099812708a2386a09bcde7092a36e2093c021070e0074bb280eb0e1e3d2414d864f0d96470c38384ab024e169441741358e1e4c3c304852282675d4401040eb803a1c3c01083871e920fdc5f2875b2172296494392f5005a19440b98b4305f9008600e869b003a1c54053802107c20e1415e83d5096a03aca6c96b081d70074034c38507c20af47a8907f02c612aa010c01d0e2a002401084b50afe53643098069027204cc77796cd223d01a60068009003a12d401083f72a0a53642bf8715028e33d2010c4b50012029c2f78528803b00842fc801d0e160fe40758f49070e4a1c97a8287052a251403481350eb617540c14135803a03ac0348c6d0e160fe409f928680d303ac00e870b070e3d241fc9287050e4bd414a89450e0e049413a96170d4253d434f8021014e00249398c13006e0b5c16e96270b76175434393830b7217c413b85fd082e01a469781350c4e509c414946b1a4504d62a384ae80d312bc2a381350c4e20a441888330fde197ca13877900d2115c5da4135895e151c09a946b108a381c9268bbe826b04ec71340eb81d6002409a8137054257ca09bc13701d6007438583f9027f0b1c15c413781d6444c004413581d60024b06801c81d7007438583f90d3e49cc2ea80eb026a4ca41c28137052a0b1ca84813e826f444c09ac01d07f249cc2ea80eb178658bc34f883d006e1c2c3508021014e04d413a828f052a0b5c16e87870be21f6c09b92b3254e1abc28384ae826f1ad4257854719b21ba4422946b027504d600e83f924e617540758bc30d3e20f4a7a8037026e53b409a82e1245202ec2574137803a0fe493985d501d658bc38586a10d3e029c09b868b0f0d04de00e83f924e61754075962f0e1604dc5e1869f107a029ca7a80370d421f6c0ad80450cca0b949c48fc9095d056e00e83f9176d03ae00e83f92586007405386a101d65a6c95e40eb82b60a54143801d07f2541493985d50e161a8434f8021014e112c2f88d3d01d60aec6ba85610b0605d44dd415b803a0fe41d840699bda509c7134059a3da3bfc55b401d801a01647a4838700d24ca41f09113050e0a54920815b003a5c0c136835b1c9d056e02c806902b6008400683f082b7444c14a83e126520e1c38984391fda18b408c83d680d301641c38f49004200240ad85f90be21c44b898fa1229a59140e484ed01ba1a7410e96270386146420a809f281a4a1c1fb806882b700842fc80090e22056c02c83871e92008414b828f17ca1d1ca2483070f0e028c0298327064a0d8c27b93810e6610f4683827f09e90c1e2f882a985ea244214bc00900b20e1c7a48021052e0fdc3ad83ab181e42f42f8890e852f003405380210be20a5c69b4069870e51249518bc300d20a6a14ec57f13750a5e00680a7004217d42f88253052e387c5e38a8505ae128214bc00d004201642fa80a704a617c49438e1f178e2a1416f84a084ef17c41548113200a070a0adc00900b20e1c7a48021052e056c2fa8277250e17643888e2505be0b3c33789bb0936320c4a290ef2c9a466a13bc297148a0eba0e4c6bf29aa59144f54135ac5e1c4405381372e561cd45db8443067e011417240bf893619ba034c57f0cb226ea02cc021001a17c466d4023849e3cfc36e91fe8043016401080691e920e1c943970328ca0a1c14a8135017e008ca7a9632827734c45e08359179904d6010805900d24a1c14a8287070e3d24b81800d017e008c92086551c9d02fe010805900d24bd409a9287052a0a1c1c390b928ca3d24b81915506b6059c3888945181e11fc78486090b7101a60348cf700d2008402c80bf051e5194a828389140a136205fc02100b20f9434f86a124e61c2401b85f70ae6294c05f838522260b1c16e87b507b102fe1f2869f00421a84529805924e617dc2b98037017e0b7409d83a5095e1a1c85d413b87ca537c34f802100d21a8452985f309d217dc02c9273014e0eac1c581c9027646fcb81413b8e12187c2cc84b30e6603069f986dc817f0f94a6f869f004201a43508a530be613a402c9273014e0ec41d4813b026a1c1438183890aee18f4039c0c100f901a602c806900460a7488940698042016403480bf04ed01a6388802100b201cc99494652a0a449c0928fc300d21a7c2f9830680d3016419d86a307161c143598069051901ce010851f0be601640398125060d147e02c80210e220cec1d583b10e0a1c0c2f996c50cc21394aa1847d05ba15cc6e443e5804217cc25a4073852e01cc359433b8bee008205fd3290d4d008602c800d017e3d241c3928725ea51941438297052a0f942c2802100461c64920833b2536196423f94732aaa1754727433b817e01640108023053a4a1a010c059017e4a1c14a8f49050e0f942c2829725ea0e1c4dd87110c260cec3c380210cb10cee3888295050e0e1c7a4833b037e18321f2c059017e4bd41c39465250e) (ReplayFast.packedGroup 6 0x17ec17e84890e3a214c40b85390012003c32495cf211e4a840fb85fb05fa1c744298489102e202401b858b177a2cc42f48da685fb1c44309829d203e0e5a0fbc5ef0012003cae7869d0d2a07dc950966b0c92148478c80d90c0e0cfc0b391f505f90cfe2e9909905c2504217ec00f0012573c0fb82f7891241a20fbd5cf2542423c324916503ee0ada0c6c18d006d0af611c8247052d0a36214903105be11a2143c5731dce31d4669418d9cbe3b942618ee6801f00f4ae7818d001e192414385f104763372143c03d0c92573c0c686950a42126400787b32b3217c4388874718e20a84177802f09ee160c2dc811b137508ee17a8c7081c303849e4418d801e08ec0c6803d2b9e08b438d82fc847700f4004800f2b9e423c11d857f0c9208b495083970e0e1c54a4a85212cd60634244869d02b20c9c1a882df05c217bc2b982870ae615fc383871b0e3a214c4048445242e166c2ec81a3044251e449f85ed09a631bc7b18cd115de32cc6738b79025e155c6024159809e02a433b8158850f482c7c29215098632ca11dc03d2b9e003c11680092542071c32482a1072e59ac0c6869d0d2a3c6406493f9064e0b7c1708287047617ea143d4c715dd08ee90b85d3049e575451c418d831a16ec01e95cf001e08b41da803d2b9e003c116908f00124a841cb818d0b761924acc83a30d2a0bbc290871127ba013c193837109ee4954388883527a5063601e95cf001e0634116d597009e58120c6c03d0c920634ae7908f00124a840fbc39705390636007803d2b9e0e8c17a818c835b46448d6921500ea3e120c6c03d0012003cae783a305e61224b3592a1038e0e5c38893dd009e1c8c193885310ba0d4416f88170fde162c570868d0442116c64b400f8d2a003a068c23b04921b0a007c69d007a573c244818d001e17c40fb9068801f06b40c6800f007a573c324871b03ee148415d80d120d506b60c681ac81a31bfc38280d0831b003c37f8705007a573c3249599031a126424d8d732d8a17d426e84c6831b0a1c01e95cf25421924290800f0dfe1c14244871b0e46214c40b818d032a17bc2b9822d051a184c19f858b006e3b4c6d185511bc906560ca8dda831b00f4ae792a1001259ac32485212a22003c37f870509121c6c15e85ef0ae608b41468613006e0cfc2dc8ed31cce39bc0c6845903a63a5a15ec72310b21d3442988170567162c01b8d991762488c68f400f801e0acc15e85f103ed0af6159800f0e3e21643a696f305790ace007803d2b9e0acc24c849b007a1924acc871b0bea1b245cd8d0506b226eca4f85830d6a00bca3882f924a90ace00782878b7600f4ae786490e36148414386c9173634141ac822d00764bf401b4287807a573c32495990a424a842f782b70b7617bc143871f27a6182442884170b621f5c0a483bb19090a1e2dd930f27a6182433086b5087a16c40b390a90c8a151c9f6400f807a573c244800f20d217c414342ad90a6205c1594287801e06b601e95cf0e3a21643a68853102e122409341959b5e59546bb41278b160af2007c287007a1924ae781ad0936126400795990be226ec2c1802f04b6049c277865b059e0b340ca9191201e00448f04287807a573c0d684890be21c8c42988170b16376c01e8649001e1c6cae781ad137612242f880090e46214c40b858b10b620b424c849b2b32160c0178145242e176409382cf24960b440d1947104421ad41438c611a3d0a1e5d9898b172d049e01e964d024d06b6007803d2b9e122432489bb0afe1c8c429885b102e20b42c58dd51bb6366459297351a3d003e2fa800e832b573c324930b05ee1434172924b2755003e1568009007a0e14ae795110c421224324865b211e59ac2f79495035a1c8c42e87ef1a2606548c8900f235a42341b3825d05ca0044982926d08a6116c8b1800e832b1c8c42988170bde00f4acc871b080a1c4498793d30c12198421e90a9050e162c0ca8b14835b59aca888489070e59ac01e95990e46423442c874d06b657a4388930f27a619849ee90a900f206b21add16706b50e1e2f7803d2b321c6c202872310a61c4498793d30c12198440b843d21520a1c2c5819516490ab601e95cf09120024156872310a6205c1c38da3163e50746134387801200f4ae784890c920ab439188590e9a214c3e689bb261e174c2bf86b51a2642bc5d18b63223227f2156c2ad0e46214c40b85d32bd2162ca718c34855b4c3c35a82ad06b50e162f782b7ab9e192484792a1056e1b4c30c82fb1a310d9e16882e1235a478412e8010867720dcb0184d306750d6ea7d8036867f06442dc433b8d6a50da183d2b508210bf656c8cb2857b34b46ff8bbd1b4e488c6b742bbaece35bc2e38a5c85734c04b4642b7a8e250dc17d80db2a850586389816085430bcc638429b8de23092011c609110e008a084c6f30211008e0118644852f56640c14295888257e20b0c44102c20f72147d45b2a921aba143d24f114e16ca13fca810b5d09de29d920282131bc40848d9684e7135c06e40d785ea035c65541838da61b4406e417590522114b6c41738b9a4b2a0adcde30aaa36820a3d60329e2134209fc573242904ee21886d68273171c51841359b7236942e08a6a8267031c1b383452dfa0c8c28a86f8824f24ac3f7848a81ab32d46668cc701aa56a2075c22108ba450c31440b38f46)))) (q (q (ReplayFast.packedGroup 6 0x10fa127c24f0c0e191429b95c481ab002417d83410d3a0bec093800f00121c6cae7822d09120f840ac872310a6216c40b882d07ee0d9c06a43f78c92184c2bf852126110f8600795cf024e1924acc87190bde0a8429083e10c1e4f4c304930f0da24884193843f0e0a0f2c2dc43678b223c549cb89e685f7003c00483f705f60d9a21fc66f009e49021fbc127032a003c38d95cf0c9208b434e820502b20fdc1f5818687ef057c309857f0a42510a0acd65f0c92573cacc85fb0afe4c4c1c781590a424c2419386150c224882102c6492b9e057c38c85d327de31c417785212cb255541f5860926da4dd2093c205024e0e0e0048341959a4cbc3484023a2d2008a102c205024e0024007869d067e239417d433fa832182499f965885f70cfc3098acd1cba569ca714205824e00241028127056f17bc70e4205ae120d9a093c71b040a0adc34e81270c92573c0078521211e4a842b98a5b0bb20d0421f843905f60e0c68c43418012065410282b70e361a742ec8a5b0ae6573c32485210282094c1f1818d1d3a39ac73b82d105c20b8c0e99638824f0adc0ca82052b9e122434e871b14b6049a15bc205001e002438d8341056e0fda22cd3a90bca1aaa15bd5cf08721a7421f86490a4259ac84792a1056e0bec1f586b128e234649d480490bbe4eb483081a887ef0d0410295cf0c92065400785210d3a1c640af83f70e0a0e34a21953d275251c21fbc15f0e320fac8519313059a0b4478c8faf08b10e1635585e50e750d061a0800f2b9e1924290837f87d60dfa1c1c04903190dfe8f8943b071a570c30982b686831924007869d06fe11e215cc0db0ea108160ca820505721a74007843508720e34ae7908f0c92148424495992626490478c80490192181c1c1812723ea0f0c1a041278e46214c42c88170e9a049a15cd5cf211e192495382b90d6251c41c29332840b1924ae7800f0d3a122c1fb82048917003c34e95cf0c9245a41c6871926261c1c78c80d9249e104223cc3eb01ce47c215cc649057221bc2f792de86ff0e34b3e4341879e0b920cac695032908ce8e195bc832b06541b7837f032a08cc0078cf7085e1c4c199834106fa3f9222bd12d23a21eac8fd445182be068a1bfc23306fe003a1fcc42326550bde2a186f883c72e44945930310e10656119800f07f20bdc190832707ce0654a4384632a96078c1728f0f06850656215842303290bde17b800f04660fe4784845708a2119222cc1a305ca0f24bb4445787ce003a228c42f19ed0fe6007823305ee0fe466b800f05ee08cc1fc8b7519ed0fe61c684231e1e0dfc19383e72876118c07b95e085ef003c17b83e726210bde17b866f001e08cc38186fb2eaa108c2f78307059e11921f8c3e929e50bde119800f2a8e4a841f383f119ed069e12585d302be069a119c3f90c92573c007871b0d2a0f9c29082f70b76296c0af955523ea15fc9ba85e5046650da17bd5cf001e56642288aab0be60bda228d5cf0c921a54847869d07f2566400785fb08a24c141bd84570e2645b222bc36f0c924c14279838d2625114638d83f9001e573c324869d0d2a1484950908f07ce4c4c2bf838d2612184430990c702b236343e4804901ce0b92120c5bb14b609041f494e4888b08dca4d44198e324204a2043f98bee573c00783f906de0f9c193881308d50fe632495cf001e1a7434a83e725420fc4102842f07ef5a2c15b4205a11e17bc10243f19e1e548c11e9552856710bc3899150801f0acc1fb800f19ad0656181908f20a9003e0078195056610641fb8e1d06de1f240f8956086770cec66c42b3801e065472a83f72b9e1a7424483f119b20cec38f419587ee0fc40ca800f1e12335a0cac3f92b9e0fdc22283f10d3a122438d871f10b21d344298817032a0acc682921d0e2254020cac6c903291116acc800f07f217cc15b828d0852090c11b81e50306427494c43f987ee1c6c1f8871f2b9e122483582ac87ef17cc00743f18bee003a1f2cc2b2446306a1f0c2f72b9d0f762df8dba8677334c65b88590e9a214c404833a876b4ac42149480876318249e9930f22ca3e8449e81f7268e15c432243af8c26424a1d5c33101de07fc96943a98d7e51c21c5cbe7159a30ac1b0c4291aad07de11e8c7a806b0934361400f801e113c004865b0e3607dc18287c91cae1a541b7810f24960b941fe869d02820ea42b98a5b0bb20eac1c595e91e3642b4836908320be03b401a825d065a1f0c1b0438b959a1c6c52d838a87571924ae782f505e6013c9fc881328b24a8424f80c9286e0e5c23c90c72b9a11a21d4c009001e07dc3e48e570d2a0dbc087924b0d3a0ea417283fd21e600240fb8695001e395c1b787c90bde1a7419f83a98bde1924ae782f5009e4fe44099459093e032423494372a1e1cb478c43878e224e020fbc69d03ed0d6e1fe838883ef07dc1ad838711c90e268b2893d1f490e1e1ad81f70bde00dc2e18dd886b707dc007800906b615cc1d48acd070e0e243918853102e0eacb2a8b2c87571f347f38df687532b341c5c3a9006e0e2c2ab8db6875300dc2a9838ba9c63b4c1fe932e8713368ca748b1e870f35aca748b0e86cf31647ad8dfa86b707dc00485ef067f2b3441f8dd885fb2b3458e88b114cd07de00780090e361924ae781f7211e4a842fd82fd20d61a740fb8009001e1924ae7908f2542) (q (ReplayFast.packedGroup 6 0xdc1fe872310a61f3460182fd0d7e532c17780fb21a643120edc34106de065c022838b0ce20ec41028b192782076c1fe956719710e2e03c871b0d460ec40cb8341219601141b78fab259e492c08782e5006e0ff438e885310661f341ce952114c604a458c4341876a0d040cb804507160f041fe925104f60fdc46c8b7b174a0fc45d443f7982a494413d871d07ee2164ab3874d06a259fc5dc43f783da2e1a1e0c00907fa0f0438e43f1aace40c4b1f8369047203740c183dd8c2e1384ae543c183f60e9e388925a87170d041fe819706fa0e2cab380370c620e9a1dac3b1008a0ed479d8ba6876b0ec4022925104f6255c5d943b1808a002408643a7a4a209ec5bd434184d20d041d883a724a253ac13d89fc876330541d3d25104f62abc9e089fe868309a4022925104f62acc9e08a0284d30024022838b04d20ab41a083a7183a596c50943a7982a09c41138a148717002438e9531006e12441c54383a28258945f84341958a3054561426998422b2461796d3143107b62aa838283534b3c0878fab06fa227caf2834105ca07b434c82692d3a06a21c4c33125b90e0e2b98ed2850f3d5c55642718afa56a20cbc04500f2065c78e824f801231520cbc04504e2065c1279677050e0d6e1ee8da6850f0dbc7788286832f065c1274271849e0114138836f04e258844ab82879bf6004c6684205840a1e12138d25104f60a1a127c009008a08c66278c39182a30aa105d31b0b9a0bea0fdc45917d107deace90f6834f2994539848f14a9016652f8848808b01640fb824b07ce520c38c85d3034e53941f8804505964de40a241f780b2551c02c83e7290605760a088611cdd01ee0048c4480b301e40ae805900f60d6c720407b80f205740fb973b07fa0e240cb405980f201640ae807b2e7607dc0cb8df103f34f2c5a841979eae03963488bbd025e2aea03dc3fd2e761c3cb1886cb07ee10cc214934701ca01ec0cb8adc83ef0ff400481f706b631520fbc389187239d461541cf9ada4e620aec383001201e40ae95330d2230c450d85c72999057602c815d03ee00240e7886106de004c10541f7801201640ae8a2318722c2461541cf9eae093a0c6c36f0f924d1408784c4821354cca7194cd1861016602c8079074d03961bd836924560372057cf571889016634c837d001217bc310844f00f202bc18288ef1f564b3cb9d924b2d86552c07280370282127408486bf03ee1bc48a583b508d21914014802d04e210cc91e83c10176073c5138ac100b210740fc832d0f8d0426477879b1b0215a47ee87390c765202072d73b05765cec38e88530f9a20cc004848b095621841ce40af831a01e4291913b015e0ec206fc32d01c902be24e800902821bc436386bf006e0df43728621089e1c449e99165086624f49a38fb501be5c3c16782e3021202bc00c8017003619641e080bb039e10745138059158207ec1184523a61e0632118c231065a4d4c3cf451f80565a820b0c39102c1143632a85e6891b195424644f587fa4d52276c3772cad13a62df942e89b3072c4f044c783964e5a25ac08b138d12ce07c8f96831b06342639062894320cc25094c90969063638e88531066002403c818d096a1c744298833096512d625a8ba0898f0df4a08800900f20aec38e885310661f3401b848b0956532425ad521175d06360c68df089675324255c009094330aca908c1a89172a6c5a888b118a911e6123846288b32f9c60a8c21092a54c2156c2ad184d0db61b68e26887f0bd404c84ce87ef1b2c86043e19c6a30546fd437f802658143f2808901420cfc6c496ad0e0609b40dc943886db2d343db8dec8683227caf2928b01ee35b219fc2f50bae104c34b853d1df90cee17a94132b761b3464742fb985e2c2450c42b7882e1ad434b42ad9896305461a42a19eae0a1e5e88baf182a2ef2127ca0b175e2c245de4205892200da0c6cb5129d231520acd5a10909049e1b68d8908c9039e2e1848f017101e634a800e80471c640b1858321c5003e011869d024e01e4073800f02b2335c2f9802282b31c4c21c8fe928fe4e02093c02301ce01e4ae786490a421c6c007812702b2063452d85d90be60a1a0c6d5cf0e36003c0118079024e192429080e707d6063412785bb0409093eae7800f02b2049c244833b0e4508160af95550b6211649ba418d87ee573a0acc00f2b9e049c2b9871b0e260e3472a843927ba01241bf8a5b0bb20632093c6490e261afc35595410e6501e601191152b9e122438d80e700f2296c39180230be60ab203cc023222a1c6c011869d2b9e1924290819501ce003c03c8e55235e17cc1778f190ea2057c1f5937523e24c24166832705a20dd40f9845080f3003c0af871900461a741f595cf0912192403c838d0be64cc4bb482d1035216ec83440e78bee008a03cd08f25420fac07384f301b64c1486382e500f2363206ac2b52c99008e093800f00121c6c06a85bb0d3a008c0ac820506823ce40af86470cde423cb3583eb1afa22b412742058e360024007812701aa1a74011970902b316ecacc95cf0c92597c0ac83f72b7a0a842908a5b02be35f403c85b480471a7406a85bb024e06540078205056e0cfc01142b7832a1a7406a85bb001e049c10282b6849f043cbb64205ab32573c324822d040a17bc1508521049e3c6430793d30c1248842d883270796) (ReplayFast.packedGroup 6 0xa86a908ba8836b06d40fd83e11b9907ee2fb8060836b196c03081b5152a17dc34c80612e4a536c38d865b093a296c2ec871d10b2209c15d803722020a8403e89a70aea1e6c25e86b50cea07ec6e342bb86ee0dfcb5382db03e250b2150cf5329020b6c0f887c884630a8411841b580c2536c25082bb285103960c1958a815f0d045f64061801201840da803d01ca02bc1b483c1259209d41b685f10d2204bc7ab8bb087833d5c964827506da17c4558436986d202bc03085f10d2204bc662436980c217c457140af836a02bc0728061007a0da41c585f118821c7c42e87ef24a609d41b68bfd16ce41f44c1841704524f4c61d43b5872a483a1c5c0610be22b1a1b6c2f52c0a028c04f848d011235cc7f095bb2e9a060c26b86ae81cb06d401e806107820db47ab92c904ea03940e4c2f5002658142468089014635cc7f081e1096502be03081b5007a02bc1c583b505ea10fc9e6843d0876135c0e443b5836a00f41c580af0d7e355cb95813308850e2e057838b188a0f040da803d2b624b221c5c5f100c10bf617a8f9e82631afc6ab8fa12e5610ec0e440af815e01842f8871b006e0bf490e872310a6546c5d840af815e06d4098803c85fb3d5c0028493185902be03085f1015d0a1ea8d8036815f1c7c42987cd015e2ef455d8fe716e106d600481b507160bf41da82872c7a10a434893a1265d0ed60da838b05fa569c3484287850e1a4217ec3f1076a0bf403085f115c633143db8cd287e30f04a1192c887832a2c030438b836a2b341c58369076b10a421f41b580c20bf41da8f5701ca0f040da842920863d5c38d83f1016652da1f8c5f1156253a45d843c187820ed20dac1b50d210f067ab8691155204bc5be43b580c200142f88c2d0763124c01b438b80c20db62f88c4486d301842f88bea85fb17d403042b784f62dfa143d73b265d0a0635a944484730bd4a0796ad28f63622102c2f5288a1b3c7cf41fb9c5e30546fa4035847a00d20efc02b0385066e028939b027906369cf94c48167198427a4061aabe0116004804500f202cc6118b1b0d2204bc6ce40458012018402280b300f25c445664061808a02cc03c819a808b01841028079008a02cc0c681fb03be1a441b6812f050200ec1a883591992004c5da41df988e5844b93827118a10186102807901662cfc59485bf0e42214c03081df10d1081603c80b3040a17bc38f88530f9a30f47f38dd6840b17bc59a41fb83f64f2c6f08229278a105c6ab8df083f7311cb93872310b6217462a882d0fde01a20c6c009008a01e40598c0115f24f2c69140b3801202cc11c818d159a2c746d087b71b6d063611c80b3031a0114afe871303f60e3421c940f2bfe0a1c1b48bf9183a30845b18c270b7e08a4a8e41fb847202cc56f8205183a30840fd894a847308e4059818d159a0adc17e8691025e45a46d342fda2d22c8a15bc0b304722b3458e959f0d2108e6059818d04720e3415b828705fa0da67ab8691025e2e8a17ed16918550a1e1438ac2856f565ca1c940f002e085caa942838e261bda11ccadf17ce0816348812f196907b6327902283532fec7ab8b8e831b02cc0c681a9001207b40228f57007a0814348823905061edc40083511746004c65a4283963e2b7c556801306a2527c15b874a84732c640978d9a840b01145798d150f6e34420f6c045007a2fe46108c27158608a438f8be710ba1fbc22d898306a2004c5b141db8bfa105c78041a9808a0634059800903523d5c0ed9621006e011438f885d0fde216c416803d03da58ec1028ade83db2e9c0f68aac840b1c7c42e87ef10b620b401e8cb903db172403441db808a00f45c6963b1925073e42d85c9050506a601e8bf918422b0c11493c5082e355c6154197992a58ec5c7418d8166065c348818d025e17bc58b4197801217bc60f418d8bde3662084c5ef1a3d02ce8928036812f1724318404582120ff40cb80b3027606a40c6819702120ff403c8097008a00dc2e481da831b065c059810907fa04ec0c681a986de073a0c6c1970166042403c8097008a1a640f640b380f2025c0cb810907fa02cc389925b035102ce03c8097008a04240cb818d01660ff40ed85bf24fe3322059c079032e04240c68097008a02cc0f6c3fd0e3a216442d874d105a076c0f684292086559c818963f06a20da4110823901ba18a42fe87390d6a1b443758e3c83db33ac0f68cba83b72cfc6da8bcb19be024cab387a31ccd02ce03c81970212063404b83fd06fa559c6748b8319762b9c35f80930166399a0d4cb7519a9042603c8045012e26bc0048108831b58fc1fe818c812f065c0d480970e1e0ff492d893d0daa13d204bc1db0352065c022809683531c6c03c820503b61a8c2dd804503520ff49024205840a065c93f82fd0716076c2df8f5716f90e2e102819703b60bf41fe83a700120d062df8be885fb01140cb820506820ff402283a705f90d0600483fd074e2fb217ecf57170109a61fe837d2ace24f47d084f4840b08140ed80450e363d5ca5b420583b612ec02280091432173c01b41db86820dbc0cb838b02760ec4134834103b60dbc00482050e46214c3e682fc84d3065c1a0838b02760dbc13483b187fa073eb1f93a108d610cc36a81ce85fb0bf40098adf284a28aa1c5c71b00f21a8c1a0836f032e432c00480451f564b3c925810f05ca))) (q (ReplayFast.packedGroup 6 0xd1e21486030e6a407c303892f018e0d1c234832303e2499a303d3810c07395421f45e986be15da2f3d04f214901ce00a80728bcb0a7c145802e8bbf042c4c7426584ca594a2e6c0f71e0d0cbe4db8227065e34fa2e0c0210079169616d8dc881d710a4075843e8b0b50e438195dc8afb0ff4a3445778be21924b4982f50f6612347f08d73069a50e4add82fd249e46922bac0c7018a110a23cca3508f103d608080f50a31102620483968adf133401b4561a63a1042272c0171b05121624284e48a9708fc44c4539818e4f1a297d0091df6130c806452990ce41ea292c5370dc1148e14993ce827f0ce409f44f5aaea282224fc029002e0a8a060c0c11e5911e623c866e888b192480986692edd0f3696896fc85430ab4149869505425db4051901320f200ba156c285055909c62df8270855b19243c687b3296104e634a87190566395c43584f5055a057c1a096192c860c0c324965f0f1a1484027849f1b1a160409c85b8855b13d41b782930d3e21ac15986950ae60ce49e782b50a46111405085f30bb2147c1569013079a4902291c69f14b630dc2ec8141215913d64358e570146148c1a096192c8613d4181452390d6028c149869f05664f3c15a8e4f09eb1924a58878c863f483c18f42138e32084a26bd6bf0e0d134672b92bf060512f61c692408833361420c433f87220cfa255c2dd0cdd0e1635a84a10709112e225802f2cea126cae744a18c923a02245c2cd028d0a8600b802b02c6160c15090a688f3015c80944598932126c6c242a98caa518c154444996ae04bc6fc44359be604bc5a94431977604bc55c442d9ede20a486b438989260e2220fd6450ff2146220ece6120b20c348394165885a05941e943fb871a503c1af9439086a107419d837107f5107632a81b904da483c050960487ef0cb436c43f5957204a4504421387224df20bcc165042605e21c7c0dd0d861fd48e54285871e0a121f8c165214d09be1c782b504ce09bcb4343e180b23b7a1edc49318390f562e2958087834abc8f843bd871a503a1dbc38d06be15b421c9380875709ec88443899f3a198a1bfc03706d324347c541478e26051a19cc9651c6e0ce46c9435f871a10e4a074285850a4dc21add619085e54bc8028ffd08f203721aac4d723950d061c7961a81ab0e3406a433f8b0659c2198c0f701510ab638c851f21c6160401742a1a34611249b680d928ad08c6220964484174abc1a183d4836b124c2488d1082e70b1c1a18faa82b71afca6595ff0e66087cb22414788720d7a09cc6830d5503be2fc80608043002403085f9004103ae19f96a6807f152c2e385cd185d00860da80ef007e0084030836f068217dc075810d8e364c6caf340eb80c20dbc1a085f701d602be0b980ae81d701841b783410bee1c7c42c874d07b6196c2148f67200a4fa480086b504fa0fd4374849502b502be09c8cc68043196c057806101de00fc7ab85f70e3652dc38883fd24b617cc01040af80c200fc2fb80af184216fc60e40af807e0184057836f068217dc105854a815f00fc077871f10b21d340da80610bee0ab405784291e123d9c9f480b30d6a580c150403f80c203bc086836f007e03ac21495611ece17cc800823704fa36b2075c0610be632da01fc1b501de1c8c42988590e9a03ac0868f6f03f60dbc42d882d00c200fc21495610be6088411881471ba909f60c186968463379484a8628807f1c8c42988590e9a21443eb8f6f03f6532442d882d089e01840e5803f077a09f4663892306d100fe32d803e821b03bc0da872310a603aca64885b105a01840868bab046253245d388d906aa2dea118d16516f504360da80ef01d61c8c4298f6f2992216c41688590e9a113c03081cb17722ddc46d88dd021a0da45d9410d9ede53248b28b7c81d706d4077872310b620b442c874d10a601842278231060a0dbc2fb82ad021a0cc447a835b01d62b321adc061036a1c8c42988590e9a08c42fb810d055a113c42d882d060a2f9c198c8091ede1344a05967f2c0656a447b852f075508c60da80ef0e46216c41688590e9a214c0308231055a043419888f517ce0d562148f0901d60d44a4f86b527d103ae21490012ac2559c11b818301d50cc67b7967f2b522fa41a89746846303bc118916517cd08c6077872310a63dbc8b28be881df07ec11880ef06b601841aa86530b9a2c246f440ef846201843918853106603bc661837f1b9903be0da81fb0e46216c41688510fae21643a68853101208c4182844f07120f041f084d12b5259fca0596030a5e07fc19880ef06ba4b4c3e0805d00be245c3ee841f076d0f86030872310a620cc1bf8e34878306d411883890e46216c41688590e9a214c4048305089e0f0426895a92cfe502cb01852f03fe0cc4077893925a50f060fd8ce687131c8c429883300c233ec726837faa1a0dfa1b4c4d12b5259fcb018bd90a5e533c1c4435586de0d061fe96dc85f7216c41688590e9a214c404940b17b108c60fd823085430bec61041b5854206d4030837d03f64a3c49e94db006e0d041aa8acd0e36296c38e8853102e20cc6b4849312ae5604533435586fa0aecb3282db0fc90aee21984311fba417437d94a485431c6c03081b503f60aeca6d803714b61c744298833159a5324150434186fa4a3215dc37d251e17cc35f93e908620d5437d94a528ed) (q (ReplayFast.packedGroup 6 0x1a54065856d270210a421c803c81970a4cad2801f0c9a192437d844515e2395c190803d05be0b34109406385c6552c1689379007a50242be94f31cae4c940c9927b0245007e149866f003e018a032c5e71e35018e28b8326803f0a4c33784990f661a7c00485f906de0d8c17082df06e2081400f94370196033c06c85f504aa145c03185d9064a144403292172176068c2a2859b046501966b993de80c70a4c337851706de1a7c10280cb019e17d4031801f286e0b3416f84990f661a54277851100ca5a043528d850fc10196067943705be0b841b7869f0d2a0c142a2841900c9032e1b88293019648843fb8b5481971a54149866f093212e40318205003e50dc16682df05c20dbc3d9869f09de0c142fa8517019600f403280f303c21762065c0cb07e1019616682df007a03cc0ce80e102d2296a031c205003e50dc16682df052619bc170836f09321a7c34a80630972055410d821f00ca00f407985f5035907860b480e0835b13bc18291f51daa17640b4851701c1019610f821b059a0b7c032415580c60dc41498d0d16aa4882031c01f040a0b3416f836f052619bc24c87b30d2a45e403181550e320f620aac36f02a9018e00f8205059a0b7c149866f06de1a54031815583c25a04288861b0a89018e3d982930cde12641b7917901b20d8c1e88c4925064dcc178942b0c36018a00fc371059a0b7c149866f05c20d8c1b784990d3e17e434e869500120c1432d80bb003e06b437e87050556477c624821b2b7a08ec29b85f504aa114490b815484771b8414b86dc835b0d8c149866f09321ecc34e8695035a1b8436e87132b324a4a0d6c2930cde12643d980cf1b0a54b200fc2930cde126405d8371059a0b7c170836306de1ecc34f85f90d3a1a54182865b035a49ac3d2801f0a4a033c06c96ad05e617d4017825504765cc40aaca5b02a908ee2dd85d92426049422641ad852619bc24c80bb06e20b7c170836f0f661a7c00485f9035a1cb4398823b04fe03648bc85f50e0e09542ec8583242e56f40d1427f852619bc24c80bb040a0dc41b187b30d3a1a5436e959927564f541799729005d08ee1b883630d3a1a5411d86dd2e020a5a11dc7310e5a0d8c1b782930cde1ecc06780d90886145c19282f104fd06b61b883630d3a1a5480282970e223f920aac15503590816149850b0cdd03861028f8901c24042102cf5901c240243398ff4833b0b7c76a41519caa0812079c1511a9633c40ce8b5301e637cc11d8e2d0012315c21a8e491fce201c3e983510f2a5a9c048887c84931d34926415199e2054412480f32bca33c416d963b1c910266a0782f50d2e175c04c848d0dfe104ca3d853d03a249ac25a426f85ea1a5c2eb80990eca14f433b926b2df90926137824919e203cc725843f1c9109be1248cf101e609bc176841303763852137c0f319e20924137829b1c9109be1248cf101e6273c13781b722aa104c37f82f527010a6ea0782f50e06323a137d041019209f41c3424999e205462148e4a822f04a41138fde81e703cc72481511c76067421a839916a62f5432482491b8a0f8c0498e612b7a045408b89bb1c9505460ce8399230e05446e282498be238520a8c4ef086a0544492423b8bde38520cec5f31c2903ce0048c5681a3129c07980d10c8903ce1f686450e4e03ca0c5c5f50c8a03442fb876324e6067434f8c79006d03ce2d785b10b064cd2013c0370bee17d4013804501e60626336849c81e719142fa85f7004e011416e829b0bde16dc07985cd04ea0b6c27892c9183903ce02285c305b61ff2013c6a10bde310c2f785f5004e37746d8848f1af1009e01385ef0bee377459d812f01e6207c2c740f384ea54a206fc12f1249034605d84a70e1600ac2c085b30316083c1e38166804f1a7437985f5093a037c2f785f70c8a1a8434c853b1af209bc0c49195004e30940878193064e4a7c11d909a804f17d429d849d23d203cc8ca85f70bde35e432280bb0a8216dc06880272ce648bc035805b2136021c61b81692b72092485493432ba61b6c3a983292bad09be350853b093a3b7a0c4c5f50bde1a846bc853b093a133426080d1184a0b8c8fe40d18bee17d432280bb00360cc405d801b0056009c01685ef0bea16dc29d849d064e03443d78f4f22fe3702068c64501fa01f4adc80d10312554ca5c8fb719e9037e2f785f70bea1b94379869d093a1a8429d9237232e48d48f58d79099a13047cd922d05a2043c2db91b7202e037c918416593062daa09fc5352afd04e620e83ac801f04fc34e8695052656640d583e7001204e4156800e827f1a7c324959903560f9c11c82af0e32597c34e869504de112c09f96750b020594b62426f87ce5664157965f0e321a7c0d58019005a09bc1e4859714b63b52157c6492b320f9c11c869d2c320d6c1a0869509e5059611c959908961a7c0d583e70d3a1a5409f967509be0b1cacc83e70d3a1a5415781651ffa0f4c1f38649275a119209fc00f0bb2296c09f43c9805e36148c142af885610bc32483e7047200b485b84f30792148a125c5d90ecd06ae1ef81ab07ce50d4aa3800902b906ae1f3815f0496174c15781aa847710c45b7423987ce108c23282cd1fed081632487b30be20bd4a0995dd0dbe3f846b99333287208e4add8205249e07b2116c6491caa0bd4ae7823b2bb608b2303c2532091) (ReplayFast.packedGroup 6 0x20e441986b5101e211456686ef05ea0d4435796a709a6024427e43b787f230841db840b8d3e31321fcc17f11fa2b341f8c5f90bd10ede0bf84ef00e90ea638483b682ff30440bf83a929be31320bfc3a9189a00fc0ca817f07df1a7c623417f892605fc61d85f32bd50f266328f4c87532b3462783c90752311c030871316d21c6c1f78c4b078e1c7ca808bfe87df313c1e483a9188e0184141835a87530f245648b69187617c4610807910e6024c16d8e66862f1afc1d494370a0e142ca6583172b9d0f7e38f885310b21ee43a683d9a492247485743c98be630ea1e3cc4d06620d6a1dfd5a1181d0eb62b19592874b0dbc1fc438784fe08b200fc009003d0e16321854a86cf0e1488c435b86b60d9c6729255001222445f643858fa620747c6435b84ea0d6c1b38ce500f217c466943678d3e0d6e6548cdf00122fb41ad8195092605fc09785f915c90d6e1b38ce5197200245f68cdf19520d6c5188195034a04b4b474367995232e48928cde86b71a7c66f8ca9080600245f6835b06ce124c0ca436799ce17e49398ae5032a16ec3ae435b9952100c32d8cb909221a8467185730aa60cbe24e920086572eb427c8bd2865330dc030953285f7053455f42e983062f7a0fbcc4311622cea01fc03f0be2285a0f0ca23007e283c0ba8a2103ee1c742fc885d0fde0784069845b082e4f4c3b841e1944600fc0f08a0f02ea28841c38a1b03ee17e45668a150e3a214c40b83292b9e17c4197417582ea1a7c50d403f807e286c0baca23070e28840ba835a807f00fc34e8a1e807f00fc34f8a20807f01e401f8a23261e1ad4a4f8329141e4594506403f807e284c50c855500f221e419581cb0e460ba419482fa865f12241b34175870e28840ba8385070e28843848a0f074a1cac16d8a11065e284c5668a15141a546c2fc836d0fce1dc44c189f4874b0e942dd8a19070e288450a8b990bf2284a1d2ca111432094c50787710dca155c74d8a170be215ca1c3ca170e360e1c2f88a12870f2884002849514290cbea908833108a0cbc50f8a1728be2b321c2c5ef142d0cbe2a9924d065e27d20baca110e120d6c1c28a132a420ffc95b88330b7605d4a7a8a18870b0d6c38485f514321e5c50a435b8d42287a198c23900410cbe19784ef1442449403a8a1a865f154c566869f14361244a9088391066203c42286ef0a060d4404896a714190c0e2198302865701e41498a1313be01e443989f50126284c50c85550dca15cc734432986b20a4c4fa4303a4e61c2430493d306060c1c99080bb823a00ac05d85ae860f16c4a5c867f06550c0e1f7915726810bce5428ddd0b8a35e2178c38d060d0bb6535951713e1009e31f8635004d0b8e6a98e3904522d7a15fc24d047a04ecb1880dc855f1b34a2242ad986e5bea150c5eb249d0a6e2fc8074852f0a4c116423b98822b3462e85ef047617c403c8275184e240cb998bf304fe2db414b93ab05ce17cc38e8acf10a6024c8b04297847617c403c829909c6240c11d8bf30c9235cc14e427f8c925774145829f2b36138c017423b8e3e314411d8c4b186a214c41994ef0bea309a11dcc51186a305461385f1188108c6114941f0e46105cb3d885a83c3078450f421d82ce046c10e41e78096044c0f3813c840b5a5c37c82312a7d078610287132d2e078443d815b15990816350820483c31a840f08205944203bc34e8a1a83c31bcc1a881e10d420ccca9f8a21141e105c01f80d283c31c4c43d860f2b820daa0d6c2752af906560ca8009185e078434f8de0832b00246178de7032a2ecc6f18cc703c237847e7822c832b06b469081950472331a0cac1ad1a4226146f48cc7032a4a946f34195835a34846ea8009185e00849648de104ea17c40ca41ad835a379c0048c2f047637941ac827f040a3d5c6f0427f8d6a527a102c2051bce113c01e947105ce3754250807904ea0efa11dc009185e078434e8de0835b06b43508de4835b06b416b800905be1a7c74f8fa7185d06b61ac8ebf0e523b2420181ad14e108166638205047637941ac83ed1d7e122c6f4423b8d4208166f38cc7071a378c6f4871308720024aff8c2f1bca3d5c1ac8de10c921c1c6ea8385293d07866f18cc71baa37a44c28f2b2afa2ecc13a835f002607846f385f300c107861b885f3087e10f491081830c2e3cb20d6cd65034b16ec0b48a5b0e164adc2e285cb1a42002460681a50282094c5938225025239b20d2c0370b9617142f98dd4833b17d42fb804482ab5d249c341238c76481a079c3a503490386538822913c9032e2ba8d0c80eb0a4c03c406388a643543764023865e538200fcdfd1aa2316c5ad88071c6d007634f801d003e19242f88e1a803b007c32686490d3e0a4c34a85f90bea56940658023088a007401e82a12d6a147a00ec64d0c920dbc72b92af06064e8400e402381960a4cad285f5003e199c32686490df61c0c380869f0bf21a5400483050cb6008c435836f1cae028c28a82ed2026018c26882bf098a0ff40a08a5b0bb22874836905f1e3642b484d84c900e9008e06585f1052656942fa801f0c96193432487030d3e1a5401e80e106420c9c051901300465af42ec851e804700f421b840b00460cfc2dd81250e46214c40b858d1bf5038614995a5001217e417082df059a084c8fb802f0282028c23c40cb803e192437d87030d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2401083330d6a00d47ab871b008e0c8c42c874d0662580c5f585f117cd011e0108f5700120e0a01ac0091eae01d2013c1cb00c23d5c9298275008a009c00480750ffe1c6c2f88acd17d60a0c11c8323182e2ff2013c009000a0ec461c400382d2009c35085d90d4205a400180270d3a450403b86a1006a1a741be844f039617e4024849d12a100d67a98427084a50b41be844f020a09440e591850d3a049cb2281cd093a14ccb33803700923512013d42d0c8250b41be80270df1000e1be80470006023401a86a10ad215ac2b880ab2bca227c6b684ec806b24f437c803508d502ae023808d0d3a06ac01b8699030205a4001837d0a8e1bc42b4856b0ae202ac16e935900fa011400b80ad1f8e04549b491f504ed02b603e8019008a4fc4056803708c64a9c35784d3065204e419540ab86fa011c34c808d0d3a060437885690ad602ac172818d1a8a3f1ca1640ab8356492c3568657069256dc231408d811a011c0b480032c4a1a840a08861049502360b486a100061a7403bc1410652092a001c6a10005012616e82d1039a296caa5930c800750b411b8f532cca0914023837d000624f415d86c3134e1be46b68c690d5d000e7a9842b285a08dc0239665048a072c34c837d089e05a40e68a5b03e2478480781ef03ca000c8e8808d1a1a0e3ca52833f2e4a112a023c37d089e1b940b486a1008e50b403b8049076602ac1228f53048217640b791e11f0a0f2c1e783d11d560b9435c91d104c6082a055c1690d4250b403b80ab0496046c0c985ef05e5064e0b481930495046e0b4824b0236064e31f908c8237173c2e38ca4815705a450e404980921a8434e803702d2011ca1680770d320df4055823d023605bc321832910c63c3424e938f0a824c9a08dc1672556160c08d84e50e0e485c2d68d448157012449e8169008e50b403b86990d3a0df49458b91015605bc107821d26b6078c3718380815705a40e6404982d21a84023942d00ee091402485d902dd01267a98237048a1a6434e837d009208740b985f9279e269c94b9303195d01de0f781408093086c0b3821d0052005c33c8258808f50b40b4837d01fa212c16e81692a964b3c07e807d00320c0400d800b0326011c350869d006e0b441be84e7009201145ab807716de2eb45e983f50922421203bc48b02710126aa592cf06fa113c0e58245260602aa023c1690d42011c16e954b00e60b441be844f0192002c0248077039609142ec8a5b261901de06d80d92a9601cc1be841f2ab615a43fa85ef09e213ca024c0c906fa118c86689a6808f552c03982d105ba1a6434e837d09be006400d804900ee196402380db01b2107c15586f10a7a150ca16801709a24d8c2f9947889a3552c02484f1259e0df422784f303960914055c5d901550aae7a9942d00e60df406d80d92a96107c15583cb2626485c9d684eb1daa16a42d38a5b0c821512155c71901b601cc15586f924c604fc2dc404785ba552c967837d09be0064180807700e60b44268804709f310aca61404788c6011c1e944d18d3213447a944f3808a36c226fc07300fa031406480fd1afd13462179296899b124c48694c0819b023404780cd019e3be2260cb211a3a08a46dc44bd89e225d225ac7ad02a10efe00483be86cb1c4484984290c26187430d90430ff60d9427b82472ac1077e7f081df0825128e2938600879b0ddc1e6889e891704a45fa447980423352228c03d1c3511361cd8074889719543248657005e2a5435141e9986e412207fc0ff03d1111622c866b2481110e309961527fd10d697385f30381108e38293be87df0dec800410d87de1c440e881550da613da055c0ab09e20434986441d818e4cea20cc093022d102e2e585572e711026251804f064d017e02f953a880b0b6cae743f1a67e14b2070c0e114790fbe06480cf0da205521e3c5572a3654620a8c151078e0d6a0a8c0af02a21a7c519415187de054451543ef806e12441bf8a2c876f002420240af946e0edc51983ef0bf228ac057872310a63dbc51640af8bee02ba1f7d25304ea054402243c78bde28ba1dbca37001200fc51785ef02a201e413a80af112105462f88a2e827b054414f83f080a7014caf6813d1f620e1e33391c286f354aca90434d8b861e12181c30329e905e6acc8386823f047c2044123842205e206ac65701a90456082812281e70454079434187d60d02191c23b18b50c5e8109682826b170cb2a4133869a04ca086c10d026905ee327817a86074f4c98785d12e7a4594181428b8526007403c417f8696065203ac17f188e076403a426f83d6104a03ac3c700e9076603a88fd07fe313c87d835a82ff102c0ec835b0516313403a83170042311c566817f05ea395a04cc09904dd0c5e566807502fe56141ad428b88320a2a14fc4290c050a2e1f78c2118222094a904205abbe0ef203acc4f00ea0edc3508c4a80eb05fc62681950e3e214c4198205184253bc03a8c46840b17e45ff8c4d02fe0edc62588fd0e3e21743f7841d188e08141f88316840b23f45ff83b71896313438f885d0fde1074623817f007a1cf4389969706f20814b5d905d013e0c9c191828b053e19a425e8fd686f305fc47e835106f2034c20b9716883b01843899697159a0fe6aff8f5502b50ede1ad8c1102fe0edc62383f9184210662f88c3a87f3154c2489521295a) (q (ReplayFast.packedGroup 6 0x21489093eb21b902de033850f00ed02d637280cb010e021483a908906320c6c3a180450a1214a2058c14902da02d4058954b1e5d02d6aa587ac8163083407b947904a2005c2fa820280ef020c0408e611faa4fac7e5816d02d63bec7f180fd1a8651e2033c0cb0e3602ba003c115022e049c03f82b3076602c400380b5016e02040b481d727d6019c7e5814f0efa1d141b7835d1ffd019e1b7807f0566075c0ea80851f460714033807703b21b9c0ee91c480ef03ec45c4067838a032c043808500ce01dc8e64067838207142c395af27d61b9404281dd23a619f433b933300cd077603b80ca83b3032c04291cf00ef0c6c03b41d78dca020c0438081010a44a48908fd50e860c64897912329e61b9c298912a83ab032c041808103aa3f5402680a30089075600b81d9038105164298117028a014402587c8828b20cc0ea81d707ce050403f82b303ba032c0418081028a044c7ea831906363e8c02289d70e8e0bbc13941dd81060204042946f1ff64484a9c81e703b30dbc7d141d783aa020c043808107ce44a480581132b7d0756a869482824f032c19888d2822f049c08b41938bf217dc490940b06b5049e11c800f1261045e11c892c822b049c08a8919071a045c46a80cb00fe02040428f57128e05ec42987b9062a09d403c89490c92573c06a849b248105ee38f80ca822f253c08a891906be252208ac1270196020c0408085022a2354238894708e61e443dd831504ea01e44a094170bf222ca08ac0cb007a01fc08a8947022e24642bb81791285045e72a8918822b032c0bd80608197045406581d7110a002447881d903c2045406581d7110a0024478808103b204a404181dc822b064c08b811502570024468411583b2064c08b811511c2500c3c892ad1fce237208ac11703b2064c0418081022a075443b4115822e064c08a965d11d1045e0ec80830102021400481170256506c3df87952806082c03a412b822a045c09586a1136904ae0ec8229022a078c20181170256032c04180811d2e399c74680f70e91078e00481ef03c600fc45084710d3a226a0f1c009022a078c0f241ef822e0764040808528361efc3de87950fd6500c9378896822f045408b81ef041e11c434f889a841f597434f8471139507be08b81e383b2020c04081d5844a04a40ea81e18f224ab445841178012076408a80cb03c60784112811703cb1a8448041e38012597448341d98256002445580cb1166064c4548081010a07642308359119609ec34e88c683b304ac0c988a9001222ac08a8081010a0c3c13d869f118d064e0ec8791255a00240c9812b117e23ec7f3898083b300240c9812b0106020445f88fb282e26020c9c1e30326078c08a812b019600242f788ab11e20764a0182290f2a1fb4a0a862283c7032c041808103c607944a09417025e13520f2c1e303de04540f280cb0106021ca0182290f221e5495687ed0736116c22a827506a2105c3b183270bba176c1ba911683df17bc0f18083010207bc3e987950417505c0ca41ef8bde3f9c0ca41e583c6032c4a781e50bde26f20f2d4030f224ab47f3899283c7032c09588b3119e17bc46081150e1222ecb7a887503af537c08a41cd801223e20c9c009120d04564d1812b119a032c4a681151372500c2f88193139227544bd89350f2620343de812b119a021c040808502f21924473831511463c5a0c9c12b119a032c4a681151372500c2f8897b0f26203404380810a0212444b4418d8bf2035a095c12b0be6268a095c0cb0bee05ec2f98009031a04ac384899711f62604b7a8403112506362f9818d24e626a20c6c70b0be606342ea8892831b17cc4cb89a9001217cc0bd89812dea23ea0c0c12d032905ee2f98942822f0204042811682df17e43054139a8720bd41ca8413087a0ba2095c5f31351049e00488f0823705ecaee4117a83643944c140cb8196467c06581158bde268a065c0cb022a268c00485892cce16ec04088fb112626044ad812d0236045c4b885f9117d046e0438081027104564cb80cb8196045400481270be6046a093c5f1024e04ac2c4888e8257599c2dd8083010204bca0b8791103216442c48c771115049e2c4803e822b0024b3385bb0106020408a85f30be2049c0b782270256075c7ec879082df021c04088ab116a22dc09681398aa2123c2c8909109f5049e041808103b23ecc4604115832a002404088f9022e17cc45d40cb93b6032c08a83af126904560938009022a23b2093c5f3024e020408b81390b1221fa09cc7090012020c043925b203e10042ee85db0282223c097903a824f1c249d288ae8237162443a41158852188a065c009010602044dc81d90be623047d98589112d02ae07780ab032a35641a68036815700dc27480ef0b82009c0658115023609d496480aa82372e8cb1d8cb4822b009c06580ef1aaa51742e480ef0e4221643a68ba30b82367c08a8da30aae1ba41408cb4822b1af465a40cb812e00da056c00917f502ae0048c1c811b17cc66240478d7e3e84a2f8d572e56182c06b80ca804f011c0138f5700122b4c2f98c44808f3d5c02340498dd244c4313404780921c8c02380090e362b340468beb17fa02ac60f80ef0e260a0ca808322815700244ab8c2c811b17cc0048027071501de2f88044809300d400480270b7e2b1400480350b7e17cc61640478e3e) (ReplayFast.packedGroup 6 0x24c44140e39bae4f2c59a40bd9762009c6eb40359c0600d45df409998822f147ab8e0e812b20a4422862b04421bb41a89560810710a40418199013101c67958bc680b7016c6bd406f8aae125a02dc06f1c46016c34f8e1280df01bc710869d00e101be70e806f0d2a01c602d8e1280df002462280711c2e038c372806f00e21c8c42e87ef10b21d340758d39012a05a44d289ab039603c405e8bc881e3001c078406f800e002462280710e4621743f788590e9a03ac69c871b012a05a44d2806f1c261a5434e8e171bbe3884a748b3d05362f24078c359205e49344c1835701a603c42a6827881d701c407f80eb020e09d40108e13022b17e403c410780124d3207fc23919b903ae0048c4501c72cf4a748dde817b0fec66e4095812a388c0048a87188a53ac6ef4095950e1a7c7098009188a01c46ef8493121a560203dc12d206501c602d8e130b3e1a7c711406f9c46017e0fd80aa80b7377c03d8d7b0926016c2fb837f1c15016e7578b3c807305dc07581ff03a6038c03887590f3a08bc31286bb0ea620843ee931f00724b94227875700de0c1402d81b1017a4f9c0838115022e049c764805f01fe025435484a31d89017e003805f044614ac73e85a11d85049e00386f51dce0b24756805f044614ac09385a11dc5045e0ff80e303a601bc038875300724b9422787590f3a08bc31280eb036202f49f38107060a3b4c37a8ebe822b0c1408b86f5022a3b4a08bceb3066a12c421082eb0a560ecc12d82611d8617fc07f4115860a1bd475c830b05a63a8a083d31f060a3b647658e91020e3af418583351d4e0bac16082611d61041e003808b1dd6041c19e82c91d62017c111851b024e085406e40bd836203ac0e980710eb21e7435d81ff01c61d4c3ba806f060a00e4972805b017a0c3418483530f42152408b8149022a04ac1318e9128ea3b7208aceb71d763a2408a8e7a82933a947508e87022a39e2095c26318663b6ca3a8e8e822f3b6474f8eb518663b4205ec0eb03fe074c07180710eb21e74117862500de00e4972844f060a02f47698ebf0dea3b6205ec1ff03a6038c03887590f3a08bc037803925ca114c3f487d90fce1ee40d880eb0c4a1aec3a9882125de1dd422781172ae60eec9a583110f4e02f430041279d0a1bd47414117860a0ee42ef80ff05923b2473e8ec11d1604561e1819104364ba207fcea91d5a1bd475840eb83fe01c43a9882110bd032e0048860816f22445f740b584560652057d3db02025532043c5c5006d02160e281c3002e077a040ca9f02a202042f98a84810302045248aa5010a2a64004829f010e0bb41f182ac810f17c4542408581022924004803f0cb62a9404280af085210fc27a8c372a3d02160a88aa50102292432d8009007e229404184f52af9020e21480eb05ea133c34b809d082608640c14081950a2a7c2f780af01062a64004844f0c9202141c683b70be60202042c29d1549020e004803f0be229ac53c84951d3217cc61b40818282094c07f81e880ff30a4568809316dd01de8dc8c1a800f032c003888880cf0db40e4400780fe001c4b785f11302001e03f80070f1e02dc0418081010a019c2f8800911f6249ca0b82f5117e0294a8982df1ff5019e041878f010225c400480b511e5001e0338087022a020400387b9010a506c0048076816b505c2f988b680ef020c3c780810d3a2674480941700ed021e03387b9000e020404288dd283602d2033c7b9010202140438127010e1ee40408085022a12a4004806711e50456095808311be1e3c04094170be622a205ac69d1319021e4b985f1133101fe40487b9016e032c003808701020214277811500fe02d403c88e328360c4c4e284ff06a2151ca6589ca816b1f343dc8275016a00241cd88d080ff13bc08b827500fd045e0658079008a17cc4cc407f89de1f34004839b016e01fc47f88fb04fe23b208ac8090196064c08b81150155049e46e84a90399045e4048193016e032c0e689931eae248c1af88dc822b17bc4c040b7816e270c4bc817b10a620240c98988816f27040bd8853024e1a744e8400782f604544298007016e045c0a480090f1e053c0b580cb004224c4b12893a8327021c040944c82d70cc4065414f8106020447f8987282e17cc4634149924e032c4cc91410041045e06589c5066224ca05bc00910a61e3c34e8083010224044c69417133a01de2f988ca800f214c40481150196001c0108077022e00240a48127053e064c05b88ec824f20240438081133617bc2f88126829301fc4e0892d028b10a407582f504de10fa08bc0cb0042272c004890700ee214c40480870102045c2fc81930bee3954093c9b1280a25e208bc8530f1e020c04081171192505c4c4411790a602dc3e68ef5045902de3c78083010222bca0b8922816b0204042831480ef214c03b80091312020c4cd878f01022b34a0b85f3119101de03b88df10a620242f888d7281617bc47040778196008442987b90102021418a827500ee17c43dc808501020c5413a80cb016317cc022407781962664324866f130212244ad85c30171019e2f888fa800f032c08a8117000e06ac0134007822a001c11c85f3124d001e08a8117024e0e941f38115022e049c03f82b3028a032c041800700ce01dc05a80b102920c6c0a780b70089053e041808722524fac87541498106))) (q (ReplayFast.packedGroup 6 0x14e676827b17e90086acc8021057a091c0aa40218d3e003c34e8649001a020401080c7018a09341bd80fd048603dc08283392ace21ac38883bf0fb6014cae784af083635e40da94be80a70024336805305ca0cdc8144021ab320432006c021051602dc06c800d19ad04ee383903d0b0600ba072c00904ca490a006c0d9001a17e438880b70852407c81283170e690366010800f00421a7400685f90e2202dc38d80d90852496c2fa901f0e6a0c5c94c828d05b60ff494085a30845036600480b717d600342fc80b715c61c7c42987cd016e3f9c662400d81ca02dc010807901b2003438880090c92106cb64800f02b1039606c80b719ad036601080790e220b6c92d40a981b20392010c13b004202dc70680b70276008466a80a90852410c1f7810c830f1cdc2a1873482771c7c42c874d06661ad421780b707ce2aac7a9846506a21bac4cf40f19ef61022054c037016e113c0ea813b03ae02a41d9842f2a4a0cccaae8681132a0f9c78590cb0b3a229caa38eab05fe5d3c22b40a9830e075c01080a9135e075438780370336071c16f81d9085203c4234873504a21b2c3a3808483b302dc23c41c78042075405b81d88337002434c872310b620b442987cd004209d4226889104762b2c205803e830f02dc05481d5008a1a6416d936b030d02a6010800903ae075405b85f5008a1a6405482dd05b60b5c439849f26d6071c49e82bf08c610cc0b3819b0f5a5cda054d63105b60a44a349637294202a43f1808f2aa212f20ebc1d70042075405b83fd03b34dac66a41d783aa10bc19983e90d0247c20eac71b0d4609a438d86a3006e02dc00481d507ce0084b768c3d00421c7442987cd03b2075c51941d9804202dc1b08e0c83af22c457341d580121c6c0cec6a306fa559c0018150816f184c2f983af0be2011413a819d0bde54940108009016e5c541ad419d833a2dd41d7958f12ba10cc0ea85f1036a01e20eac7110be6535c22195af0d0e0a720dac7110012056429e84e72a6a50cc365829d051e09949ff419d80122dd41d7958f1e06184cb0a85f100f254d4132829c832f08448b84001a4223ebc00082550ac210dc20841098b9216f46ee40ef832e34a40da8d11033a34ac38f88590e9a02b40778d2502120654b0186b5192a511469341b58be2347a0cec0ef0d363492056c0ef1a4a1a6c0ce8d23171e34ac7ab80ac833b2a74077c1b51a4603bc0ce800917f61ad40da8d231a4e3f3c03c84a11a3d04f6324813c833b07540ce8d2a83ab06d434f8d22833b065c694871f10b21d3437481d504ea34042ab819d0329075600492c917f506d6696800917f606a40da8d2b1eae2e3c693835f192906d6696800917f6065c33881a9192a0ea47958b8e835306a401d8d2b29be06d20d4c03b01df1a7c695403b81de00ec69140ef8352340201dc03b007a0a5c64a403b815a34b40cb8d011a5203bc01d949f0aae1ad4987819481df00f40eb80ef1a46065c6808d2903aa349496482752b9e2e3c38f88590e9a0c340ec8557021206520ecc6490a421ba435a943728e25164282924b1ff219cc80c41d79a021c7c42988331a225484691800900f23f3c5fd41d58d2a348c680869b1a5606a607791251a21065e3508d2b00122fec964827503520c140cb8d2683531a740d486a11a5506a600481a91a4506d60da85f31a3d06d66918009147a07540ca8bfb1a022bd445887d1104a19742fa81b483ab002431081d50c42537400485d503ab28f40ca8af517f605a4b1a82271fa502fe05f807883a73f3c022413d85ea5ab4aee813d1e8612120e6c3e5181107262e4819483870d0492041c188421f7c0e040858e22424c8128429075e3c243fd861d03863db40424007800e4c1a0e2c0070e7d0706003876e83631eb40d180808357414c8d4416f9a1a05ba0ccd62b09220f6a0c9c70907e10646350806e83171a7c61e417b8d3e29fa0bac70929ea4f4c2e88609261e0f0c183818a824f01bc34f8e0e80df01bc02d80091882049c70380371bb6124c0a4965d150505262e290de824f01bc6ed8107829e00da037c117024e05240ca806f29be29ba037c0370292016c0838709034a2194037946b1bb20d4413a80131989052602d8009185a00dcb2e85f70bea2c946cc84c706f1049e01b8149078e049c24996e129be00dc249865b001229f42fa85f7093a05044f3812f1ce105260938037092600240a496e1029e05ac53e84c70bee279a0b5c03709263a620a7c49306d1052608b8351020e016cb2e80371832124c1c4837f1c0a09d4009835a824f045ca6f8037001205d42e28127099a2b1a093c0370b8a00242fc8c1f085a17dc03a410780b60024083812716ce0d6402d80370926447432e4127806e016c0838493024e04ac41c881d29be0f54500412b806e124c32e4127806e124c436805a820f002461681071761045e08b8d350b12002462096670b7600dc6ed849321be2a0a08bc117024e00dc68f849300b604ac2018a3f0b8a1d7457b85f91a262e642fb8d2e825700dc68f849300b649cc32e8839103a17541ea8a3e824f016c3848127274a3312093c05b006e1c243cb84932cce16ec32d875d024e2ccc2fc83ff25fa15cc19741278606016a08bc03700b61c240048c2d17fa1e5c1818074820f0d64a648ca30fce42fa07fd65d00b503c6776956081d7) (q (ReplayFast.packedGroup 6 0x674034808b011e2d2c0068025033a1c440bf87b7046203ba047c00d001201d456582311801022e03480c1004a00dc0ce800d0e22022c0ca80ef013208c400286991659022e38f828710a501a601b808b0e3e214c047951b004a009c38f885d0fde216c41686cb276e0674002800d0e220654077809701320274b4b83f900d22c5204ecbb906be333204cc00d004a03bc0ca871f10b620b442c874d10a606740028557033618bc21c822915c1023e38f885d0fde216c4168025006e0674002800d0e36002404e808f00ea58445658099180102760068025033a001438d8009032a03bc5948229013301a431785571c85023e012808b000a1b2c9db8037033a5334097808f156a0d7c573408f800a003457c8025167e1c7c42e87ef10b21d3442988170e3606743888009205e04d47218b1b2d2e0fe2045c08f000a01840128037033a022a047c009001a00140308025006e067403a961118623004a0f81db1209023642987cd2af1022e39188530f9a0e6c13a804525f6038a024d25302a900d65f895a7073900162fc8004802b0e4cb654005811600140128035011a023c00680c10012027413a929d01320a642f980a1005600546c683a3286e0b9c01b86b5033a0614391885310b21ee43a694fb1a2622449248b62802b1c4400280c1013219240558025006a0024046808f013a005405085730a1a28a413a871b09561a5416d8037033a12bc39187fd28b6214c42c885b0bb21684ad987cd0e9a20b411a81a3024a0e7c03a823b03560122055c58101431c4400280c1011a0024047809d002a022c94e80990c920a6442b409d80f202662f980988117022c2fc809d053201e204ec5f9011a06ec04c408b8bf2027400280c1011602340dc826d037600d40128711013259d42b98037014212ac16d80ab081a18cc9d540ab800a303c06040a188f610341d1409d811a06ec08a85f90133001401280ab006e375c0738daa811f0304044c2f501120c94b538371052202642c2808f0271026617a8089064a0a44b53837101160262044c089013a028409c8099837206dc174408d8be6026414d808c8133009400280ab19aa009404c80bd833a00da04cc099004a0d6a04cc0350e4621643a6800d000a026401d8ddb006e40bc5d84099806a00140608649013219bc05cc48901710266006800901821c6c13a92c90189023600280250156335201ac0050182003438886bf2bfe1ccc10f803508ce15d406d816f001a009400280c10e221afcaff803508ce0d14399821f291a532c9e684dd0a7100d62f98005018202342fc800d004a02ac060869d0e221afc39985fd2bfe105c07e871f10b620b401a85bf0c4e151ca65835101a634c2046c5f3031900163888025000a023435f87330bfa57fc20b871f10ba1fbc42d882d001a02640ca80ef08a60d44a6585470976189a04cc005011a0a0c01280990b7e0d6a04cc005011a0a0c04c87110d7e1ccc2fe871f10b620b401280bd0a8e189c1ad40bd86e6532a04cc08d000a0a0c34e800928be031a046c08d036a06cc002835f004a02f4002808d08720d7c0d981b5004a1c7c42d882d10b21d343888009006a026401b85bf032506d62fc8079058e0b6c0a340d989ba03620cfcccd001a03bc01281950e3e21643a68b7d205e3292046c5f9011904163688354811b0094004808d020a09d41ad85bf033e22445f3419f811a0094082835b0b7e1c4413a871f10b620b442c874d00125b640c2c891047505569648bee820b0234012807906b617cc65b8c1519a90016002829b02a900160c281b30bf238346ec8105000906762e181c883371c44a8d81950327155c02441858bf233a40028ccb092a32f20aac0251e1205545c2802719d1055600680250e3e3c240c2410da05e00da07ec71f01fa214a012c5f70049041624a8dac81fb20cc6eb80372a42366207bcaaf215e2cb2063c0d917d60adc66a40258bea011413a8009001a031c2f7871b03a6009406080f70d3a0316062832281ef01840048c3c804b45a400480f6802b009400a95990545033e44a8044818f17d400480c7019e0d7c07bc5ef008a09d406cd2c917d5033ebaa9169018f0a2c03080090bde30f403085ef01c503165fe83df16cd0306006803c816f4b245b283d9064501f637d86ff00f9025600d903080fb503c39694128037006c00684290042257470d401b8e124e94b33801b07fe24f403e863909ee184c3e5407d8e12031c06d925c80373cb4b33876308ba4d9ca9294a70d36008435080c10a82025400d9667033e054200dcf2d2cce1d8c22e93672a4a529c34d8709004205a435080c1019e03242a080952a960b7403e8019002e006c578831f23022e1204ac7090d3e00dc00484af273e543c25284c48043008434d80210e1e1b2c39a8429001a563c66d402180420ffc00683fd01021174440822100121c440868d5727d225749e98737048603dc08286b50bfa336c04180c5016e36c400680d9012a2d6c20c8bda81b32d14ad68bce812b15548198094816f0c8c05b8074818b00340048c36816f30a403f85551cd1008601080c5001202dc0ce40c5816e0084350870924b600dc06285730cc2127406c84af01fa01cc08640d9acce00240c9859909725494ad040c58e12496cb33824d0c7224f42b281d0816f537c123800d0e22043492d94d919b5) (ReplayFast.packedGroup 6 0x2a411d409d801a002404e8bfd1a6e34bc3db81a8813b00dc04e8c81016e321a05ec55701771724a18409d806e02ec04e80451c2238241148557109a0d441ac8bc7035a004a05dc009188601d405bc71f0452155c0e7409d806e016c0028e09013a155c14b87eb04922f1a04ece0904520a5c4c18bc6807b02840068af715aa2ccc59c809d167600f40228473108e0a5c0868ab0813b01bc04e40a180b600a405081271c3d028601480a101323822050c029014200dc2ab8439016e08a405d8e1b077a440c5e340bb806e155c3898439071a064495987630bfa18ac41887ef130602ec7f6840f05e20ea434483ac81771a7c5e040b7967602ae0c8809c8143003469b8191003b1a7c698400d8142003400e4061825204b4592401d803a08e466d401d80c20034050801d1c2200246218b3b1bba00dc24980df04f62f1c02d87110f2e3824b9d81490101007600480a1001a02ac0408c43167600746d88061006e00b42fa8e0881570ff400680a100b60e9c66d401d8142003400e8bc7014200346ee80370142003459d800918860184097889d2a2a202a00ec0a1001a0024030801d1b6200dc2a986950526395c435836f2496024408782e507fa02040fb87d1101a140c2478ddc80c3028405580b71c3e018470740b9806e042401240b7801a02847118e1b06c2336a055c0a1001a1a7470f40a9a796376a006c00d00b50286b3385d10b12064404c817b032200240c58191006e027434f802d0d42383a04ec69f166902660c880978d3e380a014c00500b5005632b802905f20e4c00a95db1399011600283b300c2025c02282752592093a04bc5f100b5023e080863724e102360ca879900e901a6080853729f101260818254807700ec01a8048807700146f7965d0d4200ec6f6404994e600dc0248b290be6375a024c195000a37bc0048c31005a1a846f6403b800a37bc3728175000a37bc3888609261e17d42e880d12a4e0c1c05d8166806b00146f7871128a600142ea8dee805b22c4ab2840a804f00440138037005a124c0048acd0292053c2c48a8c805b00dc2498009159a00147198b5708921dfc2c8881f0faa3f9a013c0110012009c0a08a1d000a37e41ff8e6e804f00142c48df880230024566801101de06543888027143a29d41ce87cd10ca00ae0d28036804f0014a6f8df8804b124c3ae4019918a386a008c0110fa22094095401180122b340838fe7168100160048011003200440028b2b001a0094008871f10ba1fbc07781950452115420b895d1bb100660028019159a53ac4f6801101820fac38f88530f9a00140048bf700690066012801100124f2c03a87b7159900460128009005a006438f835f10a60044013802b050e2d92015c049004a00440138019005a0a0c1af803b0f6e00ac5dc4049804a00440138019005a0d7c0028aaf020e2aca008c0190e3e21743f788590e9a00b41af828307661c6c0068005002201a40128009011a01245a48b3f15f2230c5a68ab5011e42bc81389830aba153c35b81fd0381023604b8322809300ec3db80ef1bda305c5da403ba796065200cc0050022009400480490076023400c4097ac220594600408f95f2493455a408d826200b201dc009001a004400280610e360094388804500761afc3998caf0f165b6a01dc0610e36074c618832318465844138402d800a0044004802d007501260308075032a4f2c59f403b80760184046871e807701845f7402d800a0044004802d008a09d4024402d8e220064b4b95ff29aa056c2208373020a0daa015c099006d006638d801100d21a8a008c005004a003400486492b321a74008871f10a6205c0458019005600b401d866f091211642c581c320ed00ee004800d000a1a74015802d0c9209d4144829301b2295a016c71b008a09d414992c906462f8c1ef8b6080571c44008838d0872006438f8853102e009438d802b269e051c52d858b09121012015c64901160044acc82b524810066324808b002256640028711003209d4022866f08b21264383802b08720354017811d09ae0b3c0a5402b800a006413a80450c9219bc24c80112b321164045869d0e22067c14285f1005e31c43a382ef015203742208161059e135a00cc00900324b245f44019801a03bc008871f10b21d3442987b90e361a74004835f016d004601280190022495200cc005001a002400880250d3a00640ca803b0e42216c4168be929c62bac57089911949006605c864901160014006800900221c6c012869d0e2208ccacc80692b9e12ac82a878d05b600dc20d815928b600bc6a284af01ca12dc2ec401180560be4a3886d10d6a0014006869d2b321c441c9813d2756406c12d802d00321c6c01286490cb60a7410084ef051241542d1813b0912497caa282cd05a20b3c8c0871f1736214c42c8037102e1d341e4852f0b1600440ca803b100203da015c08f2756009434e95990c9201a4388945b0116215c015848d08ee025c68c408f804a02f4acc86490e2201a434e808b10ae00aca4a8005004a023c26d847d1b1a011404bc57309561692047c009000a009432487110466023c0678499112a573a047d4370d6a002434e871b00ea0c8c38e88590e9a580c3248009181e1604206840729ae307c24c95cf090e400c255873705b616ac2cc905a81170a6405f40698d2a00140128711006e)))) (q (q (ReplayFast.packedGroup 6 0x2020a1c0050981007e002801e827b0014171413b800a10c209cc0050f6104de0028136826b001429d4131800a388a095c005186d04a600295c6824f00144be411d800a327a08bc0051aa104560028da4821b00145d64109800a30a2082c0051a3904060028dce81ff00146dc40fd800a2c8207bc0051689039e0028b5a81cb001455c40e3800a301a06fc00517e9036e0028bba81b300145ed40d7800a2f3a06ac0051729034e0028bdc81a3001471b40cf800a354a063c0051ca103160028dd28183001467e40bf800a38e205ec0051c0102ee0028cc0815b00145c440a9800a33e2050c005199d025e0028afe812b00145764091800a2d7a045c00516dd02160028ad080f300145974019800a37f2008c0051c9e00140088d4d003233d404280050022353467a84290e22061c045869d00f21a541a34079800a00446a68cf500f20d9200cc0050031022e0028019000a006c03c8026802300140088e33003317bc70d4011800a01e45ab8009159a37e47f387d30f2a08a40088bd729a20062008c00500122b3403c8b57089e1884008801b089237e47f387d30f2a21f4048880706a21dea03cc005226d01de0028e4e80bf001462f405b800a24da022c61300190096271800c801f0e343834005801e0a2c016802500be001405081f8804b003c14580a10129003e012871f10a61f3402f8ef5008a003cacc864900f2573c22c80a8801f003c03b805f000a1a440978cf71e122d62007c0051bf600145de8077032a1c7c42e87ef008a003c056805b166208a44c1869d1bfd016e00285f300b50096012805e80ef17d403b40259f9e009203bc04500f209d4964805e808b00140508df1008a17cc05080051c25011600280090142025c02296f32999011602f812f2de601dc09280450ba60fac0508ab51afa0b74170930b25ed0116050804515ad01de05080052e16028400495332999017e002800918b2002400280a1049e1c6c02f869d0645017e03b8009000a00b461c8ad30142093c045800f0e42214c404805f16e200342f88037113a30aa045c077000a02841278649011600244848c09017a02ec5b882930f1a0a1403c8459099502f600480a1049e1c8405e805f16e102f642c874d001200342f881cc80ef001400480768177192438f885310b200343dc874d07b242bc13a86b51d0201e205cc701261102de0de841281631c1cb5695dd090602aeaee82f51e8502a6989800c814b51f40f640a1aabe003401e80b0813b0d0c1f583410781026637c8fa30d85025e78e8c54812b00146f8401b9c8e00a4714801b0012314c6a48def012a00b45a7812f09aa21f467680911c7e5a9c1a88806812b025c0048c53025e00f46e080291c52006c6a48bd309aa03aa00dcced007a006c1fe8094803702046768dc10012314c214801b08d20d441b78bd3012e22c404987d11f661ef40d7831305ce10a42094097805a2d3a03dc0a505ea5814b5383fb091a0a441b18d7305f901c626c8ae1025a2af2037d6ab06b5018677b83bd05ea081467f844680bf0a4c012c02500f200f62f8800c805b17cc006402580be0092014c5ef0019009601b8009004a011456b8be1069631f2012c0050be6384a00ec5f102f1003600e869f0052003401e801c801b00b400684ef003a599c2dd803700de1544012857300c2196c248849d2379018600e800d006e0184247869f1bad0186012801d001a13bc1ff806080df00b404c801c80c31a7c24e802d001a13bc01b8573240215442a98e06805b467c00e400d803a599c2e88025001a00742fc8d991b5215cc63a858907fe029c60f8a61025a007401b908b02864804249869f1b5500a6016800900c200a461e406183220072016c02d29be007201ac5cb006d00b600685f7006e00b40ca8a7d0b8a0d9a016c01d032200b40148a7e805b007402d87092dea1a7c01d40298d3e0072012c6a1003b00a400e800d1c36388c0448cda803b0024621801d00e2384200ec01d001a336c72a8e1a803b336c00e805b004a006c1464025978e1a7470f8d3706b200746d880370aa600342fb8e090ae64ecc16f8ec6803b17e4006c01d005200940068b3b1bba3abc01b848f0bea36c2006c00d01fe0072012c0090052310c016802900121a84621805b003a1a74014800d2cba38447958bc71c360074014800d2cba1afc42180d719b500360068029010205ec006802903220202006c037006a002400680291885003603096ff001a12240b480610012131c01a82f30e9e3772006c061006a00340148d371bba089403d87e7004a384434e8e1f13062f1c3c68e1a804b018401a802902d20bcc0128ddc80c300d459d80090b9e2b1c03094cd164900d605580350252002404b8169028201bc2e28e7680df1a8434f806f1bad025e2e8801c806b0024350802c803b00743508034807b06446984035806a00a47044035803a1a740148e110012310c59d80b91bb9007600e8cd9003a003464b8035003a2b8c114803d006e02f466d869f19a900f60378229006e155c05d8cda806b0d6c00ec09d003a025c037809c803b027400e8009005b01bc0c5401d807a0274006805b006e01bc093802d003a08a405087cd1fce05ec34f8034803b045c00e40a18fce20a422a841700b600dc09387630aae540a04ec09d001a0284228409d801200f4050809d1c3e) (q (ReplayFast.packedGroup 6 0x16002812901b659fc2aa8845109a20cc11494ef00f10126a698144808703e42ac402f8266370c84340258e823d141038f40802b050c84240038002525c00840018022000400182f50bae03742094001805a0044012838d28720004b02801502260144017401580220004b53960505a6004400096a705ea00947d4960505aa0e3406680150292040c19d82c127f9005600880012c0a00941c69439005a0464148802e80030044012838d28720bd44e983bd019a012400d802d009a0054961801d0096005c02180a3009e026caef806101f21abc29b955300fa0004b6a8ed71d9a3a5c769855f1da1012e0168011004a0054026838d28720bd47d489d3019a00bc0908119014a323c9fe804b013e017c0a4851d0001017e16582c50025012e0878203029100be1c6943905ea3ea44e980cd04da046c64782a1014900561c6943905ea3ea406681130552012c017826d002a323c38b80b0809b0044012838d2872033405b82f5005a013400a848d07e50136016838d05ea0ef41e280b104da026c16f96fc804b017c0129193005a004417a80cd00c6004cb7e804d002a12346b9802f016e50e2031c05f005a0124008801b00120c7400e8067012202f477880c480bf0094016801105ea5814b53808522e256ec10d82d505a603cc0a44025805a004417a85d70d2e104c29e805f05ea104c066802501e20bd434b85d70a7a027493580ff2df9009617a840f0bae026c0128d7280bf5a9c935837101e20272024c29700ed00660168019008e017c01e869d0036012405e804700fe011c1cc80970741012602380c48033012402f8139003203640738063022e0e743e9879500520344075803d0201018e02480d5018d012602480d30092017c0718063005202fa031c091019e201405e404980be038c3728049007a018c008404980521c4402480e50276035c1ce82290f9a1f9c22a84170115012638886e5008a00f400887370092105c7e8801a81c7038c01480d501a602fc05e809120d6049c2c6881b101a00f40628c771f79038e02f839902560ff41d3809681b7045409780fc812f04fc05e405f8012025c02f80d5808a424a04bc10901c5022e022873680ff09ec069407d805a065400281371d31018e08280490036002401681290cf603ba024c097005200240168063064601d403e80b907c6022c03f804906b2399205cc0090269018e0168009005202e403183e30c921c44119814f01aa1ccc39b86b5082e57c41ac80d7111a036a06ac02d00525a62031c0f701fa039c072855506b21c4402287330e6e1ad420b806281731924acc80b92b3608b4aee80250bc902e601680290e22192404a835b017208a405580450e661cdc00684170d525a240a540978012192401687110466025c0948105023a0a5c1f195ab01a9053e08080e7027256ac06c40b99ec202e430287368297573c192832106e24fe203ec07500fa0c8a049c0ad012602ea02cc059034d050e7888037210d04fe02f812f012101c60388150803f0d441b9836f003d04f638c800e821300a403a844f026a022c02f804706460d6401e810900fe15540248ec7054a399209ac01d01bd00de25f80368267130c01b4131899200da093c557006d04362de8036801b17b400640ff89ba003207cc4e1001903c60de800c81bb178c00640b98bc2003205bc1bf001902ae2bf800c814f085c21a409da76a0aba042c45f032d00ee01d8df080b3196c02c401d959a017c0238323001a17c400e4083ae724aeca60407d8aaa0422024c0470ed60024042807f01c608a43d180490af23faa00ec2f500fa004cb0295a501f20074041827d030610ec1ee80dc810710f405b401d80fa5814ad285f3021e004c07c960f05ea0074b56930501ba06f4729841327aa0b7c0a4401d81060d4400e801b05ea1c0ca0784b309c21abc35a86eb108a3dbc05e407d813a01f405394512bba02ac27183b4814f0bd438186552392029a04ec0b90dca027205cc6e5019a0bd43818655014f10540df920e813b0334aee84e30bc60ed4a1c4083802203f40048109022a17bc07f8127013a04340628047087e020c20b888d0209027607e81150012042409785ef013a04240828143018a0e7402387cd221a040204ec3af0189011e3508047001902660a082530ef254cc828406da2be1ca48ba4065aca25522023d45f0021000e0328f05007a000c0368439008e0042036c0090052105c00182750262017c06787cf0be604f2032c2f50021000e01483770d3a113c04c80810bb2296c03281cb0bf204d424e800303e207cc0f5954b2265000e1bb91e9014e000c01b844f060a4b3c80a82d905863e648da806d07ed019605380990102000c52d85d9006e0ddc34e812b0282027484d849d0a2e03c423a8511259e0b64032409d807a04d204cc8ef06ee4e842be963f0422026437c86c30021026604e809907fa4e842be82112c7e536c477813318d259141e685fb219a3c9204ed63f29b64e844778cff0f3604cc09f4099ac7e4e84477837709f2026429a82f6813323bc0af83410e324e84b1f84f9228215f41088377013a24542b386f901320ac40b985b520e2068204ec3fd11de4e84b1f84f92282536c1bb83cd013a0264a5293a30171001600295768037001400d406f800a01ba029c00500a501fe002807e829300140d84081800a) (ReplayFast.packedGroup 6 0x84ca7f82e10096002c0018015005e477401691da805f072c012918d231600b6153801d1da5009619680a50146552c00b83b321561ea43b0935f2012401c153846f1da601a48084015814a028c0108035210a005405d4021814a028c065401587620042005c01500060294051848109720324010954b001659040164021814a12049ed84b9014602c42cc8024802b02942ca8001002e04f4017801500423d32017c0a50b32168405180170a6602c406283d305a20096000803e804302942ca8017027a516c2cc85a10006000405183b300124e3c03084b908da00547be8f211f0e3c44020805d0412042c0ab8777038a097412f8eab1ed2431c1a14015814a028c9c7945b0006552c0578519005900060018017013e0004052801527b611fc1c680090146257c2d0806b018212d200ac0a50002168405180091da604c400a90e70042000c1a7914f02da02c403090848043000c76985f90027029405180090282004c0129084802b029476980010b42028c004938f016200e4001834f0bf20572000c06b014a028c0048001006600547698dc900be008200ac003006200cc2b9851100d600542ad805a8003000401b81331da600bc766403980d60294051800900be1eb2017c0030a2215ca000c01707660294000859d21d200bc03d915f01d248ec0b89356805f005c874806b014a028c1d980091da63724076805f210e00bc0a940018096005c411920d00d602940518009000201ec8af807d23fa020c01c805b21c2020400a4039814a01ac05180090072050c2fc81408107000c2b94081a3fa00e40bb805b0a2a016203ec07b22be0294051800921b6127428990870072402203dc0a50146005c09180a88003483403580a5014600247698dc921b6127484385f901160004046405ba00e00dc804403fadaa010a00bc003014a012c01f80a30b42028400b805b02ce13946e48065807a15ca02dc0a5009600fc2d080a1002e5a8c6e48053807a127200bc03f014a063c976800900b6552c05080b303ea004c00b8ed3024e1a340324017ad46498400b805280cb02942dd800900ea06541b389e8809f02946e4801f009d00fe025803e808b4cfc25c403f807e001404d80a5001202ac02280ad270e16e4a2d8687217601940068393023d01b6023808f00d24e1a026c5731e9500fe0338003005a00fc021804d045605a42fc80090282218401a404d80ce029402680a3153501360518043020e29ea01fc06700060294051803f0012025c05280a3009a0244049807b024e04b476985730bf2050405d8034809b025c05285bb00120ec40408075018e01f4093804d010617e40364081812e02942dd807f825a013201fc097014a16ec004807f007e02040428127009a3b4c00e80bc805b15cc0168ed2819b0ec4a0e4013814a00240518012818f00242b981ab1da5014e05c8166804b049c04640018c4a00942b78133000100b60298042802300b4008406d805a0bea000c06d000100960128000813300b404c40c5805a0ae2060c02d070902fe016937a817b00b40a640bb805a1de205cd4df000102deb258000816b46f400040b3805a095a058c02d047d02b63b18000815300b498c40a5894e0002051c5d5000102862e88000813f1c34000409d8e16000204dc7090001025e01680ee812b00b457e4093805a351a048c02d1a75022e0168252810b00b45214081805a291a03fc02d148101f60168c0480f700b460040798e520002013c027165901de01389e480df009c5624067a9ea0002031c00124121a6c064806192be12e202fd34921b60004392838680b70444a7f4053824e471a027c0010b761ca40368741006e4572021c0010d420024000869f000200b40ca804300ea26fc71583b12dc23c7c71a8a9304f62f442018ecd093a01ec1ad404380ea2d1c013812f009605ac7154035800200b4a7a8606804f009c025803a804f009c0148194804f00b400080ef04521884004802729be00b400482530085009e016803501de08a4000802d009e050431082530dca049c4268e971d3639b41ac82db00e2009c1f6857300ce2a9a027c001005a1b943108403024e3a5c2568ed2806b002401680010e1603bc0018dff186a537caf48a77073a00d48674043828221847364013805a57a4009402d80020ffc021802d0012013c0ae4051854e421a027c001074e16240168009028201c4737404d87621e22025c69f0001012685990b480871624000402383325ada010cf110266421a00fc5730bf2204200ec5f90ae5006e0c08074803309ec50540138012094c01181412091004607780b501c1001634d800080071a84000c013017200140608019000200140694001802200b41cc80010092025c0018275073e1f4441282970cbe006a00cc305002700140094001800a004c002800080270064060400180020302002c03d000a011c0148013015202ec056835b0aaa007408e9103005a08a404a401d805a011c00980a9017600a41ad8555000a02b40088009003a0a941f1887300a63a8a00ec013000a02540498011004200a402d8e6300de02cc04040138032001600880090052001432486950f1a0a5c021938f01560114950908f13764c241cb40058036001405d80a10012037c778802d01290016014802d0012012400e801b2afa09d4009853f06a2007c00282df1cdd))) (q (ReplayFast.packedGroup 5 0x27bc877834f0029004600680070002000c002800b0022012c01d800b002e18841b38012802f002c025803b017202641b38013024e17e400ac04b01720062008c04b0172005404b8029032a049c1d58017045600444ff90ef003312742b980592465005e74e801f1dcd00561d8865d10722074ac083b10cba20e440e80cd10761f5400b837f0029005e1d8804b017227cc1cd801921de1274770400d8172002c0068087021a004c1d8801500863abc2fb89f2802b197441d87d5017200a47958fe706b6280c4f480891519004e02580b900522a22007c0b900522a3a006c0030172003453b802900550036025803b1e56012c01d80070002000c05c8029032a00ac4fd812700ee43bc24e857307c1002e00680030c4202e4606804b000a004c04c800f0015004e31080b9181a012c083806f186a003e2fc8127093a15cc01180b4801b00a403a400b8096000c628400185be0002003c2db0001001603c80018096014c05280a3000200a40238017000e0494009800b009e37241108573083a0014b4a857b01f62104006800f08720f3c25a400f8002011c00b809f014a02b49f4859d0b261a0416383d704d61b7402b8391071a0c9c0be400d8002005c00680b707a500360008029002e084c0a380470026002c6e480050af603ec0278221000e049400480a703ea01c2005c0a50002005c04f86870b2a1664005800f23b202b423e80a70019004e00380a5000200a4023801700e601b47698013267e0b442d0800b07a611f414a80f5002a0d3a009c2dd05c2004c1688eaa80270294000802900da3b4c00982a71d9d004e0528001005201b476980470026462c8ed81cb0049001e05280010052005c004800700da3b4c00d801d29fe0b44109401d80a2421200dc0a50012018c7374007800200a402380071e22421409880651da5001e004895f0016012c003400b80020294022867f0b324e1a003c0010052011c01e804c800b186c29b93868003019c002800b05ba000405280a30012006c78888610002005c00d8f110006029405183b3003a16842cc945b1e423e1c7c0805d021608240ab852725f2008459b80c1083a14947b88f3d000e3e22010c001002e029400580a3003602fc00e809f0b2a099c0108f7d07663c442d08f21021616647c3820902ae1ddc401945b1f02030c769402188ea01549d884451ef50076005802100060072010cdc90bf2062200dc0a50146005c0058001076600240a094910396058c0898f2125fe3cba00ac009003615cc0638ed3025a0122005c0011cb202940518009002e0b4410994ff009639bc005849d0bf20082005c0a50146005c1688eab0012) (q (ReplayFast.packedGroup 2 0x274025800b000a004c04b809307621d742fc80948027004c795807f004e43bc5dc40139bda391401496f51c4d0016005800f00220034001804b000a37b46df812d18ee1d3a002c00500961274006800300223574770400f8022003400380010006001402580b9001629dc54b800f07623c9c310875d140e) (ReplayFast.packedGroup 0 0x4800f0022003400380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38867 : (runProg 6 (evenMask 217) (s38867,get4 s38867 0) p38867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h94 h100 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s38867 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z6984,(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R Z4776 u45 45),(R Z7743 u28 28),(R u7 Z716 7)⟩,⟨Z1439,Z5346,Z1439,Z1439⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R Z5788 u63 63) u106 106),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3996 u29 29),Z7123,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z4879 u45 45) u53 53),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5481 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),(R u61 Z6207 61),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4303,Z7274,(R u71 Z367 71)⟩,⟨Z1074,(R Z4990 u63 63),Z1074,Z1074⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5588 u100 100) u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6725,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z573,(R (R Z4559 u45 45) u106 106),(R Z7502 u28 28),Z573⟩,⟨Z1228,(R Z5228 u29 29),Z1228,Z1228⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5690 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3437,(R Z6842 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,Z7038,(R u65 Z27 65)⟩,⟨Z758,Z4797,Z7777,Z758⟩,⟨(R (R Z1579 u29 29) u63 63),Z5366,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2454,(R (R Z5836 u45 45) u63 63),Z2454,Z2454⟩⟩,⟨⟨Z290,Z4039,Z7152,Z290⟩,⟨Z910,(R (R Z4900 u53 53) u63 63),Z910,Z910⟩,⟨(R Z1761 u100 100),(R (R Z5520 u29 29) u63 63),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R u61 Z6367 61),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4379 u29 29),(R Z7333 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5010,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),(R Z5610 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6754 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z591,(R Z4642 u45 45),Z7558,Z591⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5257 u63 63) u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2224 107),(R (R Z5713 u53 53) u106 106),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3489,Z6864,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7065,(R u1 Z45 1)⟩,⟨Z796,Z4831,Z7829,Z796⟩,⟨Z1598,(R Z5394 u45 45),Z1598,Z1598⟩,⟨(R u110 Z2495 110),(R (R Z5859 u53 53) u63 63),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u71 Z318 71),Z4095,Z7197,(R u71 Z318 71)⟩,⟨(R u84 Z997 84),(R Z4940 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1823,(R Z5540 u29 29),Z1823,Z1823⟩,⟨Z2854,(R u61 Z6499 61),Z2854,Z2854⟩⟩,⟨⟨(R Z489 u106 106),(R Z4431 u106 106),Z7402,(R Z489 u106 106)⟩,⟨(R u71 Z1165 71),(R Z5038 u53 53),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z5636,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z6786,Z3321,Z3321⟩⟩,⟨⟨Z646,(R Z4679 u53 53),Z7623,Z646⟩,⟨Z1370,(R Z5286 u45 45),Z1370,Z1370⟩,⟨Z2255,Z5741,Z2255,Z2255⟩,⟨Z3545,Z6896,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z7092,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R Z4851 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,(R (R Z5419 u29 29) u100 100),Z1649,Z1649⟩,⟨(R (R (R Z2584 u49 49) u52 52) u58 58),(R u61 Z6031 61),(R (R (R Z2584 u49 49) u52 52) u58 58),(R (R (R Z2584 u49 49) u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z4227,Z7241,(R u7 Z335 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4969 u29 29) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1911,(R (R Z5568 u29 29) u53 53),Z1911,Z1911⟩,⟨Z2876,(R u61 Z6615 61),Z2876,Z2876⟩⟩,⟨⟨Z531,(R Z4490 u100 100),(R Z7448 u28 28),Z531⟩,⟨(R Z1207 u20 20),(R Z5194 u29 29),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2053,(R (R Z5662 u63 63) u100 100),Z2053,Z2053⟩,⟨Z3373,Z6812,Z3373,Z3373⟩⟩,⟨⟨Z679,(R Z4737 u29 29),(R Z7693 u28 28),Z679⟩,⟨(R u84 Z1422 84),Z5321,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 Z2328 110),(R Z5768 u106 106),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3610,Z6935,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R Z6994 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z4782,(R Z7749 u28 28),(R u7 Z723 7)⟩,⟨Z1485,(R Z5351 u63 63),Z1485,Z1485⟩,⟨(R u107 Z2433 107),(R Z5821 u45 45),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4006,(R Z7131 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z894 84),Z4883,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,(R Z5490 u53 53),Z1712,Z1712⟩,⟨Z2652,(R u61 Z6247 61),Z2652,Z2652⟩⟩,⟨⟨Z386,(R Z4312 u63 63),Z7284,Z386⟩,⟨Z1079,(R Z4995 u100 100),Z1079,Z1079⟩,⟨Z1954,(R (R Z5594 u53 53) u100 100),Z1954,Z1954⟩,⟨(R u121 Z3045 121),Z6732,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z577,(R (R Z4575 u53 53) u106 106),Z7518,Z577⟩,⟨(R u121 Z1270 121),(R Z5233 u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R Z5696 u100 100),Z2151,Z2151⟩,⟨Z3445,(R Z6847 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7043 u28 28),(R u65 Z31 65)⟩,⟨Z774,(R (R Z4814 u29 29) u100 100),Z7798,Z774⟩,⟨Z1583,Z5371,Z1583,Z1583⟩,⟨(R (R Z2477 u46 46) u64 64),Z5841,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z295,Z4055,Z7157,Z295⟩,⟨Z935,(R Z4923 u29 29),Z935,Z935⟩,⟨Z1768,(R (R Z5525 u29 29) u100 100),Z1768,Z1768⟩,⟨Z2761,(R u61 Z6407 61),Z2761,Z2761⟩⟩,⟨⟨Z452,(R (R Z4392 u29 29) u45 45),(R Z7356 u28 28),Z452⟩,⟨Z1129,(R Z5015 u106 106),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z5614 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3117 116),Z6760,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z596,(R (R Z4647 u45 45) u63 63),(R Z7590 u28 28),Z596⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5264 u53 53),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u107 Z2230 107),(R Z5725 u45 45),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3500,Z6870,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z7072 u28 28),(R u65 Z65 65)⟩,⟨Z802,Z4836,Z802,Z802⟩,⟨Z1603,(R Z5399 u53 53),Z1603,Z1603⟩,⟨(R u121 Z2538 121),(R Z5864 u53 53),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4107 u53 53),Z7204,(R u71 Z322 71)⟩,⟨(R u84 Z1001 84),Z4945,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1831,(R (R Z5545 u29 29) u106 106),Z1831,Z1831⟩,⟨Z2860,(R u61 Z6519 61),Z2860,Z2860⟩⟩,⟨⟨Z493,(R Z4455 u53 53),Z7412,Z493⟩,⟨(R u71 Z1172 71),Z5042,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2031,Z5641,Z2031,Z2031⟩,⟨Z3328,Z6794,Z3328,Z3328⟩⟩,⟨⟨Z651,Z4687,Z7639,Z651⟩,⟨Z1378,(R (R Z5291 u45 45) u63 63),Z1378,Z1378⟩,⟨Z2259,(R Z5747 u53 53),Z2259,Z2259⟩,⟨Z3550,Z6906,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,Z7100,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),Z4856,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5425 u29 29),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2590 116),(R u61 Z6083 61),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4251 u63 63),(R Z7250 u28 28),(R u7 Z339 7)⟩,⟨(R Z1044 u29 29),(R (R Z4975 u29 29) u53 53),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1921,(R (R Z5573 u29 29) u53 53),Z1921,Z1921⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R u61 Z6679 61),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z546,(R Z4507 u100 100),Z7454,Z546⟩,⟨(R u84 Z1213 84),Z5201,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2064,(R (R (R Z5668 u53 53) u100 100) u106 106),Z2064,Z2064⟩,⟨Z3384,(R Z6819 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u110 Z685 110),Z4744,Z7708,(R u110 Z685 110)⟩,⟨Z1426,(R (R Z5330 u29 29) u106 106),Z1426,Z1426⟩,⟨Z2336,(R (R Z5773 u63 63) u106 106),Z2336,Z2336⟩,⟨Z3616,Z6940,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7000 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z739 71),(R Z4787 u100 100),(R Z7754 u28 28),(R u71 Z739 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5356 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2438 107),(R Z5826 u45 45),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z247,(R Z4018 u45 45),Z7138,Z247⟩,⟨(R u84 Z902 84),Z4887,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,(R (R Z5509 u29 29) u100 100),Z1724,Z1724⟩,⟨(R u116 Z2693 116),(R u61 Z6291 61),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4353 u53 53),(R Z7297 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5000 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u110 Z1961 110),(R Z5598 u106 106),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z582,(R (R Z4586 u63 63) u106 106),(R Z7527 u28 28),Z582⟩,⟨(R u121 Z1277 121),(R Z5243 u53 53),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5704 u53 53) u63 63) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3454,Z6852,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,Z7049,(R u1 Z36 1)⟩,⟨Z783,(R Z4819 u29 29),Z7805,Z783⟩,⟨Z1588,(R Z5376 u106 106),Z1588,Z1588⟩,⟨(R u110 Z2481 110),(R Z5847 u53 53),(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4068 u29 29),Z7166,(R u7 Z302 7)⟩,⟨Z943,(R Z4929 u45 45),Z943,Z943⟩,⟨(R Z1791 u43 43),(R (R Z5530 u29 29) u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),(R u61 Z6447 61),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z462,(R (R Z4407 u29 29) u53 53),Z7370,Z462⟩,⟨(R u7 Z1139 7),(R (R Z5020 u63 63) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5626 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3257,Z6771,Z3257,Z3257⟩⟩,⟨⟨(R Z620 u29 29),(R Z4659 u53 53),Z7605,(R Z620 u29 29)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5269 u45 45) u106 106),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u107 Z2237 107),(R Z5730 u45 45),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3517,Z6880,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7078,(R u65 Z69 65)⟩,⟨Z806,(R (R Z4841 u45 45) u100 100),Z806,Z806⟩,⟨Z1614,Z5405,Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z5872 u63 63),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4191,(R Z7217 u28 28),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4950,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1844 u52 52),(R (R (R Z5550 u29 29) u63 63) u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2865,(R u61 (R Z6547 u28 28) 61),Z2865,Z2865⟩⟩,⟨⟨(R Z515 u43 43),(R Z4472 u100 100),Z7418,(R Z515 u43 43)⟩,⟨Z1182,(R Z5046 u63 63),Z1182,Z1182⟩,⟨Z2041,Z5650,Z2041,Z2041⟩,⟨Z3339,Z6801,Z3339,Z3339⟩⟩,⟨⟨Z657,(R Z4711 u53 53),(R Z7648 u28 28),Z657⟩,⟨Z1386,(R Z5297 u63 63),Z1386,Z1386⟩,⟨(R u107 Z2274 107),(R Z5751 u63 63),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3568,Z6912,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3947,Z7106,(R Z162 u20 20)⟩,⟨(R u65 Z856 65),(R Z4861 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z5436,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R u61 Z6139 61),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z343 7),Z4263,Z7258,(R u7 Z343 7)⟩,⟨Z1054,(R Z4979 u100 100),Z1054,Z1054⟩,⟨Z1925,(R Z5579 u29 29),Z1925,Z1925⟩,⟨(R u116 Z2910 116),Z6716,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z551,(R Z4523 u45 45),Z7465,Z551⟩,⟨(R u84 Z1220 84),(R Z5207 u63 63),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2076,(R (R Z5680 u45 45) u100 100),Z2076,Z2076⟩,⟨Z3390,(R Z6829 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u110 Z693 110),Z4749,Z7715,(R u110 Z693 110)⟩,⟨(R u84 Z1431 84),(R (R Z5336 u29 29) u53 53),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z5778 u63 63) u106 106),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3620,(R Z6949 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7017,(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z4792,(R Z7763 u28 28),(R u71 Z746 71)⟩,⟨Z1558,(R Z5361 u100 100),Z1558,Z1558⟩,⟨Z2443,(R (R Z5832 u45 45) u53 53),Z2443,Z2443⟩⟩,⟨⟨Z270,Z4026,Z7147,Z270⟩,⟨(R u84 Z906 84),Z4892,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,(R Z5514 u29 29),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2699 84) 116),(R u61 Z6323 61),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4371 u29 29),Z7303,(R u65 Z424 65)⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨(R Z1973 u118 118),(R Z5604 u53 53),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6743,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z587,(R Z4627 u45 45),Z7547,Z587⟩,⟨Z1288,(R (R Z5250 u45 45) u100 100),Z1288,Z1288⟩,⟨(R u107 Z2220 107),(R (R Z5709 u45 45) u106 106),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3470,Z6859,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,Z7061,(R u1 Z40 1)⟩,⟨Z790,(R (R Z4825 u29 29) u63 63),Z7814,Z790⟩,⟨Z1592,(R (R Z5381 u63 63) u106 106),Z1592,Z1592⟩,⟨Z2487,(R Z5852 u63 63),Z2487,Z2487⟩⟩,⟨⟨(R u7 Z314 7),(R Z4082 u106 106),Z7183,(R u7 Z314 7)⟩,⟨(R u84 Z948 84),Z4935,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1814 u100 100),(R Z5535 u29 29),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2848 u53 53),(R u61 Z6475 61),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z480,(R (R Z4417 u29 29) u63 63),Z7379,Z480⟩,⟨(R u7 Z1148 7),(R Z5033 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R Z5631 u45 45) u63 63),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6779,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z631,Z4667,Z7612,Z631⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5274 u106 106),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2241 107),Z5736,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3528,Z6890,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z7084,Z88⟩,⟨Z810,(R Z4846 u100 100),Z810,Z810⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5414 u53 53) u63 63),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2556,(R u61 (R Z5991 u28 28) 61),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z331 71),Z4212,Z7223,(R u71 Z331 71)⟩,⟨(R u84 Z1010 84),(R Z4962 u53 53),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R (R Z5563 u29 29) u45 45),Z1902,Z1902⟩,⟨Z2872,(R u61 (R Z6567 u28 28) 61),Z2872,Z2872⟩⟩,⟨⟨Z522,(R (R Z4482 u45 45) u100 100),Z7439,Z522⟩,⟨Z1197,(R (R Z5053 u53 53) u63 63),Z1197,Z1197⟩,⟨Z2048,(R Z5656 u100 100),Z2048,Z2048⟩,⟨Z3355,(R Z6808 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4722,Z7669,(R (R Z675 u30 30) u46 46)⟩,⟨Z1391,(R (R Z5309 u53 53) u63 63),Z1391,Z1391⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R (R Z5764 u45 45) u53 53) u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3575,Z6925,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3985,Z7113,(R u84 Z181 84)⟩,⟨Z873,(R Z4866 u106 106),Z873,Z873⟩,⟨(R u65 Z1694 65),(R (R Z5450 u53 53) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2640 116),(R u61 Z6179 61),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4275 u106 106),Z7268,(R u71 Z363 71)⟩,⟨Z1067,Z4985,Z1067,Z1067⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5584 u29 29),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6720,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z561,(R Z4539 u53 53),Z7474,Z561⟩,⟨Z1224,(R Z5218 u53 53),Z1224,Z1224⟩,⟨Z2080,(R (R Z5685 u45 45) u100 100),Z2080,Z2080⟩,⟨Z3425,Z6835,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z4771,(R Z7736 u28 28),(R u7 Z707 7)⟩,⟨(R u84 Z1435 84),Z5341,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z5784 u53 53) u106 106),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3647,Z6966,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z6985,(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4777,(R Z7744 u28 28),(R u7 Z719 7)⟩,⟨(R u84 Z1440 84),(R Z5348 u53 53),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2428 107),(R Z5817 u45 45),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3998,Z7124,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z888 u20 20),(R Z4880 u45 45),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1703 65),(R (R Z5484 u45 45) u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),(R u61 Z6215 61),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4304,Z7275,(R u71 Z368 71)⟩,⟨Z1075,(R Z4991 u100 100),Z1075,Z1075⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5590 u45 45) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6726,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z574,(R Z4562 u106 106),Z7505,Z574⟩,⟨Z1232,(R Z5229 u29 29),Z1232,Z1232⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5691 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3439,(R Z6843 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z7039,(R u65 Z28 65)⟩,⟨Z761,(R Z4798 u63 63),Z7778,Z761⟩,⟨Z1580,Z5367,Z1580,Z1580⟩,⟨Z2461,(R (R Z5837 u45 45) u63 63),Z2461,Z2461⟩⟩,⟨⟨Z292,Z4042,Z7153,Z292⟩,⟨Z915,(R Z4902 u63 63),Z915,Z915⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5521 u29 29) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R u61 Z6383 61),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z436,(R (R Z4383 u29 29) u106 106),(R Z7343 u28 28),Z436⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5011 u63 63),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),(R Z5611 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6756,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z593,(R Z4643 u45 45),Z7561,Z593⟩,⟨Z1317,(R Z5258 u106 106),Z1317,Z1317⟩,⟨(R u107 Z2225 107),(R Z5714 u106 106),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3491,Z6865,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z7068,(R u65 Z62 65)⟩,⟨Z798,Z4832,Z7837,Z798⟩,⟨Z1600,(R Z5395 u45 45),Z1600,Z1600⟩,⟨Z2498,Z5860,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z319 71),Z4097,Z7198,(R u71 Z319 71)⟩,⟨(R u84 Z998 84),Z4941,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,(R (R Z5541 u29 29) u63 63),Z1825,Z1825⟩,⟨Z2855,(R u61 Z6507 61),Z2855,Z2855⟩⟩,⟨⟨(R Z490 u106 106),(R Z4439 u45 45),Z7403,(R Z490 u106 106)⟩,⟨(R u71 Z1167 71),Z5039,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z5637 u63 63),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,Z6787,Z3322,Z3322⟩⟩,⟨⟨Z647,Z4682,Z7627,Z647⟩,⟨Z1373,(R (R Z5288 u45 45) u53 53),Z1373,Z1373⟩,⟨Z2256,(R Z5743 u53 53),Z2256,Z2256⟩,⟨Z3546,Z6897,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,Z7096,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),Z4852,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1653 u94 94),(R Z5420 u29 29),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R u61 Z6043 61),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z4231,Z7243,(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4971 u29 29) u45 45),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1914,(R Z5569 u29 29),Z1914,Z1914⟩,⟨Z2877,(R u61 Z6635 61),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z535 107),(R Z4492 u100 100),(R Z7449 u28 28),(R u107 Z535 107)⟩,⟨(R u84 Z1209 84),Z5197,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2054,(R (R (R Z5664 u45 45) u100 100) u106 106),Z2054,Z2054⟩,⟨Z3375,Z6813,Z3375,Z3375⟩⟩,⟨⟨Z680,Z4738,Z7698,Z680⟩,⟨Z1423,(R Z5327 u29 29),Z1423,Z1423⟩,⟨(R u110 Z2330 110),(R (R Z5770 u53 53) u106 106),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3611,(R Z6936 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R Z6995 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z725 7),(R Z4783 u63 63),(R Z7750 u28 28),(R u7 Z725 7)⟩,⟨Z1487,(R Z5352 u100 100),Z1487,Z1487⟩,⟨(R u107 Z2434 107),(R (R Z5822 u45 45) u63 63),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4007,(R Z7132 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z897,Z4884,Z897,Z897⟩,⟨Z1718,(R Z5495 u53 53),Z1718,Z1718⟩,⟨Z2656,(R u61 Z6251 61),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z389 1),(R Z4322 u100 100),Z7287,(R u1 Z389 1)⟩,⟨Z1082,(R Z4996 u100 100),Z1082,Z1082⟩,⟨(R u110 Z1955 110),(R Z5595 u100 100),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6733,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z578,(R Z4578 u106 106),(R Z7523 u28 28),Z578⟩,⟨(R u121 Z1271 121),(R (R Z5234 u29 29) u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R Z5697 u63 63) u100 100),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3446,Z6848,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7045,(R u65 Z32 65)⟩,⟨Z777,(R Z4815 u29 29),Z7799,Z777⟩,⟨Z1584,(R Z5372 u63 63),Z1584,Z1584⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5842 u63 63),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z296,Z4059,Z7160,Z296⟩,⟨(R Z938 u20 20),(R Z4925 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,(R (R Z5526 u29 29) u100 100),Z1771,Z1771⟩,⟨(R (R Z2766 u118 118) u125 125),(R u61 (R Z6411 u28 28) 61),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z453,(R Z4396 u29 29),(R Z7357 u28 28),Z453⟩,⟨(R u7 Z1132 7),(R (R Z5017 u53 53) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5615 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6764,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z597,(R (R Z4648 u45 45) u63 63),(R Z7592 u28 28),Z597⟩,⟨(R (R Z1337 u94 94) u122 122),Z5265,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u107 Z2233 107),(R Z5726 u45 45),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3501,Z6874,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7074,(R u65 Z66 65)⟩,⟨Z803,(R Z4837 u63 63),Z803,Z803⟩,⟨Z1604,Z5400,Z1604,Z1604⟩,⟨(R u121 Z2541 121),(R Z5868 u63 63),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4111,Z7208,(R u71 Z324 71)⟩,⟨(R u84 Z1002 84),Z4946,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1833,(R (R (R Z5547 u29 29) u53 53) u106 106),Z1833,Z1833⟩,⟨Z2862,(R u61 Z6531 61),Z2862,Z2862⟩⟩,⟨⟨Z496,Z4462,(R Z7413 u28 28),Z496⟩,⟨(R u71 Z1174 71),(R Z5043 u53 53),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,Z5645,Z2035,Z2035⟩,⟨Z3333,Z6795,Z3333,Z3333⟩⟩,⟨⟨Z652,(R Z4691 u63 63),(R Z7645 u28 28),Z652⟩,⟨Z1379,Z5292,Z1379,Z1379⟩,⟨Z2260,(R Z5748 u53 53),Z2260,Z2260⟩,⟨Z3563,(R Z6907 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3923,Z7102,Z141⟩,⟨(R u65 Z851 65),Z4857,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5427 u29 29) u53 53),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2596,(R u61 Z6087 61),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z340 7),Z4254,(R Z7251 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z4976 u29 29),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1922,(R Z5574 u29 29),Z1922,Z1922⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R u61 Z6687 61),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z547,(R Z4508 u100 100),Z7461,Z547⟩,⟨(R u84 Z1215 84),Z5202,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2070,(R (R Z5669 u100 100) u106 106),Z2070,Z2070⟩,⟨Z3385,Z6821,Z3385,Z3385⟩⟩,⟨⟨(R u110 Z687 110),Z4745,Z7709,(R u110 Z687 110)⟩,⟨(R u84 Z1428 84),(R (R Z5332 u29 29) u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,(R (R Z5775 u53 53) u106 106),Z2339,Z2339⟩,⟨Z3617,Z6941,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7009,(R u65 Z19 65)⟩,⟨(R u71 Z740 71),Z4788,(R Z7755 u28 28),(R u71 Z740 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5357 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2439 107),(R (R Z5827 u45 45) u63 63),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨Z267,(R Z4019 u45 45),Z7140,Z267⟩,⟨(R u84 Z903 84),(R Z4888 u63 63),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1726,(R Z5510 u29 29),Z1726,Z1726⟩,⟨(R u116 Z2694 116),(R u61 Z6299 61),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4355 u53 53),Z7299,(R u65 Z418 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5001 u63 63) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R Z5600 u45 45),Z1963,Z1963⟩,⟨(R u121 Z3057 121),Z6740,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z583,(R (R Z4587 u63 63) u106 106),Z7532,Z583⟩,⟨(R u121 Z1279 121),Z5244,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2216 107),(R Z5705 u100 100),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3455,Z6856,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,Z7050,(R u1 Z37 1)⟩,⟨Z784,(R Z4820 u29 29),Z7808,Z784⟩,⟨Z1589,(R (R Z5378 u53 53) u106 106),Z1589,Z1589⟩,⟨(R u110 Z2482 110),(R Z5848 u53 53),(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u7 Z306 7),Z4071,Z7167,(R u7 Z306 7)⟩,⟨(R u84 Z944 84),Z4930,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u107 Z1802 107),(R (R (R Z5531 u29 29) u63 63) u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2771 u125 125),(R u61 Z6451 61),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z469,(R Z4411 u29 29),Z7373,Z469⟩,⟨(R u7 Z1141 7),(R Z5029 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R (R Z5628 u45 45) u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6772,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z621 u45 45),Z4662,Z7607,(R Z621 u45 45)⟩,⟨Z1341,(R Z5270 u106 106),Z1341,Z1341⟩,⟨(R u107 Z2238 107),(R (R Z5731 u45 45) u63 63),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3519,Z6884,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7079,(R u65 Z70 65)⟩,⟨Z807,(R Z4842 u100 100),Z807,Z807⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5406,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R u61 Z5959 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4199 u29 29),Z7219,(R u71 Z328 71)⟩,⟨(R u84 Z1007 84),(R Z4951 u63 63),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R (R Z5559 u29 29) u45 45),Z1871,Z1871⟩,⟨Z2866,(R u61 (R Z6551 u28 28) 61),Z2866,Z2866⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4474 u100 100) u106 106),Z7419,(R Z517 u43 43)⟩,⟨Z1184,Z5049,Z1184,Z1184⟩,⟨Z2042,(R Z5652 u63 63),Z2042,Z2042⟩,⟨Z3351,Z6802,Z3351,Z3351⟩⟩,⟨⟨Z663,(R Z4714 u53 53),(R Z7651 u28 28),Z663⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨(R u107 Z2275 107),(R Z5752 u63 63),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3569,Z6913,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z163,Z3974,Z7107,Z163⟩,⟨Z859,(R Z4862 u106 106),Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5439 u53 53),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R u61 Z6143 61),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z4271,Z7265,(R u7 Z344 7)⟩,⟨Z1056,Z4980,Z1056,Z1056⟩,⟨Z1928,(R (R Z5581 u29 29) u53 53),Z1928,Z1928⟩,⟨(R u116 Z2911 116),Z6717,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z553,Z4531,Z7469,Z553⟩,⟨(R u84 Z1221 84),Z5209,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2077 u100 100),(R (R Z5681 u45 45) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3412,Z6831,Z3412,Z3412⟩⟩,⟨⟨(R u110 Z696 110),(R Z4750 u63 63),Z7723,(R u110 Z696 110)⟩,⟨Z1432,(R Z5337 u29 29),Z1432,Z1432⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5781 u106 106),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3642,Z6955,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,Z7018,(R u65 Z23 65)⟩,⟨(R u71 Z748 71),Z4793,(R Z7765 u28 28),(R u71 Z748 71)⟩,⟨Z1559,(R (R Z5362 u63 63) u100 100),Z1559,Z1559⟩,⟨(R u107 Z2444 107),(R (R Z5833 u45 45) u53 53),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z285,Z4027,Z7148,Z285⟩,⟨Z907,(R Z4893 u63 63),Z907,Z907⟩,⟨Z1757,(R Z5515 u29 29),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2701 84) 116),(R u61 Z6331 61),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4373 u29 29) u100 100),Z7304,(R u65 Z427 65)⟩,⟨Z1108,Z5006,Z1108,Z1108⟩,⟨Z1977,Z5605,Z1977,Z1977⟩,⟨Z3071,Z6744,Z3071,Z3071⟩⟩,⟨⟨Z588,(R (R Z4635 u45 45) u53 53),Z7548,Z588⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5251 u100 100),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2221 107),(R Z5710 u106 106),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3471,Z6860,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,Z7062,(R u1 Z41 1)⟩,⟨Z791,Z4827,Z7823,Z791⟩,⟨Z1594,(R Z5390 u45 45),Z1594,Z1594⟩,⟨Z2489,Z5855,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z315 7),(R Z4083 u106 106),(R Z7192 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z950 84),(R Z4936 u63 63),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,(R Z5536 u29 29),Z1819,Z1819⟩,⟨(R Z2850 u63 63),(R u61 Z6479 61),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z483,(R (R Z4419 u29 29) u63 63),Z7398,Z483⟩,⟨(R u7 Z1149 7),(R Z5034 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5632,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3263 u125 125),Z6780,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z635,(R Z4670 u63 63),Z7613,Z635⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5275 u106 106),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2242,(R Z5737 u63 63),Z2242,Z2242⟩,⟨Z3530,(R Z6891 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,Z7088,(R u7 (R u1 Z89 1) 7)⟩,⟨Z811,(R Z4847 u100 100),Z811,Z811⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5415,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R u61 Z6003 61),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z332 71),(R Z4213 u106 106),Z7227,(R u71 Z332 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4963,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1903,(R (R Z5564 u29 29) u45 45),Z1903,Z1903⟩,⟨Z2873,(R u61 Z6579 61),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4483 u45 45) u100 100),(R Z7444 u28 28),(R u107 Z523 107)⟩,⟨Z1198,Z5054,Z1198,Z1198⟩,⟨Z2049,(R (R Z5659 u53 53) u100 100),Z2049,Z2049⟩,⟨Z3357,Z6809,Z3357,Z3357⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4731 u63 63),(R Z7689 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1392,Z5310,Z1392,Z1392⟩,⟨(R u110 Z2323 110),(R (R Z5765 u45 45) u106 106),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3579,Z6928,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3988,(R Z7118 u28 28),(R u84 Z184 84)⟩,⟨Z882,(R (R Z4867 u63 63) u106 106),Z882,Z882⟩,⟨(R u65 Z1695 65),(R Z5460 u53 53),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),(R u61 Z6187 61),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4283 u45 45),Z7269,(R u71 Z364 71)⟩,⟨Z1070,(R Z4987 u53 53),Z1070,Z1070⟩,⟨(R Z1946 u46 46),(R (R Z5585 u29 29) u63 63),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2955 121),(R Z6721 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z564,Z4547,Z7479,Z564⟩,⟨(R u84 Z1225 84),(R Z5224 u29 29),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2081 u100 100),(R (R (R Z5686 u45 45) u63 63) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3427,(R Z6839 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z4772 u100 100),(R Z7737 u28 28),(R u7 Z710 7)⟩,⟨Z1436,(R Z5342 u106 106),Z1436,Z1436⟩,⟨(R u110 (R Z2396 u106 106) 110),(R (R (R Z5785 u53 53) u63 63) u106 106),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3649,(R Z6972 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z6988,(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R Z4780 u53 53),(R Z7747 u28 28),(R u7 Z720 7)⟩,⟨Z1443,Z5349,Z1443,Z1443⟩,⟨Z2430,(R (R Z5819 u45 45) u53 53),Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3999,(R Z7129 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),(R Z4881 u45 45),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),(R Z5485 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),(R u61 Z6231 61),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4306,Z7278,(R u71 Z369 71)⟩,⟨Z1076,(R (R Z4992 u100 100) u106 106),Z1076,Z1076⟩,⟨Z1951,(R Z5591 u100 100),Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z6727,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z575,(R Z4564 u106 106),Z7508,Z575⟩,⟨(R u121 Z1265 121),(R (R Z5231 u29 29) u53 53),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R (R Z5692 u63 63) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3441,(R Z6844 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7040,(R u65 Z29 65)⟩,⟨Z770,Z4800,Z7787,Z770⟩,⟨Z1581,(R Z5369 u53 53),Z1581,Z1581⟩,⟨Z2463,(R Z5839 u53 53),Z2463,Z2463⟩⟩,⟨⟨Z293,Z4044,Z7154,Z293⟩,⟨Z928,(R Z4903 u63 63),Z928,Z928⟩,⟨(R Z1763 u106 106),(R (R (R Z5522 u29 29) u100 100) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2757,(R u61 Z6387 61),Z2757,Z2757⟩⟩,⟨⟨Z440,(R (R Z4384 u29 29) u106 106),Z7346,Z440⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5013 u45 45) u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5612 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z3105 116),Z6757,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z594,(R (R Z4645 u45 45) u63 63),Z7581,Z594⟩,⟨Z1322,(R Z5260 u45 45),Z1322,Z1322⟩,⟨(R u107 Z2226 107),(R Z5715 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3495,Z6866,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,Z7069,(R u65 Z63 65)⟩,⟨Z800,(R Z4834 u53 53),Z7845,Z800⟩,⟨Z1601,(R (R Z5396 u45 45) u63 63),Z1601,Z1601⟩,⟨(R Z2505 u128 128),(R Z5861 u63 63),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4098,Z7199,(R u71 Z320 71)⟩,⟨(R u84 Z999 84),(R Z4942 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1827,(R (R (R Z5543 u29 29) u45 45) u106 106),Z1827,Z1827⟩,⟨Z2856,(R u61 Z6511 61),Z2856,Z2856⟩⟩,⟨⟨(R Z491 u106 106),Z4442,Z7404,(R Z491 u106 106)⟩,⟨(R u71 Z1169 71),Z5040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,(R Z5639 u53 53),Z2024,Z2024⟩,⟨Z3326,Z6788,Z3326,Z3326⟩⟩,⟨⟨Z649,Z4683,(R Z7633 u28 28),Z649⟩,⟨Z1374,(R Z5289 u45 45),Z1374,Z1374⟩,⟨Z2257,Z5745,Z2257,Z2257⟩,⟨Z3547,Z6903,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R Z7097 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),Z4853,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5421 u29 29) u106 106),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R u61 Z6059 61),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z4246,Z7244,(R u7 Z337 7)⟩,⟨(R u84 Z1017 84),(R Z4972 u29 29),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,(R Z5570 u29 29),Z1919,Z1919⟩,⟨Z2878,(R u61 Z6639 61),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z538 107),(R Z4494 u100 100),(R Z7450 u28 28),(R u107 Z538 107)⟩,⟨Z1210,(R Z5198 u106 106),Z1210,Z1210⟩,⟨Z2058,(R (R Z5665 u100 100) u106 106),Z2058,Z2058⟩,⟨Z3378,Z6814,Z3378,Z3378⟩⟩,⟨⟨(R u110 Z682 110),(R Z4741 u106 106),Z7705,(R u110 Z682 110)⟩,⟨Z1424,(R (R Z5328 u29 29) u100 100),Z1424,Z1424⟩,⟨Z2332,(R Z5771 u106 106),Z2332,Z2332⟩,⟨Z3613,Z6938,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R Z6996 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),(R Z4785 u29 29),(R Z7751 u28 28),(R u71 Z733 71)⟩,⟨Z1490,(R (R Z5353 u100 100) u106 106),Z1490,Z1490⟩,⟨Z2435,(R (R Z5824 u45 45) u53 53),Z2435,Z2435⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4010 u106 106),(R Z7133 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z899,(R Z4885 u53 53),Z899,Z899⟩,⟨Z1720,(R Z5503 u53 53),Z1720,Z1720⟩,⟨Z2658,(R u61 (R Z6255 u28 28) 61),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),(R Z4330 u106 106),Z7289,(R u1 Z392 1)⟩,⟨Z1088,(R (R Z4998 u53 53) u100 100),Z1088,Z1088⟩,⟨Z1957,(R Z5596 u100 100),Z1957,Z1957⟩,⟨(R u121 Z3048 121),Z6735,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z579,(R Z4579 u106 106),(R Z7524 u28 28),Z579⟩,⟨(R u121 Z1274 121),Z5236,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R Z5702 u53 53) u100 100),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3447,Z6849,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7046,(R u65 Z33 65)⟩,⟨Z779,(R (R Z4816 u29 29) u106 106),Z7800,Z779⟩,⟨Z1585,(R (R Z5374 u45 45) u106 106),Z1585,Z1585⟩,⟨(R Z2479 u64 64),Z5845,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z297,Z4062,Z7163,Z297⟩,⟨(R Z940 u20 20),Z4926,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1787 u43 43),(R (R (R Z5528 u29 29) u53 53) u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2767 u118 118) u125 125),(R u61 Z6431 61),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z456,(R Z4399 u29 29),(R Z7358 u28 28),Z456⟩,⟨(R u7 Z1135 7),(R Z5018 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R (R Z5616 u63 63) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3255,Z6766,Z3255,Z3255⟩⟩,⟨⟨Z598,Z4650,(R Z7593 u28 28),Z598⟩,⟨(R Z1338 u122 122),Z5266,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2235 107),(R (R Z5728 u45 45) u53 53),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3503,Z6875,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,Z7075,(R u65 Z67 65)⟩,⟨Z804,(R Z4838 u100 100),Z804,Z804⟩,⟨Z1605,Z5401,Z1605,Z1605⟩,⟨(R u121 Z2542 121),(R (R Z5870 u53 53) u63 63),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4115,Z7210,(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4948 u53 53),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1836,(R (R Z5548 u29 29) u106 106),Z1836,Z1836⟩,⟨Z2863,(R u61 (R Z6539 u28 28) 61),Z2863,Z2863⟩⟩,⟨⟨Z499,Z4463,Z7415,Z499⟩,⟨(R u71 Z1175 71),Z5044,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2036,(R Z5648 u53 53),Z2036,Z2036⟩,⟨Z3335,(R Z6796 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z653,Z4702,(R Z7646 u28 28),Z653⟩,⟨Z1381,(R Z5294 u53 53),Z1381,Z1381⟩,⟨Z2261,(R (R Z5749 u53 53) u63 63),Z2261,Z2261⟩,⟨Z3564,Z6909,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z156,(R Z3927 u100 100),Z7103,Z156⟩,⟨(R u65 Z853 65),(R Z4858 u63 63),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R Z5431 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2602 116),(R u61 Z6111 61),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4259 u29 29),(R Z7252 u28 28),(R u7 Z341 7)⟩,⟨Z1051,(R Z4977 u29 29),Z1051,Z1051⟩,⟨Z1923,(R Z5575 u29 29),Z1923,Z1923⟩,⟨(R (R Z2902 u54 54) u64 64),Z6713,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4510 u63 63) u100 100),Z7463,Z548⟩,⟨Z1217,Z5205,Z1217,Z1217⟩,⟨Z2071,(R (R Z5670 u100 100) u106 106),Z2071,Z2071⟩,⟨Z3386,Z6822,Z3386,Z3386⟩⟩,⟨⟨Z689,(R Z4747 u53 53),Z7713,Z689⟩,⟨(R u84 Z1429 84),(R Z5333 u29 29),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2347 u125 125),(R Z5776 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3618,Z6942,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7012,(R u65 Z20 65)⟩,⟨(R u71 Z742 71),(R Z4789 u106 106),(R Z7759 u28 28),(R u71 Z742 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5359 u53 53) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2440 107),(R Z5830 u45 45),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z268,Z4022,Z7145,Z268⟩,⟨(R u84 Z904 84),(R Z4890 u53 53),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,(R (R Z5511 u29 29) u106 106),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2696 84) 116),(R u61 Z6307 61),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4362,Z7300,(R u65 Z421 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5002 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u110 Z1965 110),Z5601,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6741,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z584,(R Z4622 u45 45),Z7542,Z584⟩,⟨(R u121 Z1280 121),Z5245,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2217 107),(R (R Z5706 u63 63) u100 100),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3456,Z6857,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R Z7058 u28 28),(R u1 Z38 1)⟩,⟨Z785,(R (R Z4822 u29 29) u53 53),Z7809,Z785⟩,⟨Z1590,(R Z5379 u106 106),Z1590,Z1590⟩,⟨(R u110 Z2484 110),(R (R Z5849 u53 53) u63 63),(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4075 u100 100),Z7180,(R u7 Z308 7)⟩,⟨(R u84 Z945 84),Z4931,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1805 107),(R (R Z5532 u29 29) u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2825,(R u61 (R Z6455 u28 28) 61),Z2825,Z2825⟩⟩,⟨⟨Z472,(R Z4415 u29 29),Z7377,Z472⟩,⟨(R u7 Z1143 7),(R Z5030 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z5629 u45 45),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6774,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4663,Z7608,(R (R Z625 u29 29) u45 45)⟩,⟨Z1358,(R Z5271 u106 106),Z1358,Z1358⟩,⟨(R u107 Z2239 107),Z5732,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3521,Z6886,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7082,(R u65 Z71 65)⟩,⟨Z808,(R Z4843 u100 100),Z808,Z808⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5407 u63 63),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R u61 Z5963 61),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,Z7220,(R u71 Z329 71)⟩,⟨(R u84 Z1008 84),(R Z4958 u45 45),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1893 u45 45),(R (R Z5560 u29 29) u45 45),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2868,(R u61 (R Z6555 u28 28) 61),Z2868,Z2868⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4476 u100 100) u106 106),(R Z7434 u28 28),(R Z518 u43 43)⟩,⟨Z1186,(R Z5051 u53 53),Z1186,Z1186⟩,⟨Z2044,(R (R Z5653 u100 100) u106 106),Z2044,Z2044⟩,⟨Z3352,Z6806,Z3352,Z3352⟩⟩,⟨⟨(R Z673 u30 30),(R Z4715 u53 53),Z7663,(R Z673 u30 30)⟩,⟨Z1389,Z5305,Z1389,Z1389⟩,⟨(R u107 Z2278 107),(R (R Z5761 u45 45) u106 106),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3570,(R Z6922 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3975,(R Z7108 u28 28),(R Z164 u20 20)⟩,⟨Z864,(R (R Z4864 u53 53) u106 106),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5440,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R u61 Z6151 61),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z361 71),Z4272,Z7266,(R u71 Z361 71)⟩,⟨Z1058,(R Z4981 u106 106),Z1058,Z1058⟩,⟨Z1931,(R (R Z5582 u29 29) u53 53),Z1931,Z1931⟩,⟨Z2914,Z6718,Z2914,Z2914⟩⟩,⟨⟨Z555,Z4532,Z7470,Z555⟩,⟨Z1222,(R Z5210 u100 100),Z1222,Z1222⟩,⟨(R Z2078 u100 100),(R (R (R Z5683 u45 45) u53 53) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3422,Z6832,Z3422,Z3422⟩⟩,⟨⟨(R Z699 u94 94),Z4768,Z7727,(R Z699 u94 94)⟩,⟨Z1433,(R Z5338 u29 29),Z1433,Z1433⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z5782 u63 63) u106 106),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3644,(R Z6961 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z7027,(R u65 Z25 65)⟩,⟨(R u71 Z749 71),(R Z4795 u53 53),Z7769,(R u71 Z749 71)⟩,⟨(R Z1574 u29 29),(R Z5363 u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2446 107),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z287,Z4030,Z7149,Z287⟩,⟨Z908,(R Z4898 u53 53),Z908,Z908⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5517 u29 29) u53 53),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R u61 Z6335 61),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4375 u29 29) u100 100),Z7313,(R u65 Z428 65)⟩,⟨Z1114,(R Z5008 u53 53),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5606,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z6747,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z589,(R Z4639 u45 45),Z7549,Z589⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5254 u53 53) u100 100),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2222 107),(R Z5711 u106 106),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3472,Z6862,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,Z7063,(R u1 Z43 1)⟩,⟨Z794,(R Z4828 u106 106),Z7824,Z794⟩,⟨Z1595,(R Z5391 u45 45),Z1595,Z1595⟩,⟨(R u110 Z2491 110),(R Z5857 u53 53),(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4090 u45 45),Z7194,(R u7 Z316 7)⟩,⟨(R u84 Z952 84),(R Z4938 u29 29),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1820,(R (R Z5538 u29 29) u53 53),Z1820,Z1820⟩,⟨Z2852,(R u61 Z6491 61),Z2852,Z2852⟩⟩,⟨⟨Z487,(R (R Z4420 u29 29) u63 63),Z7399,Z487⟩,⟨(R u71 Z1158 71),(R (R Z5035 u45 45) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z5634 u53 53),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R Z6783 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z641,(R Z4671 u63 63),Z7614,Z641⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5276 u63 63) u106 106),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2253,(R Z5739 u53 53),Z2253,Z2253⟩,⟨Z3531,Z6894,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,Z7090,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z4848 u63 63) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,(R Z5416 u63 63),Z1638,Z1638⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R u61 Z6011 61),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4215 u106 106),(R Z7228 u28 28),(R u71 Z333 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4967 u29 29) u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1905,(R (R (R Z5565 u29 29) u45 45) u63 63),Z1905,Z1905⟩,⟨Z2874,(R u61 Z6599 61),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4484 u45 45) u100 100),(R Z7445 u28 28),(R u107 Z526 107)⟩,⟨(R Z1203 u20 20),(R Z5055 u63 63),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2050,(R Z5660 u100 100),Z2050,Z2050⟩,⟨Z3359,Z6810,Z3359,Z3359⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4734,(R Z7690 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1393,(R Z5312 u63 63),Z1393,Z1393⟩,⟨(R u110 Z2325 110),(R (R Z5766 u45 45) u106 106),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3606,Z6932,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3990,Z7121,(R Z189 u100 100)⟩,⟨Z883,(R Z4876 u45 45),Z883,Z883⟩,⟨(R u65 Z1698 65),(R Z5467 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),(R u61 Z6191 61),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4288,Z7272,(R u71 Z365 71)⟩,⟨Z1072,Z4988,Z1072,Z1072⟩,⟨(R Z1947 u54 54),(R (R Z5586 u29 29) u63 63),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2956 121),Z6723,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4548,Z7483,(R Z569 u28 28)⟩,⟨(R u84 Z1226 84),(R (R Z5225 u29 29) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2082 u100 100),(R Z5687 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3428,(R Z6840 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),Z4773,(R Z7741 u28 28),(R u7 Z713 7)⟩,⟨(R u84 Z1437 84),(R Z5344 u45 45),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2401,(R Z5786 u106 106),Z2401,Z2401⟩,⟨Z3651,Z6978,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z6993 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z722 7),Z4781,(R Z7748 u28 28),(R u7 Z722 7)⟩,⟨Z1484,Z5350,Z1484,Z1484⟩,⟨(R u107 Z2432 107),(R Z5820 u45 45),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4002 u100 100),(R Z7130 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z4882 u45 45) u63 63),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,(R Z5486 u45 45),Z1706,Z1706⟩,⟨Z2651,(R u61 Z6239 61),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),(R Z4311 u63 63),Z7283,(R u71 Z370 71)⟩,⟨Z1077,(R (R Z4994 u45 45) u100 100),Z1077,Z1077⟩,⟨(R u110 Z1952 110),(R Z5592 u100 100),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6731,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z576,(R Z4567 u106 106),Z7515,Z576⟩,⟨(R u121 Z1268 121),(R Z5232 u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),(R (R Z5694 u53 53) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,(R Z6845 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,Z7042,(R u65 Z30 65)⟩,⟨Z771,(R Z4809 u53 53),Z7791,Z771⟩,⟨Z1582,Z5370,Z1582,Z1582⟩,⟨(R (R Z2475 u46 46) u64 64),Z5840,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z294,(R Z4046 u63 63),Z7155,Z294⟩,⟨Z932,Z4921,Z932,Z932⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R (R Z5524 u29 29) u45 45) u100 100),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2758,(R u61 Z6399 61),Z2758,Z2758⟩⟩,⟨⟨Z446,(R (R Z4391 u29 29) u45 45),(R Z7355 u28 28),Z446⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5014 u106 106),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5613 u53 53) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3106 116),Z6759,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z595,(R (R Z4646 u45 45) u63 63),(R Z7589 u28 28),Z595⟩,⟨Z1328,Z5261,Z1328,Z1328⟩,⟨(R u107 Z2228 107),(R (R Z5716 u63 63) u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3498,Z6869,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,Z7071,(R u65 Z64 65)⟩,⟨Z801,Z4835,Z801,Z801⟩,⟨Z1602,Z5397,Z1602,Z1602⟩,⟨(R u121 Z2535 121),(R Z5862 u63 63),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4099,Z7203,(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4944 u45 45),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1829,(R (R Z5544 u29 29) u106 106),Z1829,Z1829⟩,⟨Z2859,(R u61 Z6515 61),Z2859,Z2859⟩⟩,⟨⟨(R Z492 u106 106),Z4447,Z7406,(R Z492 u106 106)⟩,⟨(R u71 Z1171 71),(R Z5041 u63 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z5640,Z2030,Z2030⟩,⟨Z3327,Z6789,Z3327,Z3327⟩⟩,⟨⟨Z650,Z4686,Z7636,Z650⟩,⟨Z1377,(R Z5290 u45 45),Z1377,Z1377⟩,⟨Z2258,(R Z5746 u63 63),Z2258,Z2258⟩,⟨Z3548,Z6905,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,Z7099,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),(R Z4855 u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5424 u29 29),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2589 116),(R u61 (R Z6063 u28 28) 61),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4247,(R Z7249 u28 28),(R u7 Z338 7)⟩,⟨Z1023,(R Z4973 u29 29),Z1023,Z1023⟩,⟨Z1920,(R (R Z5571 u29 29) u63 63),Z1920,Z1920⟩,⟨Z2888,(R u61 Z6675 61),Z2888,Z2888⟩⟩,⟨⟨Z540,(R Z4502 u100 100),(R Z7452 u28 28),Z540⟩,⟨Z1212,(R Z5200 u45 45),Z1212,Z1212⟩,⟨Z2059,(R (R Z5666 u100 100) u106 106),Z2059,Z2059⟩,⟨Z3382,Z6818,Z3382,Z3382⟩⟩,⟨⟨Z683,(R Z4743 u45 45),Z7707,Z683⟩,⟨(R u84 Z1425 84),(R Z5329 u29 29),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2334,(R Z5772 u106 106),Z2334,Z2334⟩,⟨Z3615,Z6939,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R Z6997 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z4786,(R Z7753 u28 28),(R u71 Z736 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5355 u45 45) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2437,(R Z5825 u45 45),Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4011 u106 106),(R Z7136 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z901 84),Z4886,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,(R (R Z5505 u53 53) u63 63),Z1723,Z1723⟩,⟨Z2665,(R u61 Z6271 61),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z4342,Z7293,(R u1 Z398 1)⟩,⟨(R Z1097 u30 30),(R Z4999 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u110 Z1959 110),(R (R Z5597 u63 63) u100 100),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z3055 121),Z6737,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z581,(R Z4582 u106 106),(R Z7526 u28 28),Z581⟩,⟨(R u121 Z1276 121),(R Z5237 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R Z5703 u53 53) u100 100),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3452,Z6851,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7048,(R u65 Z34 65)⟩,⟨Z780,(R (R Z4818 u29 29) u45 45),Z7804,Z780⟩,⟨Z1586,(R Z5375 u106 106),Z1586,Z1586⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5846 u63 63),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z298,(R Z4067 u29 29),Z7164,Z298⟩,⟨(R Z942 u20 20),(R Z4927 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1790 u43 43),(R (R Z5529 u29 29) u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),(R u61 Z6435 61),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z459,(R (R Z4405 u29 29) u53 53),(R Z7361 u28 28),Z459⟩,⟨(R u7 Z1137 7),(R Z5019 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5625 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3256,(R Z6769 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z599,Z4654,Z7598,Z599⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5267 u63 63),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u107 Z2236 107),(R Z5729 u45 45),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3505,Z6877,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7077,(R u65 Z68 65)⟩,⟨Z805,(R (R Z4839 u100 100) u106 106),Z805,Z805⟩,⟨Z1606,(R Z5402 u63 63),Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R (R Z5871 u53 53) u63 63),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4119 u63 63),Z7211,(R u71 Z326 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4949,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1839 u52 52),(R (R Z5549 u29 29) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2864,(R u61 (R Z6543 u28 28) 61),Z2864,Z2864⟩⟩,⟨⟨Z514,(R Z4467 u63 63),Z7416,Z514⟩,⟨Z1177,Z5045,Z1177,Z1177⟩,⟨Z2038,(R (R Z5649 u53 53) u63 63),Z2038,Z2038⟩,⟨Z3337,Z6798,Z3337,Z3337⟩⟩,⟨⟨Z654,Z4704,(R Z7647 u28 28),Z654⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨Z2262,Z5750,Z2262,Z2262⟩,⟨Z3566,Z6910,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z159,Z3931,Z7104,Z159⟩,⟨(R u65 Z854 65),(R (R Z4860 u45 45) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z5432,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R u61 (R Z6131 u28 28) 61),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4260 u29 29),(R Z7253 u28 28),(R u7 Z342 7)⟩,⟨Z1053,(R (R Z4978 u29 29) u63 63),Z1053,Z1053⟩,⟨Z1924,(R (R Z5576 u29 29) u63 63),Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6715,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z550,(R Z4515 u106 106),Z7464,Z550⟩,⟨(R u84 Z1219 84),Z5206,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2072,(R (R (R Z5671 u63 63) u100 100) u106 106),Z2072,Z2072⟩,⟨Z3388,Z6824,Z3388,Z3388⟩⟩,⟨⟨(R u110 Z691 110),Z4748,Z7714,(R u110 Z691 110)⟩,⟨Z1430,(R Z5334 u29 29),Z1430,Z1430⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5777 u106 106),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3619,Z6943,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7013,(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R Z4791 u45 45),(R Z7760 u28 28),(R u71 Z745 71)⟩,⟨Z1553,(R Z5360 u100 100),Z1553,Z1553⟩,⟨Z2441,(R (R Z5831 u45 45) u63 63),Z2441,Z2441⟩⟩,⟨⟨Z269,Z4023,Z7146,Z269⟩,⟨(R u84 Z905 84),Z4891,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1732,(R (R Z5513 u29 29) u45 45),Z1732,Z1732⟩,⟨(R u116 Z2697 116),(R u61 (R Z6311 u28 28) 61),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4365 u63 63),Z7301,(R u65 Z422 65)⟩,⟨Z1103,(R Z5004 u45 45),Z1103,Z1103⟩,⟨(R u110 Z1968 110),Z5602,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z3059 121),Z6742,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z585,(R Z4623 u45 45),Z7543,Z585⟩,⟨Z1282,(R (R Z5248 u100 100) u106 106),Z1282,Z1282⟩,⟨(R u107 Z2219 107),(R (R Z5707 u63 63) u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3469,Z6858,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,Z7060,(R u1 Z39 1)⟩,⟨Z787,(R Z4824 u29 29),Z7812,Z787⟩,⟨Z1591,(R Z5380 u106 106),Z1591,Z1591⟩,⟨Z2485,Z5850,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z309 7),Z4079,Z7181,(R u7 Z309 7)⟩,⟨(R u84 Z947 84),(R Z4933 u53 53),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1808 107),(R (R Z5534 u29 29) u45 45),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2832,(R u61 Z6459 61),Z2832,Z2832⟩⟩,⟨⟨Z478,(R Z4416 u29 29),Z7378,Z478⟩,⟨(R u7 Z1146 7),(R (R Z5032 u45 45) u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R Z5630 u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6775,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z628,Z4666,Z7609,Z628⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z5273 u53 53) u106 106),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u107 Z2240 107),(R Z5734 u53 53),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3861,Z7083,Z87⟩,⟨Z809,(R (R Z4845 u53 53) u100 100),Z809,Z809⟩,⟨(R (R Z1630 u30 30) u64 64),Z5410,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R u61 Z5971 61),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4211,Z7222,(R u71 Z330 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4960,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1900,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1900,Z1900⟩,⟨Z2869,(R u61 (R Z6559 u28 28) 61),Z2869,Z2869⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4481 u45 45) u100 100),Z7436,(R Z519 u43 43)⟩,⟨Z1191,(R Z5052 u53 53),Z1191,Z1191⟩,⟨Z2047,(R (R Z5655 u45 45) u100 100),Z2047,Z2047⟩,⟨Z3353,Z6807,Z3353,Z3353⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4719 u53 53) u63 63),Z7668,(R Z674 u46 46)⟩,⟨Z1390,(R Z5308 u53 53),Z1390,Z1390⟩,⟨Z2287,(R (R Z5762 u45 45) u106 106),Z2287,Z2287⟩,⟨Z3572,Z6924,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3983,Z7111,(R u84 Z179 84)⟩,⟨Z871,(R Z4865 u106 106),Z871,Z871⟩,⟨(R u65 Z1692 65),(R (R Z5444 u100 100) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R u61 Z6155 61),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4273 u106 106),Z7267,(R u71 Z362 71)⟩,⟨Z1064,(R Z4983 u45 45),Z1064,Z1064⟩,⟨Z1937,(R (R (R Z5583 u29 29) u53 53) u63 63),Z1937,Z1937⟩,⟨(R u116 Z2923 116),Z6719,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z557,(R Z4537 u53 53),Z7471,Z557⟩,⟨Z1223,(R Z5212 u106 106),Z1223,Z1223⟩,⟨(R Z2079 u100 100),(R (R Z5684 u45 45) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3424,Z6834,Z3424,Z3424⟩⟩,⟨⟨Z705,(R Z4770 u29 29),(R Z7734 u28 28),Z705⟩,⟨(R u84 Z1434 84),(R Z5340 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z5783 u53 53) u106 106),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3645,Z6964,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,Z7031,(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z4796,Z7772,(R u71 Z751 71)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5365 u45 45),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2451,(R Z5835 u45 45),Z2451,Z2451⟩⟩,⟨⟨Z289,Z4038,Z7151,Z289⟩,⟨Z909,(R Z4899 u53 53),Z909,Z909⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5519 u29 29),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R u61 (R Z6363 u28 28) 61),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4376 u29 29) u100 100),Z7325,(R u65 Z430 65)⟩,⟨(R Z1123 u94 94),Z5009,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),(R (R Z5609 u45 45) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6749,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z590,(R Z4640 u45 45),Z7557,Z590⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5256 u100 100),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u107 Z2223 107),(R Z5712 u106 106),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3473,Z6863,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,Z7064,(R u1 Z44 1)⟩,⟨Z795,(R Z4830 u45 45),Z7827,Z795⟩,⟨Z1597,(R (R Z5393 u45 45) u53 53),Z1597,Z1597⟩,⟨(R u110 Z2493 110),(R Z5858 u53 53),(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4091 u45 45),Z7195,(R u7 Z317 7)⟩,⟨Z969,Z4939,Z969,Z969⟩,⟨Z1822,(R Z5539 u29 29),Z1822,Z1822⟩,⟨Z2853,(R u61 (R Z6495 u28 28) 61),Z2853,Z2853⟩⟩,⟨⟨(R Z488 u106 106),(R Z4422 u100 100),Z7400,(R Z488 u106 106)⟩,⟨(R u71 Z1163 71),Z5036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z5635,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z6785,Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z4672 u63 63),Z7615,Z644⟩,⟨Z1368,(R Z5285 u45 45),Z1368,Z1368⟩,⟨Z2254,Z5740,Z2254,Z2254⟩,⟨Z3533,Z6895,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,Z7091,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),(R Z4849 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,(R Z5417 u63 63),Z1640,Z1640⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 Z6015 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z334,(R Z4223 u45 45),Z7240,Z334⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4968 u29 29),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1909,(R Z5566 u29 29),Z1909,Z1909⟩,⟨Z2875,(R u61 Z6611 61),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z529 107),(R Z4486 u100 100),(R Z7446 u28 28),(R u107 Z529 107)⟩,⟨(R Z1205 u20 20),(R Z5056 u63 63),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,(R Z5661 u100 100),Z2052,Z2052⟩,⟨Z3372,Z6811,Z3372,Z3372⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4735,(R Z7692 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1421,(R Z5315 u100 100),Z1421,Z1421⟩,⟨(R u110 Z2326 110),(R (R (R Z5767 u45 45) u63 63) u106 106),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3609,Z6933,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z194,(R Z3995 u29 29),Z7122,Z194⟩,⟨(R Z885 u20 20),(R Z4877 u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R (R Z5469 u53 53) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),(R u61 (R Z6195 u28 28) 61),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4291,Z7273,(R u71 Z366 71)⟩,⟨Z1073,Z4989,Z1073,Z1073⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5587 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6724,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4558 u45 45) u106 106),Z7494,(R Z572 u28 28)⟩,⟨(R u84 Z1227 84),(R (R Z5227 u29 29) u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5689 u53 53) u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3430,(R Z6841 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R Z4774 u106 106),(R Z7742 u28 28),(R u7 Z714 7)⟩,⟨(R u84 Z1438 84),Z5345,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z5787 u63 63) u106 106),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3656,(R Z6982 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38867 ok38867)
