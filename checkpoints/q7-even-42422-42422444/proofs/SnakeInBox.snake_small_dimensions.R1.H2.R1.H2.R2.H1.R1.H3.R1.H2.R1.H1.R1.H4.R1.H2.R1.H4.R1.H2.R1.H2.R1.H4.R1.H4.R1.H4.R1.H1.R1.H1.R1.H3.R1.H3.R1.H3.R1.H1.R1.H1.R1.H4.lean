import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 83568521478168) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 117653516156986) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 6272586616372495335436) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13490004101) (lf 702645114081869848) (lf 13490004101) (lf 13490004101)) (node (lf 15503515811) (lf 8412580074508629049372) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 1035937872303718472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 130851816718356) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027071633) (lf 1116992772475125814) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 1026915279751970860) (lf 7449485359) (lf 7449485359)) (node (lf 132505178546321) (lf 1035953265466703956) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712122612) (lf 10738270240) (lf 16712122612) (lf 16712122612))) (node (node (lf 18143619768329) (lf 1117018060974129252) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 9150566944242804670516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 12751536190) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 864779649611399312) (lf 8412679151501408124952) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 55531042021381) (lf 1026940568519524410) (lf 55531042021381) (lf 55531042021381)) (node (lf 13282196222757368004680) (lf 7305676342096147333132) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217805837) (lf 1116976279532273688) (lf 42334217805837) (lf 42334217805837)) (node (lf 11812503688) (lf 1080949679992700956) (lf 11812503688) (lf 11812503688)) (node (lf 129207314768067) (lf 9150566955237920948296) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507191877809) (lf 90170020102166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 109960491597896) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 981902380672499858) (lf 8855464093750886432854) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3195139) (lf 7453340379872779288612) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 8412417942723020161048) (lf 1269787) (lf 1269787)) (node (lf 1107989974220062870) (lf 8043645207327418089526) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14967038159) (lf 7010501413119470108680) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 15972810856) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 6641602571436743295004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 105558754033728) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986469458493610) (lf 7453376395475658784780) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385031) (lf 94567328596012) (lf 385031) (lf 385031)) (node (lf 1053937981793255562) (lf 8855419025868775440412) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465227) (lf 981902372551442508) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7453376400973216923670) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190675) (lf 136348502523980) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 7379562419573154644020) (lf 16174686381) (lf 16174686381)) (node (lf 14430036119) (lf 9150639028225121796196) (lf 14430036119) (lf 14430036119)) (node (lf 3260681) (lf 8191237165519779430438) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 810731500911099928) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 1035927976699134006) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 7010555456314998652936) (lf 15504007363) (lf 15504007363)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 8633886960198017777692) (lf 12148121765) (lf 12148121765)) (node (lf 8486466157489772093574) (lf 8486466149786613104704) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61030076833871) (lf 7010483405318030360596) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 981883683873701940) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1080990361923141708) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 108861986488346) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 981902375571374166) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 1026919677798481972) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066955) (lf 7010393326728413020168) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 891806191687614506) (lf 3227925) (lf 3227925))) (node (node (lf 846764701413228684) (lf 1080947480969297944) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421857) (lf 8855473083357955145782) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074083391570215076) (lf 999873891047030792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)))) (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 10625612834976808763408) (lf 1035911484024651800) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161633475) (lf 128649974612026) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 6272613637970259607564) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7379382255801213173892) (lf 819738704125280280) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 900805692481929244) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 963880277192114248) (lf 14027399365) (lf 14027399365)) (node (lf 8855513644349823500462) (lf 7453376399873705295892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 119855827861562) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 1116987273641558060) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1053968763756265556) (lf 5839167571) (lf 5839167571)) (node (lf 16376496316) (lf 909815092638990368) (lf 16376496316) (lf 16376496316))) (node (node (lf 1261025489527685128) (lf 1080990363735162982) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 34638307581975) (lf 8634112153373526245428) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312102422429726) (lf 5903651732698609958920) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3195173) (lf 13154189380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8412697165899917639704) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943860034904068) (lf 1035953265466703930) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61030076604459) (lf 7010555458514021908492) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 900805696441352220) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58826892337187) (lf 1026906483659014172) (lf 58826892337187) (lf 58826892337187)) (node (lf 1053962173196812426) (lf 8634112164368642523208) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1085498367919390896) (lf 93468555034646) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220629) (lf 1080973870792310856) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 7379517383576880857140) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 9150639020528540401750) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293443) (lf 7231889380094826070054) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 9150287705672744402968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 8486403093894271664182) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1712289) (lf 7010510420318724866056) (lf 1712289) (lf 1712289)) (node (lf 3440941) (lf 936856481612562500) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3539307) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338053) (lf 7895981168451274506268) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768226848774) (lf 1035933474257207360) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726117) (lf 6124994653782087483412) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 94567328743468) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 8855464061865049227292) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1080981565829988428) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 936831192845123606) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 117653516222475) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174817457) (lf 8486367063997741006900) (lf 16174817457) (lf 16174817457)) (node (lf 1761481) (lf 134699302060040) (lf 1761481) (lf 1761481)) (node (lf 3195149) (lf 8191147095726255112234) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 8633886957998994522136) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732412989545260630046) (lf 8412679167994082541622) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8634112179769926238370) (lf 114358336749576) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359035))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 819740899725983772) (lf 15369412773) (lf 15369412773)) (node (lf 57729259987013) (lf 8855419045659984740416) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503516619794991923246) (lf 90169885884436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957257) (lf 100064618446902) (lf 5435957257) (lf 5435957257)) (node (lf 103915460010125) (lf 1053936877918699564) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434569) (lf 1117024657037197388) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130743) (lf 130852219371546) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1117010364661170262) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 1116991671688069172) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244874) (lf 5682263782215928414216) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227927) (lf 107763951239216) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 7896071238244798824472) (lf 2214846487) (lf 2214846487)) (node (lf 106115624304800) (lf 105558217064506) (lf 106115624304800) (lf 106115624304800)) (node (lf 61029942616103) (lf 7231790286609372577804) (lf 61029942616103) (lf 61029942616103)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 10805813401) (lf 963853888913047576) (lf 10805813401) (lf 10805813401)) (node (lf 55530505150531) (lf 119852807913530) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243913) (lf 7453205258689818394636) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 352267) (lf 83572212465688) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 8855337961075482624028) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 1053952271081701448) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856716849) (lf 936830093333495828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 105562176585792) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 1035922479140995116) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1117021358502264916) (lf 5839151171) (lf 5839151171)) (node (lf 16040845503) (lf 7010528450110397169700) (lf 16040845503) (lf 16040845503))) (node (node (lf 88520954929289) (lf 1117024658043895920) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 100060658876470) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070927) (lf 7305604282303086018568) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 13288407110) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 8486529178191163850776) (lf 11476967587) (lf 11476967587)) (node (lf 109964384813188) (lf 1080990361923141690) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407546245323) (lf 111060070252556) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 6346382602072256233604) (lf 85767544340491) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 1116978477548601372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 9150666034429723279432) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 108861718052886) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 9060384844) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678096) (lf 8855256909476329340980) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248672326) (lf 8634112174264247173210) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 104464745218086) (lf 3449251) (lf 3449251))) (node (node (lf 981870491076804746) (lf 774702703892070424) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559197) (lf 981884780365316150) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 8191102041038283653128) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 936857581124190278) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 8633850931400998748188) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023060679) (lf 981890277923520576) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 6272586620770541846548) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 1116987274648551468) (lf 1695883) (lf 1695883)) (node (lf 1351104630041640972) (lf 810742496027377708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 1053962166686400588) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7231844337501482516506) (lf 2007269) (lf 2007269))) (node (node (lf 810733705035423890) (lf 125351037140999) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466419) (lf 8043681235024925491252) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 2007144) (lf 1646745) (lf 1646745)) (node (lf 3326221) (lf 108863060230186) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 819738700702728216) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292335) (lf 8412697182392592056374) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727339076) (lf 7305766411889671651336) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244351))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 85767007715356) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 8855473088855513284672) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090799) (lf 96766955749396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731940489) (lf 100061195714571) (lf 9731940489) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 8043645201829859950636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540220432) (lf 1053959967663112276) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577781975) (lf 7305658338692754096160) (lf 16577781975) (lf 16577781975))) (node (node (lf 819738705199775878) (lf 1035947770391609434) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 169328347856932) (lf 1035926877187506228) (lf 169328347856932) (lf 169328347856932)) (node (lf 999919527894007962) (lf 7305577260705321746440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 11812012080) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 8855301930079440338968) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1026926274868150330) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 5903633720499123699724) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 1053925882802634776) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042054213) (lf 131948912214074) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 91268860657676) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1400971) (lf 1026904286984699928) (lf 1400971) (lf 1400971)) (node (lf 11812520100) (lf 981870486714155036) (lf 11812520100) (lf 11812520100)) (node (lf 99740291179273090748661770) (lf 8486466154184659615816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792661942320) (lf 7305631311597431685142) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013707411) (lf 109960223096904) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 8855401020266358947884) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 8634058128869695373398) (lf 14430134467) (lf 14430134467)) (node (lf 15973728446) (lf 107763145932836) (lf 15973728446) (lf 15973728446))) (node (node (lf 10805780629) (lf 7379400274593406222360) (lf 10805780629) (lf 10805780629)) (node (lf 855784546461073558) (lf 1026920777309962294) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827023) (lf 7453205256490795139080) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 122059750096976) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 8855473066865280729112) (lf 12013854883) (lf 12013854883)) (node (lf 125357748953220) (lf 900825483691229248) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407411962027) (lf 130851279847436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 774704907278172292) (lf 1080949681804935196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 783720904639398026) (lf 8855401011470265925660) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448837) (lf 126450682986572) (lf 5436448837) (lf 5436448837)) (node (lf 2023669) (lf 10067181590) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 117657073008716) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 98961684119604) (lf 16174686383) (lf 16174686383)) (node (lf 14430134423) (lf 9150666044325327929434) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 114360350015526) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 9150359763266782461976) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044384964764) (lf 1080963973643862070) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15772459235) (lf 7305676339897124077576) (lf 15772459235) (lf 15772459235)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 810733700471226396) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 1080969471202066496) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929871) (lf 8781343814799604269076) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 927837190414745734) (lf 98965375254580) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 130304007577771) (lf 8855247897879028072492) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 1053967664244621388) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 91269800181786) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238247673875) (lf 131950455947348) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 9150485879449511854132) (lf 3557187603) (lf 3557187603)) (node (lf 6107586635) (lf 5682227753418909384712) (lf 6107586635) (lf 6107586635)) (node (lf 3260687) (lf 7305766430581369323562) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 83568521330712) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 9150566945342316298294) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307497435301) (lf 891787499989942280) (lf 130307497435301) (lf 130307497435301)) (lf 3375425))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 1035913683047759900) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 109956800544840) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194287) (lf 111060607123476) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 1026920779659116598) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 8855337969871575646252) (lf 1433647) (lf 1433647)) (node (lf 132505178595529) (lf 1035947767908483156) (lf 132505178595529) (lf 132505178595529)) (node (lf 206716307161192) (lf 107762877497376) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 963870385950048390) (lf 1117012563684425818) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99517816152213) (lf 8043744285419708792884) (lf 99517816152213) (lf 99517816152213)) (node (lf 696397) (lf 8781316786604770230280) (lf 696397) (lf 696397)) (node (lf 3293467) (lf 7305793455477668479024) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 8412616101106624823320) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 981894675969933370) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 82472767504396) (lf 127008828350631) (lf 127008828350631)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 87045020344130017658339344) (lf 963853888912982040) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624729795) (lf 119852807847994) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 84671790792716) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10268844169) (lf 774702707851493400) (lf 10268844169) (lf 10268844169)) (node (lf 12282355879) (lf 8486367050803601473564) (lf 12282355879) (lf 12282355879)) (node (lf 14027399367) (lf 1053952271081635912) (lf 14027399367) (lf 14027399367)) (node (lf 16040943791) (lf 7453367392674450538516) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027202705) (lf 9328754746) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 1035922479140929580) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 1053967664244621396) (lf 16174948497) (lf 16174948497)) (node (lf 2007277) (lf 7453376406470775062560) (lf 2007277) (lf 2007277))) (node (node (lf 18143619751945) (lf 1117018061242564708) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098981675319459988) (lf 8486529193584326639668) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 52232909938767) (lf 7453160220494521352200) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 108864805060676) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 8486466127796380549144) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1035947767908483130) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605860044872) (lf 7453250294686092181516) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 80999653353768227677749252) (lf 1116976279800709144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1116978477548535836) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 8486529204579442917448) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057660081) (lf 738672809240461334) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 963880277192015879) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8486529189186280128556) (lf 1450033) (lf 1450033)) (node (lf 5704933445) (lf 8634112172065223917654) (lf 5704933445) (lf 5704933445)) (node (lf 3227907) (lf 891802893152731172) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397651) (lf 8486204919017992585240) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653868811560468630) (lf 900819986133090358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827025) (lf 7305649318299359805448) (lf 1827025) (lf 1827025)) (node (lf 3309867) (lf 8191246189211708604484) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 963875879145537600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062978719843958954) (lf 891789699013197836) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385055) (lf 94563100622855) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1026938369496236108) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 8191246163922941165590) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 136348770959436) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766673) (lf 864790090139303988) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 9150666049822886068324) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 96768432144426) (lf 3293449) (lf 3293449))) (node (node (lf 2214830101) (lf 810731501447970840) (lf 2214830101) (lf 2214830101)) (node (lf 34638576148527) (lf 1053942375477051446) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 107761266884616) (lf 15504007331) (lf 15504007331)) (lf 3408183))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 8855247889082935050268) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 8855401031261475225664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076833839) (lf 7231844334202947633172) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577765) (lf 94563100737580) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1117019159478976588) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 111061009776666) (lf 2040055) (lf 2040055))) (node (node (lf 47832447049751) (lf 981902375839809622) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 1035926877187440692) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 7305541231908302716936) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 8781541985277836836906) (lf 3277077) (lf 3277077))) (node (node (lf 846763051944411276) (lf 1116976278525132824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691323553) (lf 8855491097756464660534) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820014244) (lf 6272559594774731063308) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 10625612834976674545680) (lf 1053925882802569240) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 15235375299) (lf 131948912148538) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 87970325725196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 900803497418096664) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 900805693018800156) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 981894675970031688) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 891794097059708948) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 119856096297018) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 963864884029325356) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1080990361923141716) (lf 6107603027) (lf 6107603027)) (node (lf 16577847519) (lf 999887085186564128) (lf 16577847519) (lf 16577847519))) (node (node (lf 88520954929301) (lf 1117019160485757030) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578662) (lf 8855473082258443518004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1576312102153994270) (lf 6125012661583527231496) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227941) (lf 111063962566726) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 3422904355) (lf 8486484142194890063896) (lf 3422904355) (lf 3422904355)) (node (lf 125907571876035) (lf 1053967664244621370) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 104463000387596) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017453136196747268) (lf 85771235721244) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58827831877675) (lf 1035913683047972892) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 8855473093253559795784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124760752) (lf 7010555464011580047382) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 29138736029715) (lf 1117002667811340360) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446929) (lf 819754093328646196) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 8486529214475047567450) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 6641602569237720039448) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 8855337975369133785142) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14899871904) (lf 7231871349203642138632) (lf 14899871904) (lf 14899871904)) (node (lf 3522861) (lf 999906876395864132) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 8043555121041219354652) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1053947873035124800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 82473304375316) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 963864887317676076) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 8855473069064303984668) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1117010363385823308) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 999881587628425238) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626117) (lf 117657073008724) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686353) (lf 9150449850652492824628) (lf 16174686353) (lf 16174686353)) (node (lf 2040023) (lf 16442884116) (lf 2040023) (lf 2040023)) (node (lf 3244301) (lf 8781442906086034505770) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 8855247886883911794712) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 8486466144289054965814) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 122054918258696) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 8043600157037493141532) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 9150566950839874437184) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090855) (lf 7305649324896429572116) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 100060658843659) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 864785691555921964) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 981902372551442516) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023655) (lf 90170691190816) (lf 2023655) (lf 2023655))) (node (node (lf 100615582834835) (lf 1026940570868416602) (lf 100615582834835) (lf 100615582834835)) (node (lf 819754100241744018) (lf 963869282075836468) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122060489244826) (lf 5903624711100845686792) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 108863462883376) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 8043645190834743672856) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305052832) (lf 105558753935418) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731273252903) (lf 7305577262904345001996) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 981868287690965016) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 125351037141050) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755017) (lf 8191075021639542636556) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 614411) (lf 83571944095768) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 9150485866255372320796) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 1080973869248577608) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 999880488116797460) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570224147) (lf 105562176651328) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 1080958476085788716) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1117024657037197396) (lf 5839151123) (lf 5839151123)) (node (lf 16510730462) (lf 7231889378995314442276) (lf 16510730462) (lf 16510730462))) (node (node (lf 10805780631) (lf 1117024658312331376) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841239) (lf 100061195747382) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827035) (lf 6125039683181291503624) (lf 1827035) (lf 1827035)) (node (lf 3211559) (lf 130855172161606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 8855464059666025971736) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 1080992560946430010) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407546245291) (lf 114358605185036) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 702640716170477700) (lf 85771235786780) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 8043744272225569259548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 117653516222540) (lf 5167996997) (lf 5167996997)) (node (lf 811059) (lf 111060741341206) (lf 811059) (lf 811059))) (node (node (lf 29138736029701) (lf 5637767179) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702701) (lf 864790088797077556) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 8855473103149164445786) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 107763280150566) (lf 3482023) (lf 3482023))) (node (node (lf 119857170497674) (lf 774702704428941336) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058221) (lf 1026920777310109750) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 8781397851398063046664) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 999910174930747466) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 9150359765465805717532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393151171) (lf 1026926274868314176) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080994218402152620) (lf 84672327663636) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 1433735) (lf 1433735)) (node (lf 1351106279510409228) (lf 810742496564248620) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 1080983764853276748) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 7305631313796454940698) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 125351037141003) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691421747) (lf 8412616116499787612212) (lf 3691421747) (lf 3691421747)) (node (lf 2039961) (lf 134703328591940) (lf 2039961) (lf 2039961)) (node (lf 3162383) (lf 111062083518506) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 7896026202248525037592) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565935550638) (lf 8486484158687564480566) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727339044) (lf 7453340364479616499720) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277119))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 85767544586268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 8855491103254022799424) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194343) (lf 104463537258516) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 100064886947894) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 900814488574951468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226540187664) (lf 1080981565829988436) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781943) (lf 7674593220167616217120) (lf 16577781943) (lf 16577781943))) (node (node (lf 963853893275631750) (lf 1053962168632688730) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 169328347856916) (lf 1053941275965423668) (lf 169328347856916) (lf 169328347856916)) (node (lf 745557) (lf 7453151213295266594824) (lf 745557) (lf 745557)) (node (lf 3195163) (lf 130853695766576) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 900803493458673688) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1116998268757737530) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 6051207673089068548108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 1138821) (lf 1138821)) (node (lf 10805780625) (lf 1080947480969510936) (lf 10805780625) (lf 10805780625)) (node (lf 55531042086981) (lf 136347495596090) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 7231871351402665394188) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1663115) (lf 1035911486239457304) (lf 1663115) (lf 1663115)) (node (lf 96768164659336) (lf 1026906483658948636) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416439491) (lf 8855401035659521736776) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792259289136) (lf 720658410730946582) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14161191059) (lf 109956800512007) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 9150548925446248644652) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8855419057754612645974) (lf 14430134419) (lf 14430134419)) (node (lf 135255903944894) (lf 108862657576996) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10268876937) (lf 702645109854011416) (lf 10268876937) (lf 10268876937)) (node (lf 1107989974220161190) (lf 864791189114060854) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245099727) (lf 720650714149552136) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162411) (lf 13959495760) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8855491081263790243864) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 900825484228100160) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 7231979437793722482700) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 1116978478555529244) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 8412697168098940895260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 128649974677580) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 130851950936086) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122309) (lf 119855827861580) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607919) (lf 981883680853540916) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038151) (lf 8634112179761805312100) (lf 14967038151) (lf 14967038151)) (node (lf 3178761) (lf 122056931524646) (lf 3178761) (lf 3178761))) (node (node (lf 2214830107) (lf 810731499703140376) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 963870381587464246) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7453250292487068925960) (lf 15369789635) (lf 15369789635)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 15369281699) (lf 8043591149838238384156) (lf 15369281699) (lf 15369281699)) (node (lf 7896134315035445444742) (lf 1116998268757901376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929839) (lf 6125039689778361270292) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187857) (lf 98965106884660) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 9150395803058917769260) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 1080989262411497548) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 93468823470106) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830433718291) (lf 131948912214027) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 98961684267060) (lf 3959873587) (lf 3959873587)) (node (lf 6107586587) (lf 5903588682303826657288) (lf 6107586587) (lf 6107586587)) (node (lf 3293455) (lf 7453340383171314171946) (lf 3293455) (lf 3293455))) (node (node (lf 103914386137229) (lf 981868287690752024) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 8486529194683838267446) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260036) (lf 8191264170624869285896) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408193))) (node (node (node (lf 9740205143286557491204) (lf 9060384779) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 864776895462899740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532530700077023300) (lf 963880277192048712) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943847) (lf 114359142055956) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456905) (lf 1035927978913873974) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 94563637755948) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 1053962166686400596) (lf 16174948559) (lf 16174948559)) (node (lf 206716307161192) (lf 108862389141536) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1253401) (lf 1035953267681312868) (lf 1253401) (lf 1253401)) (node (lf 1098981675319574692) (lf 8855401024664405458996) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 696349) (lf 6124994647185017716744) (lf 696349) (lf 696349)) (node (lf 3326235) (lf 108864402407486) (lf 3326235) (lf 3326235))) (node (node (lf 1318945) (lf 8486403077401597247512) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1035937872303685690) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 7305586270103599759372) (lf 135805726941383) (lf 135805726941383)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 10625473221738958618640) (lf 981868287690899480) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 125351037075514) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 7231817308207136849932) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13490069641) (lf 810731504870522904) (lf 13490069641) (lf 13490069641)) (node (lf 15503581351) (lf 8633941003393546321948) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 1080973869248512072) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 7674728321559367811092) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252833928) (lf 9328820282) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 1053936877918847020) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360086160) (lf 1080989262411497556) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007229) (lf 8191246169420499304480) (lf 2007229) (lf 2007229))) (node (node (lf 1261025489527685140) (lf 1053968765970890854) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1499191) (lf 8855464075059188760628) (lf 1499191) (lf 1499191)) (node (lf 1576312102422495310) (lf 675614717875765256) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3326241) (lf 111063828348996) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8634040080386325397528) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1080983764853276730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860028488) (lf 8781415867995595816972) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 81000833945388945089052676) (lf 810733703893778460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 963856087936303132) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576127045770) (lf 8855464086054305038408) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507124990160) (lf 91269531746326) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161240211) (lf 981894678989979720) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 8634103141776224976940) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933397) (lf 8855473100950141190230) (lf 5704933397) (lf 5704933397)) (node (lf 3252619) (lf 999889284209819684) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 8633778871607937433624) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 900819986669961270) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826977) (lf 6272640657369000624136) (lf 1826977) (lf 1826977)) (node (lf 3375405) (lf 891820485338775620) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 774704902915325980) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 981890277923455040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 909804097522712588) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81605370723245044590002182) (lf 94567060308012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1035945568885194828) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 8191264178321450680342) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657349) (lf 117653516222471) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607917) (lf 7896071253637961613364) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 8855491124144743727206) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 7010555475006696325162) (lf 3326217) (lf 3326217))) (node (node (lf 2214830093) (lf 8412526029114077249560) (lf 2214830093) (lf 2214830093)) (node (lf 34638576148511) (lf 1080963973643927606) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772442819) (lf 108860778528776) (lf 15772442819) (lf 15772442819)) (lf 3506487))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 9150395794262824747036) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 8486484164185122619456) (lf 1646665) (lf 1646665)) (node (lf 13503521126143666995278) (lf 7305631310497920057364) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2214731785) (lf 1116991672963498036) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511117) (lf 94563637608492) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1080992560946430028) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 122056126218266) (lf 16712130791) (lf 16712130791))) (node (node (lf 84022336846697872777953286) (lf 1117010364392734806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 1053941275965358132) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 7453115184498247565320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 8781559999676346351658) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413179532) (lf 864774696439644184) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557105825) (lf 9150639002936354357302) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3277139) (lf 155659) (lf 155659)) (node (lf 88521223381137) (lf 1080947480969445400) (lf 88521223381137) (lf 88521223381137)) (node (lf 8338874188302428700867) (lf 136347495530554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 7231844329804901122060) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 106507) (lf 83567984181255) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 8043681221830785957916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1026930672914825288) (lf 13490495625) (lf 13490495625)) (node (lf 62129856913489) (lf 7674755343157132083220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 136348770959418) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 981879282807242796) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 1117019159478976596) (lf 5704933443) (lf 5704933443)) (node (lf 16577847487) (lf 91270471270436) (lf 16577847487) (lf 16577847487))) (node (node (lf 84122774184073) (lf 1117019160754192486) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 9150620987438333214772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913148743045081579550) (lf 84671522357256) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260709) (lf 114362497499206) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 6644129827) (lf 8634058094784834912280) (lf 6644129827) (lf 6644129827)) (node (lf 125907571875973) (lf 1080989262411497530) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098538) (lf 107761535320076) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 85767544340487) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831894059) (lf 1053928081825890332) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 9150620998433449492552) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506990543024) (lf 104463671476246) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 29139004465171) (lf 1117002668079775816) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 819754093865517108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 8855464095949909688410) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 8781415882289246978086) (lf 3326211) (lf 3326211))) (node (node (lf 85772310036618) (lf 774702702684110872) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953559221) (lf 100061195894838) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 7453232278088559411208) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 8781650085962545086532) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 8412490002516081475612) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007083520195) (lf 1080969471202000960) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177957) (lf 7305586274501646270484) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 981879286095626284) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 9150638988642703196188) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 1026940568519524428) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 6272613645666841002010) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6641530511650192507012) (lf 119855827861588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 900818886621462580) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761433) (lf 16442900502) (lf 1761433) (lf 1761433)) (node (lf 3260685) (lf 104465013653546) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638235) (lf 9150395792063801491480) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575607) (lf 8855401025763917086774) (lf 12953575607) (lf 12953575607)) (node (lf 57731139264549) (lf 9127657480) (lf 57731139264549) (lf 57731139264549)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 8412535038512355262492) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 8486529200181396406336) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194347) (lf 91269397528596) (lf 16175194347) (lf 16175194347))) (node (node (lf 5436088337) (lf 100061195714567) (lf 5436088337) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 864785692092792876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 1026938369496236116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023639) (lf 7305649331493499338784) (lf 2023639) (lf 2023639))) (node (node (lf 118209782161559) (lf 1026940571136852058) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 981883680853753908) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 6124985639985762959368) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326231) (lf 111062486171696) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 8412580072309605793816) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 963875879145439290) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365639) (lf 7453151215494289850380) (lf 61029808365639) (lf 61029808365639)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3359063) (lf 548899) (lf 548899)) (node (lf 10805813393) (lf 1026904284635758616) (lf 10805813393) (lf 10805813393)) (node (lf 46734412161093) (lf 126450682986554) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 7010501415318493364236) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155211) (lf 83572212531224) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 85767544733724) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 1117002666804412488) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662138960) (lf 84672461881366) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 105562445086784) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 1116987273641623596) (lf 16040468655) (lf 16040468655)) (node (lf 102157552558725185994768402) (lf 8412697199984778100822) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16510730430) (lf 7010555471708161441828) (lf 16510730430) (lf 16510730430))) (node (node (lf 10268893321) (lf 6346382606463792283672) (lf 10268893321) (lf 10268893321)) (node (lf 105015642742935) (lf 963870381587251254) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038159) (lf 87970057289736) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 114362765934666) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 9150611964845915668504) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 1117021358502264890) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307900137643) (lf 122055186694156) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 774698310208405636) (lf 963856091224653852) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129204361732267) (lf 8412679153700431380508) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 119852807913548) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 114359276273686) (lf 679987) (lf 679987))) (node (node (lf 46730922074117) (lf 9328820300) (lf 46730922074117) (lf 46730922074117)) (node (lf 106114751783085) (lf 900818886352912436) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 8855491117547673960538) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 108862791794726) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 8043555118842196099096) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1035927976699068470) (lf 12685058205) (lf 12685058205)) (node (lf 7181459523) (lf 93467615510536) (lf 7181459523) (lf 7181459523)) (node (lf 3326257) (lf 999913473465630800) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 7379508363183486566428) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007486173379) (lf 1035933474257272896) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 7231817312605183361044) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 819754097288069172) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 8043591158634331406380) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 1117012562409111628) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 720660609754202138) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 126450682986507) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959857203) (lf 8486403092794760036404) (lf 3959857203) (lf 3959857203)) (node (lf 136353804779672) (lf 134703462809670) (lf 136353804779672) (lf 136353804779672)) (node (lf 3211535) (lf 11409358890) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 8855256894083166552088) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 8634058111277509328950) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 882780300735184904) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309887))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 981870486714007580) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9150639008433912496192) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 107762072190996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 900814489111822380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226405969936) (lf 1117010363385823316) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577650871) (lf 93469226123296) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 1053962168901124186) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387137825643986964) (lf 1080962874132299828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 745549) (lf 8191020976244990836744) (lf 745549) (lf 745549)) (node (lf 3244315) (lf 7305766433879904206896) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 900803493995544600) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 109956263641146) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 6272568601973985820684) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 12953329817) (lf 1116976278525345816) (lf 12953329817) (lf 12953329817)) (node (lf 46734412128261) (lf 981902372551442490) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196226605860044900) (lf 93467883945996) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 1035911486507892760) (lf 1155085) (lf 1155085)) (node (lf 11141415048) (lf 1035913683047907356) (lf 11141415048) (lf 11141415048)) (node (lf 129206509461699) (lf 8486484168583169130568) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192107217) (lf 6272631657866327261206) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403111059) (lf 109960223162440) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 8634058105779951190060) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 9150566962934502342742) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 11006705700) (lf 3162371) (lf 3162371))) (node (node (lf 10805780617) (lf 702645110390882328) (lf 10805780617) (lf 10805780617)) (node (lf 1107989974220161174) (lf 864791189650931766) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14967070935) (lf 8781370829800298774536) (lf 14967070935) (lf 14967070935)) (node (lf 3195179) (lf 14899019870) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 9150638986443679940632) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 8412616123096857378880) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458690250) (lf 7305793435686459179020) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385041) (lf 1116978478823964700) (lf 385041) (lf 385041)) (node (lf 1053937981860438154) (lf 8486484144393913319452) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436448781) (lf 131948912214092) (lf 5436448781) (lf 5436448781)) (node (lf 2007251) (lf 855766399552307222) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 119856096297036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460909) (lf 1035926877187293236) (lf 12953460909) (lf 12953460909)) (node (lf 14967038103) (lf 8855473108646722584676) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 11140923430) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 7084360455804573614104) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 981884780365381686) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 8781415865796572561416) (lf 15369789603) (lf 15369789603)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 8412526031313100505116) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 8043744292016778559552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897103) (lf 6272613642368306118676) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1140957193) (lf 98965375320116) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 819749695282135084) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1117018059967332428) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 7010555466210603302938) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 136348502523988) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 963869282075770932) (lf 3691405347) (lf 3691405347)) (node (lf 6107521051) (lf 6124949611188743929864) (lf 6107521051) (lf 6107521051)) (node (lf 3326223) (lf 7305793452179133595690) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 1026904284635545624) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 8855464076158700388406) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008066820260004) (lf 909801898499457032) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440961))) (node (node (node (lf 9740205143287027277830) (lf 136348770959367) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 864776895999770652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 981894675969966152) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411994831) (lf 122055723565076) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940553) (lf 1080963975187660854) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 963864884029259820) (lf 3288719399) (lf 3288719399)) (node (lf 16174948553) (lf 1080983764853276756) (lf 16174948553) (lf 16174948553)) (node (lf 25233924214) (lf 111061412429856) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768341) (lf 1035953267949748324) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098981675319574676) (lf 8412697181293080428596) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 630813) (lf 82472499068936) (lf 630813) (lf 630813)) (node (lf 3178785) (lf 111063425695806) (lf 3178785) (lf 3178785))) (node (node (lf 35736342749209) (lf 8633977029991542095896) (lf 35736342749209) (lf 35736342749209)) (node (lf 13624713411) (lf 1080973869248479290) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 675616916899020812) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 10625612834976808796176) (lf 1026904284635693080) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 126450682921018) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13490135177) (lf 810731505138958360) (lf 13490135177) (lf 13490135177)) (node (lf 15503646887) (lf 8855301932278463594524) (lf 15503646887) (lf 15503646887)) (node (lf 13490512009) (lf 1117002666804346952) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 882786897804951572) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 117656804573242) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 1080958476085723180) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1117018059967332436) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 891800694129475616) (lf 1941693) (lf 1941693))) (node (node (lf 1261021641035644936) (lf 1080990363466727526) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 30239992635415) (lf 9150611980239078457396) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913148743045081579550) (lf 8781325793804024987656) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178789) (lf 114362363281476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 8855401009271242670104) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 1117012562409111610) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 96766418878476) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 810733704162213916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438613270563) (lf 981870486714220572) (lf 32438613270563) (lf 32438613270563)) (node (lf 1053962173398212746) (lf 9150611991234194735176) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507124990128) (lf 6494019608349008805910) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 1026930675263766600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 8855473077860397006892) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 8855491115348650704982) (lf 5704818709) (lf 5704818709)) (node (lf 3260675) (lf 93469628776486) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 8855139800492854706200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8043681236124437119030) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14966988961) (lf 91268592222216) (lf 14966988961) (lf 14966988961)) (node (lf 3391789) (lf 909834883848290372) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 774704903452196892) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 1026926274868248640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177963) (lf 999876090070286348) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187979) (lf 94563100622859) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 8634103132980131954716) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1053959967663112268) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 909809595080851478) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 117656804573268) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 8043645206227906461748) (lf 12953460881) (lf 12953460881)) (node (lf 9076798001593970114710) (lf 9150666050922397696102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 7305703380186586021930) (lf 3178765) (lf 3178765))) (node (node (lf 1946329101) (lf 8486313005409049673752) (lf 1946329101) (lf 1946329101)) (node (lf 96111964126363120197550110) (lf 8043744286519220420662) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442787) (lf 111059801817096) (lf 15772442787) (lf 15772442787)) (lf 3522871))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 819740899189112860) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 8634058116775067467840) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143398363182) (lf 720657311219318804) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288473609) (lf 900819990092513334) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 981879282807029804) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1117021358502264908) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 10335617050) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517438318590189256710) (lf 1117010363385823243) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 1080962874132234292) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 5534689829625983565832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 104465416306736) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 864774696976515096) (lf 2214846491) (lf 2214846491)) (node (lf 106115624304816) (lf 9150666024534118629430) (lf 106115624304816) (lf 106115624304816)) (node (lf 61029942616135) (lf 7010429357724455305228) (lf 61029942616135) (lf 61029942616135)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3342675) (lf 286731) (lf 286731)) (node (lf 106113677893785) (lf 1116976278525280280) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 117653516222522) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 7305631306099873546252) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 221195) (lf 83571944030232) (lf 221195) (lf 221195)) (node (lf 11879637157) (lf 8486403079600620503068) (lf 11879637157) (lf 11879637157)) (node (lf 14027399305) (lf 1035937872303784008) (lf 14027399305) (lf 14027399305)) (node (lf 62129856913457) (lf 909808495569223700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570207763) (lf 900825483422728203) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 1026915279752036396) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1080992560946430036) (lf 6107619411) (lf 6107619411)) (node (lf 16577716415) (lf 93469494558756) (lf 16577716415) (lf 16577716415))) (node (node (lf 10268893333) (lf 1117021359777448042) (lf 10268893333) (lf 10268893333)) (node (lf 11437512780695877238806) (lf 9150666023434607001652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070935) (lf 7010456377123196321800) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 122059079008326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 9150566928849641881624) (lf 11208532131) (lf 11208532131)) (node (lf 125357748953282) (lf 1053968763756265530) (lf 125357748953282) (lf 125357748953282)) (node (lf 1630361895557480490) (lf 108861046964236) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293049477) (lf 85770967351324) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831861283) (lf 1080949679992766492) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436448843) (lf 8855491107652069310536) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 107762206408726) (lf 974947) (lf 974947))) (node (node (lf 29139004497941) (lf 5637767175) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 7896026217641687826484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 9150612001129799385178) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 96768163708966) (lf 3350935) (lf 3350935))) (node (node (lf 119857237680266) (lf 7084324427007554584600) (lf 119857237680266) (lf 119857237680266)) (node (lf 12953559213) (lf 963870381587398710) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 7674593206973476683784) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 909835983359918150) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 8486276978811053899804) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486189767) (lf 963875879145603136) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177901) (lf 675621314945531924) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433739) (lf 1053936877918584843) (lf 1433739) (lf 1433739)) (node (lf 1351106279510458380) (lf 7379508371979579588652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 1035947767908483148) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 87971265249306) (lf 2040053) (lf 2040053))) (node (node (lf 702645114753925252) (lf 119856096297044) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8855301943827497320592) (lf 900818887158333492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040009) (lf 16443031590) (lf 2040009) (lf 2040009)) (node (lf 3293453) (lf 107763548586026) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 819738700165857304) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 9150548930943806783542) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 130851011411976) (lf 57731139018789) (lf 57731139018789)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 8486322014807327686684) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 8855464081656258527296) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090831) (lf 93468420816916) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219409) (lf 100064618512438) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 7896071249239915102252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901283135817486237712) (lf 1035945568885194836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 91270202834976) (lf 2023607) (lf 2023607))) (node (node (lf 118209782145171) (lf 1035947770123173978) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 1026919677798547508) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410617757850) (lf 81372987424776) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490073) (lf 114361021104176) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 8486367048604578218008) (lf 2080595991) (lf 2080595991)) (node (lf 106115489988768) (lf 981890277923356730) (lf 106115489988768) (lf 106115489988768)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 1035911484024717336) (lf 12953329821) (lf 12953329821)) (node (lf 55530505183301) (lf 128649974677562) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 7305649320498383061004) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1269899) (lf 963853892201398296) (lf 1269899) (lf 1269899)) (node (lf 96768164659336) (lf 963856087936237596) (lf 96768164659336) (lf 96768164659336)) (node (lf 99739700883462732043010058) (lf 8043744296414825070664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138928) (lf 87970996813846) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403094675) (lf 1116998270033264704) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 8043744281021662281772) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 8486484176279750525014) (lf 14698602707) (lf 14698602707)) (node (lf 16510599358) (lf 104464611000356) (lf 16510599358) (lf 16510599358))) (node (node (lf 88520954912905) (lf 7084252369413516525592) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322647) (lf 981884780365168694) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827031) (lf 7305631303900850290696) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 13556842570) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8634112137980363456536) (lf 11476983971) (lf 11476983971)) (node (lf 125357547602052) (lf 1117024657037197370) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411962059) (lf 9396092940) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 774704907479523466) (lf 981870490002604060) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129204361715875) (lf 8486466129995403804700) (lf 129204361715875) (lf 129204361715875)) (node (lf 5167996941) (lf 125351037141068) (lf 5167996941) (lf 5167996941)) (node (lf 1666396739890462770) (lf 122055857782806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801155093) (lf 117656804573260) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460911) (lf 98961147248692) (lf 12953460911) (lf 12953460911)) (node (lf 14430134471) (lf 9150639022727563657306) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 8855211858086892765208) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 1053942375476985910) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 7010528434717234380808) (lf 15504023779) (lf 15504023779)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 810733699934355484) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 1053947873035190336) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 7305604288900155785236) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 98965106819124) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 8486313016404165951532) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 1035953265466703948) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 90170288537626) (lf 8121147495) (lf 8121147495))) (node (node (lf 810733705035423876) (lf 131948912214023) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3557187619) (lf 8855337974269622157364) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 130853293113386) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638229) (lf 83567984459800) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 8855419040162426601526) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 7453376393276635529224) (lf 125909316706469) (lf 125909316706469)) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 1026906483658801180) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259970569) (lf 9150666030031676768320) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 108861583835156) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940557) (lf 981884783385329718) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488437388) (lf 8486403088396713525292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448521) (lf 1026940568519524436) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 7231916398394055458848) (lf 2039929) (lf 2039929))) (node (node (lf 963870386017198214) (lf 1080983766665396314) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 169328347742228) (lf 1116991671688134708) (lf 169328347742228) (lf 169328347742228)) (node (lf 745501) (lf 666607518621007880) (lf 745501) (lf 745501)) (node (lf 3277083) (lf 7453340386469849055280) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 8043681219631762702360) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 109956800512058) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526599) (lf 6493929530858903093260) (lf 131407143526599) (lf 131407143526599)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 8043744270026546003992) (lf 12953329809) (lf 12953329809)) (node (lf 55530505150469) (lf 1080981565829988410) (lf 55530505150469) (lf 55530505150469)) (node (lf 13282160193960349040712) (lf 7010528436916257636364) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143932933) (lf 1080947482513244184) (lf 42333143932933) (lf 42333143932933)) (node (lf 11812520072) (lf 1053928081825824796) (lf 11812520072) (lf 11812520072)) (node (lf 129207314800843) (lf 8855419050058031251528) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107185) (lf 6493992586751244533782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 109956800512011) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 8855419034664868462636) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8486529212276024311894) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7305766427282834440228) (lf 3187075) (lf 3187075))) (node (node (lf 720660063086346376) (lf 8043483061248158040088) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107986125593821334) (lf 7896071254737473241142) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967070927) (lf 90169080578056) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 130856782774366) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 9150666008041444212760) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 8486403099391829803072) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458690218) (lf 8781532961585907662860) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647185) (lf 819749699241558060) (lf 647185) (lf 647185)) (node (lf 1053936882281627786) (lf 8634058096983858167836) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 136347495596108) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 882787997316579350) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 126450682920971) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686289) (lf 1080962874132086836) (lf 11879686289) (lf 11879686289)) (node (lf 16577650887) (lf 9150621013826612281444) (lf 16577650887) (lf 16577650887)) (node (lf 3227913) (lf 130853024677926) (lf 3227913) (lf 3227913))) (node (node (lf 1946378261) (lf 7379508360984463310872) (lf 1946378261) (lf 1946378261)) (node (lf 35738356211759) (lf 1026920777310175286) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772475619) (lf 96766150443016) (lf 15772475619) (lf 15772475619)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 8486313007608072929308) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 8412679173491640680512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856897071) (lf 87970862596116) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731789) (lf 963869285364187188) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 819749695819005996) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1053968763756265548) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 104463939911706) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836387863) (lf 136348770959444) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 981883680853688372) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 76974940848136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 7453376411968333201450) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228692) (lf 1035911484024504344) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 9150611981338590085174) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099004218327990436) (lf 936823496263729160) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522881))) (node (node (node (lf 10268778629) (lf 702645113813434392) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 8043645193033766928412) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 1026930672914759752) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994799) (lf 9932963860) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879587985) (lf 1116992772206690358) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 981879282807177260) (lf 4228259887) (lf 4228259887)) (node (lf 14027399313) (lf 1117012562409111636) (lf 14027399313) (lf 14027399313)) (node (lf 25233924200) (lf 122056528871456) (lf 25233924200) (lf 25233924200))) (node (node (lf 13745439023113) (lf 1080989263955099748) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 8855419039062914973748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1567302153985949724) (lf 7010438362724686807048) (lf 1567302153985949724) (lf 1567302153985949724)) (node (lf 3211553) (lf 122058542137406) (lf 3211553) (lf 3211553))) (node (node (lf 35736342732825) (lf 8855337958876459368472) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 5637767226) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 6125012663782550487052) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p32978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc7dc40b383aa02ca86ec32121091cfe39f88630f020812823c06d0316411a86dc08f021606dc0d350d98b8a00da831c11502e301b40b8503780ae414a3e9c3af05dd1e76831879c8f43013c07890528167025407980b287931f4c1e4446380e2118a3cac66d0e311dde3d08776878f0c2403381f1078e1e5481b47d1861207c41d2903707921e563ca88630fa1435e79b83891d651ffe3eb87fe8ee321cc3b8474f85fa038481b82c70e9d3f4e04680e1059601140514fcd81323f32409c0551fa509f6033827c818b162406288131041435603590d48eb31d6406250d58a9a152404450d38586434602780f120b5433e08184d501b1433608190cb89ae0362864d05d014d431e19b80d8a18b0ce406c4763909e1d8a861c69109dd080e1eb8202a18313f435650bf81ee079285ec7eb0e7542ee0658504a17317c43cb8834a16f1fb43fdc8750ff542c604c830f01b1417e07f80d88ea7018c062875310e61cec03c800710b51fbe062905f02cd1d5e06287530eae21cc431873b0fde42c422150b580de0c4406c50b388ea13b2858c00900f1129e04d84dd094d42be01d80a68e4b039c26785eb0e4942b640084ee8ebb1d7406250ab818a1d4c439873b00f142a6031818102cd429e84088048e4b11c40318724a0771d4c062485ba07609f23e9c7d301891e5e43b885b0d6d1d3e051874f0f2d42961fd8430a143018c85043c7874a0f1a3d8d0810f61428e072807d80c601f2850c03f00e941660319058a13f018c020847700ed0cc61eb83308fa71d6442787d2a097005c062904b0e411e8e41187a28feb01b429e81728ef307c404787788fcf218c3f347d58fae1fd23bcc3c7034e1f544118778a0bb417406247558eaa0312826c3a5018a41340d34fd9818a3f64276509d818a13cc7eccfd90ea5426e53083dea13342043a542b181220ac23e5c8770f951e8642787a0a12f202c3eb87508e9f208c3a75079812a03d4170907894c321a43ee472b8e56202a4e4c9a513922dcc0988a60934b269409781371559269650c81391349204e42787588e6b1cd4409486990d621a23adc75b0189204643b8810a12b0d541b9509385060e6a3e4c28707351ce61ed87390f914246147839aa04b40941b8508f842e0faa846c35506e1422e1b890898f7e1f8443886fca10f182c7e4508589b20362841c323053d1e460788790a0ff0d5483f479b90e61e6a840c8630e7d41fe1b8823b84760ea283ec8790f9141ee81286fa9fdf01447f7504186aa409e81386fa8e9321d43a447ad8f5a0cba05ac095016920a635b9041105141e602c80b0a0d30244033822920d20acc3c9907790ea1e7283ac21707dd41ce04a8059016b03dc05a507180ce41a2837c09b094d41763a988730e8d1e4604a804f01611cbe027805103c51cae062872f0eb91c7e3c887970e3e1cac39d87f320b941b63ab80c48e4b03143a987570e3e1c9439d87ef20bb417403c506b90c61fba834c22904f9419e1fc852f089541963a4906390ea1eba830c09b09a603623b4c8630ed1417e3b488630ead1ece39587b2a0bb0024222505b812a02d23b2c8730ec9416603a8855818a215439d5057909e1dda82ac47d08653fd67fa832ca0a702540595045a08a1e42828c1ef02c9413e43987908ee721d43b947eb90e61faa826c773209721d43aa50498efa08120d7c097035d411e08a8170a08b21cc39d50438efe1d7e43a875ea08321e442c5039813240e281fc72b0f2d40f610b85aa908721dc421503b8f2e0314395875aa0730c6415e41b3812e06ca81bc22904f506ce08e81b2a06b0cb43d6c0c50f5a215643987528e671ccc42a50338b0216aa818c2691ff5406604b81b28f8f19cc38a47378e6e1f1a11dd0190f9108e611c823b0d991cd639a886ea05f05b41cf502d8dae184c37c5013a0261f22815c35520531bf4813c373204b219c3dcc8770f71407e369901ea047140406c473190d21cc43ee83daa0431b7421f8530a03f0d841be47018d9e1c023ecc235006d1ce639c87d8a03b0f741c6901b8fb21f0643c87c08f771eec1ee87310fb9406643c87b6a02f0d4c1b9501582c20e3242ec85d0d6d1dbe39a876ea02721e4432481590f22052808c86b0f75403e1a6833b01b1403601880330b91402e11f831b0575402635d8fcea00f0c6415c5005865608041ef5003862e0aea800c4231fff005c3f188730e393ff600e803308610b6e11882db05713f5e2018fd68957026c26d840309553fee36983ad06f53fe60c58115029933a67fc8ce90c1218546714ce999d2182c6704ff999ba336c3078cd69fef3014606861518153fd63c888730f593fce1d787089fe301c422e86f108b53fbe03580f9032e02227f6c7f10ed7213c3b54feb81a2035401b4235846608d43664fe980e2136c22d4fe789ca03627f2c11b0a413f8e26084f09fc303e4035819d091a022240ec87310393f7e08a814e9fbb03fc1a74fdb89da1fac7ecc87310013f5e04d84db09453f5636982690bc53f4604d83fd1fa13f4e03580fd091602227e8c4d30945097e138825f006d3f3e1d887089f9b0c6c15e4fcb846e0ae27e4c6fb0ba63f1e433882b90ee20aa7e2c4f709fe03627e1c6d90df93f0636d86fc9f7f1bf435883709f7b0ca434d4fbb86b60ef41d34fb9846e0c5c1464fb786520b3223dc43f08f5) (ReplayFast.packedGroup 6 0x47a617d8227058a0aca8f3c4d10bce1112832d065065d479608e8178a3c7138423051c789b6471a8f0c361076a0df28efc31907a547762a48430a3b70b9c8ecc0f520b5475e80887dca3ab16ac2a88504a3a716bc2e951d1828e0df28e7c26106f547363748700a397145c2b54157822e06b20a8c157003a054216dc31b05b547263238708a38f100c22e51c58ba220b442244398c9a1ab2217c42f004210e28e1c05b23830ff421851bf8f7e0dc24aac08d012225528dec26d070146ee37a8546a3730d2435351b7875a09a41c151b58d8e17742ed806107fe10c28d9c3ad0e1146c61b0837ea35f0eb41be51ad8b7218f28d5c21707d146a61a483eea34f219c37e51a3a3460dca8d2c5bd0b7600da8d1c6b10df946863618568a33f46542d5519d8cf219dc06c91952337140c2d551998cf203628cbc6fd14c329841ee5195842a03628c9c1fb0b55255619482ce927f255449f519186421a224aac57912a9463e1aa83aaa31b08c415d518b81260244317518990d221128c3c33d07cd461626b850301b118be2d8862ea307137c3445181812a03cc06c517f87f611fc22d517d81ee45ee02d9052a2f31d243f6517787f211c48bac44522e742f403c50cb8202432a8b8c5bf0c79217e07084b5008e217a8b7c04108d611148b6d0bd00ed38468b68d9901ba38428b6c0e501be35928b5c3150d4245a626c86888b37166c8b3c5170ad1459608e81aca2c7028c8878204a2c3048c0d6515f8a7215a28aec5170b1e15a28adc53d02f144161fd85452209456607180470976029a885c6492215455e0d681af024a15a28aac05b20b5436635c87088b8f171c86c51538bee17ec366515186260d3a203c6ef0e25101620384050d99413604883052099453e0a7914d876a0dea86bc78f0e514116822827c9efb435c7be514b90ee10c21f2c3e50e11452626a845ca28f43540b9514585ce416a8a1c6770e2545063608700a27f0d841bd513d890e022289dc4e108c544e62628826a26f015c82d51358dda165c38b5133807611d425d807722634264052501ba0360f6a897c6810e2541263b29048a25b16e42ed512b8c8e44a63368640a24f01b406c51258d461c22891c0dd007601d2890c30720d9447e07a805905c2416a88ec3b70c9e0bd2866c3132199218e11382b310c6094a88dc5bf0c8544661f98442a22f19bc06c511580da4372889c1730066116a888c205014a443e3a4877e886b21dc21a510d872e0e4c3664fe786423f9a885c5b90c8544263b0874aa20f06e4102510589c2116a881c355074d440625d80a4a1ff017c85250fd89aa116a87dc3710f721f6c1ed50f982ce1dac39342e985d60ba438450f78a5e05a287ac827209142b641390aca1e7050c12c8036a1cb43941e950f18a7a05da877c13d0ec61c9a876c6430b72171c13950eba10201e2874c7d50889439e1e986ed21cb0c8438950e387e61112870c6ed0e25437e2d78fc885e3138c06c42ed85e21c1c17650cf900213b2864c1d9016142ce079905aa15f00c408f837d04e542a619080d8a0d30c841e9480f9032203a03ed08100f9419e8408074a0771cfc03a48798c960bca43bc40107fe1b3243ac1f3104d21ce02c82eb20b521ae37685970e25218e3c5879e90c3060482840b380ae02ca1d0c1730dea0e6a1ccc3990d8a0e823a7c08d0e9d217e04690c890b7019c42d472585fa1c9238fc0690e3d1f4603387d090bb03a48594859898a13ca198c2ff0661215e265906690a301c4867484f83d242a2425c08d215d211e181906880f3018c03c407580c601d203dc06300f501de0318076834f023c0d3427b80ce09ea053c08d014d02ae04680aa8567024415941a9811e06a2223c069088d1116034844481470234051449981261262221c0690885112e034844a889301a4224416980ca05a20b3c06502cd05960328164892f024c24b40a5811a0292054c08d01512106435885c905b21ac41647a790ee1e9a391c8630e4520ee431883a8f17218c3c5476190c61d82413c87320751c76439871c8ff321cc42547e190e61fe23efc7e10fbd1efe3f087be8f571f843d54819904e206241fc857108d20de42b88368fef215c3fb482f90ae20ba406c879101920ce43c88408faf21e441945158fae145241ec7d7107d20963eb882490171f5c40547e98fae1fa2411c82310a12086411883c8f1f208c3c7472d909e1cb240dc84f10411e0e42787828e4321d439047e590ea1f923c4c8750f111ade43086b6901f217c35b480d90b21ada2bfc81b0afd145640785148e5b203428a40178e5a005a394c729002d1c9e39380168e471c8c00b47218e42005a38ec71d002d4146088806520a1436e0f390daa017026480550038132400a803c099200d0b6e04c82da8947026c25140b9812a02e22eec6d10bb90dfe369837e87031b4c1c044a581361292254c09b09510a36037828c8583026416042b981320ae215dc09905750af604c82bc9f9702647e542bf81320afa22ec07108b905de036817682f301b40bc408980d60222058c095016102de04a80b682eb01b40ba417380da05ca2edc6d10bb5178e36885e28bbf1b442ef45e18da217821bec6d306f90e0e369838286f71b4c1bd41ad812e06b20d8c0970361117e038845e88c301c4230445b80e2116a7f4c4031fd13f8602a8fe09f73)) (q (ReplayFast.packedGroup 6 0xdda300c6050d821802958ceaf03023be292fd25f08ee11ac7c8525f9f0611c47c4510988d63e1a769c1c12211381e7038ed3037a383a703c1c1036e381a85bc6eb2561362685b84969ad70fe424b4d698b5e17426acd25f0dfd355e6ac8d6b1aae06e46b44d599ab2356c0de8d889ab307040db8d58a2130294884813ca60b191c2525303a5f237128bac015000e45d2980c64d0bb54bfe0208077084a1f9439e52fd8a12408297dc3af068a0fba974c06d00d64ba297cc46f08ea3e0a97bc73b0fd6110a97ad17901494bce3288ff2a5e3194438452efa1421cec13c8826a1f70d4c87d516f87e645ba976d1bf23a54ba697292e91ade01b403592eb82fa35f2974c06d25ca01ac6ca52e7804a00640a783b502a54b9697281810306392a972ce5f02fe3a5a77fc1811dfd4b8e3dc8372a56301c403786730c094abe95792b0a5c301c4036806b1d6237140c08efaa5bf01bc0368361073d4b76038806f25b716dc30152d980de01b41e68398a5af1d043f8846f0886002403b471f8e3e09f280ec1ef03e2407296ac6c70d960902969c1230232077a968c541259f06540b950eb89da43ac40252cd809e03c404452cb9fd61172964c4e308b94b1e2df8644a58b0ff425152c38dde1c52960c7230f3e0aca2b1c56320314afe03281f70eb54af607981cb01614aee20586cc8317062c0b952b98aca3f5a95bc05f086d4ace53086fe8f9f1f3c655cc190af2302a639c0d9232a03dc4e2c3b7105b07840f2811720311f3e63991350776165c36b86d90db61ac436a86af1a4e155c8e581a107521f343e787cb105a20fc3ed89c5256632ac8c983dc995731cc36a8e010a2e165c8e5886b22ba137c2a685490b5232ac2a39299080619ec2524cab98e621ac26f913506421b5c36a86af023a45941c9912701ee4ad436686d30e0a1b440f281530042129433d8cab19c24a5c69e52b589be18dc20584a49a4f349c2ba85731979349e67e8d1b8af2334a639c6d919e615e46644be383420ea24e2c9c5179a318c692929b079a164c38a8d1b0caa19ec693862b092a33224e2c86b0b2e19544e28c7325362f8433d8be30c5612545dc4c73938a21ac32a8c710cf631cc3158495189927164358655226a4acc1e68c7118d219ec8ae89c518e54ace435865517c22f5c33d915d17c62716249862a9343271495989a1026e2aa2959c12f027228524e2c9c514ba04c45b752b190fe224c09c8884a55f4abc4528137115d4abe098812f11b54ab6036817300560362955c86710561742954c5b10b66335a953c673254b1bac38952a38dae1be2950c6f50d994a7e20c929d8b62174294dc6ef079a1c5a94cc5170ad2471c2a35297882e18642e8508f8e0e423a89bc70703c244dc0ef42db8b72442c16d863ca52b16dc2ed52938bba176c03091c0a38b16c48e2862aa523195c2d9862aa51f10ac2168036a51b016c05c511b8136026488d528b86461a5a944cda71e6611ac79a52879e4e3cdc3148f3ea50b16c42e991bfa37e20c2136c0950132194413682f4a507025404c833d25030984176527f84c20e0a822d04500f149f67aa8e37058e3dc293dc8150a651f1e37587c6a4f30eec38a52778596387293ac4eb0d2949ce3718700a4e3026c04b856ca4df1b94380524387f2412a45bd243116d49b610e83eea4d715ec9355269914e22ac934926b8afa24d2934c8a70af622ae4598579115544a63239128a4cf19343845265812a025c91e52638cd61a9a930ce5f1ca606e46f2525f90ce1ee484a525d826e40a292dc57d0aee24f292cc26505d9495e1d7809501320d14766525586a604bc1b95253812a025c0f148a78762025404b88a6a497006c1d880950056025c9255251a0224232927c2c9058a38a278ac8670f72423272ece15058e3c52704c5b10ba5378e1558de29c03026c04b85930ad9378e04c8e011bc606e40de8e5c9bc7380404a80991bc606dc70448a7842e0782443c8a7249e221c09c8894a49f04c409788dc914f22044538137116540563709014a49b22f42bd895ea497054c0f14ecd8c9e0bca728c2ab075618b441f87ce9c03025404c80971c023b340e08e50a49300ec8bbc4c922ed44a604d80992251491636d9244a48f025404b8ecf1c0607047295245871a1bf439b8870a3671b4c8d952438ae622ca920c09b012e48fe28b856ea47b0ec410781e0a477025404b92398422078291bc02b02e215340bc4de7836e06e46f35235847a08fc366523381220bec3ad5231816a0edc829522f8126132c413522d82920e0a915c0f505ae416a914c4e308c1489e18782d5244b08c415c5223862648861f183d2a43f38dc0218e7e9f7f0f743ed87dd0f7221a47df521d80a6022290dc6190c2a32aa652c60f0c26182c65252198ae634e290bc5b11f9148562b98d2ea4273f1c37d45d58b6217526f4c4b1095a37a2908c5751975483e2b98d3699ab15e466a520d8d2e482e399886ca41329847e0516da2da110a903c4a30c8948162718712a407130c23791730891480601d84b1014947fe2af849690bf0b1c42f51fd80ba054a8fdd0570e9a02920d3c1ef0222069a8fcc31307a5419e833874aa133426405151f781320c6406c51f5824640628f9c7210e791fbe03287eea3e3018401b51ef81f2067404451ed8b8247ae37986cc8f3b0bec196879d0561) (ReplayFast.packedGroup 6 0x177aa41c5190d9952060a58271070151fe246829ca8fb42cc02d81e2a8f74a3c2ed469786521a5aa3cc42d0bbd51de26e84a4a8eb145ca2154738cee13e435254718502180aa37c231289551b62db85dea8d70d4c1c654658de65192a34c64d260d519e32685e2a8cb114430150b383be42cc0f15463803e00d4218546180aa0a6a8f5c6d10b6e47aaa2fc26b0bc551761948730a6131b5c2d993092761516e36d86d7178151661a986db0715222e92f888aa8af05cc1cc545589ba137c9f954538b66195c31654518c362d52a27d05b03c9513637e8b9f8db61b645cf4a25944a1254501544b861e0aeaa24c26b0bbd410e09e90430409499e3689266a88f0ff425253b3a7661292a22c6f3050e16dc2ff54438c0617fca20c4e308b550fe20585daa6b71bac9ad44a987fa12a2a1ec1710a8d50ee19c82969a7f16cc69f54398de6170c366543786a640a2a1ac05f086550ce0949016a86316f412d85dca85f1bc43664a5d96c215f452e53b38c9a4ecaa16c575152950ae5d6857517794e76327939c8e631cc437d54298aea3102a13ccf90aea32e265bccf70aea32daa12d2132539508e2ba8cbea8432db42ba8b5aa83f15ec540541d8a123472a0dc5730af23332a0cc5792829505e2b9857919a150562b98afe96bf15cc5af541383f63efaa08c3530f2e469a5afc57916bd503e2be8afaa81b2d6c2be8a58a81715e455154098af22c2254fc579153d501e41087f2a80b15ec52254038af22c0252bc5790af6295aa00c57916554ffe2bc8b60a7fb10fc30993fd0df91f5e3eb8864a7fb21b441b85f0a10f16bc36b9086a7f70d241f353f98de60e7a9ecc5b70de64f624ccc13713314fde1259025a04a3f02845c353211543161a590c4a7eb186494f53f38dc61c4a9f8c57d196d4fbe2bc8a9aa7db016405c53eb84964fa61a98370a577102495d53e789fa1a929f2c4df01b14f8e361856aa7c3016482953df956215f465f53dd988215f453e53db8c164a8a9ecc2870c054f5e0109052a7ab0d049e453d381ee414a9e8c40b0b914f3e26984df0d514f3626984a4a797100c26d84a4a7930994177502586a640929e3c6ed0d99181630286fca78b185430c8b56a787185430c8a90a7830ef4904492ba4be24aa9dfc0330042054a9dec6cf0e114eee28c8036a137426c37e53b9850e18029dbc4e70d294c2e2d986d726154ed63758606a767102c1fe85daa7071b5c9c19290a763183c95153af823a06c29d6d0250dfd4eae30a8696a75304542a35399867a4e62302c60510cd3f967f286cca74f146c36653a58dc6450a9d1c51b02de46ea4cbc139026e265a9d0c34305ed4e7e21f85f0a6234c447e0539d868a1aa29cdc2650bc52a4e549861515214e6613282f6a72f0c6c3555395a4be247218bc31b0d4d08de11b831705814e4e3718716a723045c0aa52ed8c124bb2875c0e921d5458e06f9162a1e7099c879504d83e24132857c115215d1d3e033874e90c3039443052ab8c164aaa888c0df22214b5e07492d69cbb493c72e520381d2480a9b5c6d926d54cc60229330a627019c98942db8e0e0b6a90dc60b243544060719100a71f0c4c82f513381c644ca42cc0ed10b10cc6075833090af01a442b535589824d52987c043261d4b4608e92d0a3a30ed48e8538d8c12474a918c0f72461451607b91449097037442551ad8c9246b2136c3b304d9402e0a391e08c7318e48054fcb862e3f2a9c5c08f0122463a9c4c4e5063603629c3c4e10a7645fa9c2c3cd2585432607990c8a707462437e53818d92180a9bfc5b90c9217729bec69b26f7482c37f53798d960e7a9bbc0f7016d4dd626f831b0c761a2238fd1750e3d4dce2ce91caa6e301740aa4a998ae62a629b7c6150c1e30a29b6cf971f4218a47aa536b8a1214d254cc57b0af22a629b4d3690ae615e45025369942615dc4ce53678dea1bcc22f53658c2e184430d8d3ea6c703d4170834ea6c316dc2fe45458dea15141cf4ca58c12185c30a8cac9947329c6528ca2a6a700ec9a94563824a158a9afc195091e4b329aec051022a06340a7535b8d9a21dc9acc5c3006d4d5e1fd90fca6ab0fd42568496a00708dc801535381ba426403a486183de06048248860a6a3013423985cf0849101e20383d2a63b0edc98e534f845e0a329a6c20f07620fa29a5ce711ade0a54734534985fe03bc349909ca68f023c08881ef20953fce7f98220a5571b5c2d792ab0df54d16305930aa6871d2c3c58252a223010c88853418f2609f299fc1c304094cf62b281b0a67707a407587eea4670ac43d19232a67348c4384533783ee14bc0b3416583ee059299ac32907bd40ee0f480e520754cce0e981aca61f07049875313812208a4390530f81be02923bac7610ee944460e091109da7010c06f8ed2a4bf497c987807100d64c4c6e2503b830240ea998c2cb014d4a563269294a65f21b437f532d8b0e4cae412876ca4bf4c3c038925ea6532044294472b8e5613c213dc22504f54c9e0e59052a64b0aac7dd53238eda20942c553218d964c7e3628546a0e30c0c83847af8f121eba98ec64f0e114c6e1d782f6a6331b6c98bd07b202d4c5639f90a0a62737342348dc2a623219c3dc9016a61f1194014801908614c362b292c4a6171be4984c80d10c900363f8906b0ed641b40068166a60f16dc2ee46058f72))) (q (q (ReplayFast.packedGroup 6 0x1b1c2b5856f081651da9e7c4dd094547b636991ec8cdf4f3c337863cab8f0eb489f55c5875a570e134913eab8312842b455bf80c2545aadec5ef0bd23e42addc3e5044156e60e581ad004a4602adbc3f9099201a404981ef0eba1d543ff90770e92125c15881a50151430e07790c2a1570fd402687268f6b018c855432f81de0cbc277880b0f6956d601e810b036e0394a9fc1a92a7e01daad9c4c907f2110aad8c10b03ce06a211fc2bd057208fc31e43e187c21c2287bc1f721ed56be07b84d320a6008425155ad8b7218faad5c66d0d4d56a6336863eab4f09cc14d55a58db240aaad1c7e7084956860d09598ab3f0ef4acc559d8212144c299427984f217ca77fceb71dfe372aacdc63b0949559e1a99566ab330d541d450e9a1d2005aacbc5090a613ea62358fa8ab2b1f2c1d355938dea4b7a905d20b0df556462978f3a9b3705fc0be8d9aab1f1b24360839ea5470d544064fc7a3a63f1c95151f3a3e601e2ac6c1c927c50e2e1ad83bd0715562e32783450d4d562682982f6ab0f48d41605399875e4e6296bc4c325ad45b60be916ca9d70ed4a755585875a46a2ac1c64d28bd52061da9480ab0319449cd533181c24cc212ec65104b9062e08a818aa5df019c977501d83ce407298ac0e526290036032800c800f001c00a84c908e245cc221516d83d25452427c475008201da002c18125ae11bc3b5884f002600148b6433586860cd406c557f80be3ff40a7557d8b82116aabdc6e30e260c849c9557980a202228e7c3b3239d55de37586870e2955d6a5387c6aae7176ca18928e978703f40438504976f2f0c2bc8bb6aae3195434a556f80be10c2ab6c21f2ac555ae53086faaad30d54ab3c12f2051466633b9198aacb0c5482f5563879e0362ab0c3cf0e2a0c54847555f843e0faaaaec5930b5551261b483670de64b742db94ad251e5124a7853a1815a4e82aadc05b00be0772aacc097013615baaabc16f073d5556265855f1ad5554e0b5839e8ceb0ce433a86aaaaa31bcc1439442aa9f0ec410b91a8a5d74bac622857918a155361559102927b15cc2bc893caa97178c2ee85bb0861492606e9248aa930e6414785dd2a8f1b24360839caa8b16f412d954384fe0902aa0c9430aea25e2a9fc7730e7954f60ca8398aa770ec410b81e4aa73066c14f50a58c9a4c1c2db82872a6609ac85255378b360362a9ac055053954ce379860284bb16f412e85dcaa6307940f0811723f954be02f8152aa5b0da480c552b8b7a3d0aa94c5190819520e37a9482a4ef0ed40f281e1028649da8f6c36123d90b3615582cca8533c7471b82c91ea94bae2b99428a5cb4b946ca92eb1add549e572857915c5549659c8579166d548e16283daa74f1bc49d35277812e00da7a1c64d0bb93c467a192771e1d397672e8f451c3e0b2c78855178136545aa90d4f12541538e5a18573168d51d63619474a9bf1804a6f8fe8835706aca71551f861e0af2950c5172541547618782b8aa370aac1d3551980c2176a880c047220134a608e8170999734746658d28aa2f0ff401b55158212059aa89c3190581102620484a2aa2305cc1cf54fb9e9e36d42358f50a9131b44a8786d129f652223ddc7bb06e11de618283a50ef1543e1b092a087430e841cc550da2924b24355550b8a3e06aca5c94770add52e62b4856b094a06ac7f5541da972507467f5509a79e41baa83c6f329e21b32a82c03d00ed20ce419862caa070feca79515ba2b6067aa80c39f29ff048436654fd88da11e46e254fb8dea4e9aa7cc6430ce20ae2a7bc5dd0d9216ec2de838129eb050c01b54f386c60d9401b54f186ce0da401b54ef9b0a14bc6ec451b8dea146c1b486cca9db40640f1416d82da0e62a75c147070553a6365839aa9cf046408d86cca9cb0da41cd420d841a036291cc1e3247247f24e2d19501b202b44e254e38a3e15aaa70c51d0949327e2b98c9ea73f00ac9cf54df8de217fa94bc5b1252d53768f281dea9b7182c30a8b8aa9b303dc8aa54d78d221caaa6ac27f073d2d665c7861716b1534e2d8862aa9a30a7c90e82989a8f18346a34ccb892a332a8d9c653236550661259418a99f15cca66c5791761532e27e86aaa75b092c997d3ad0d664cbaa64cb0d298f15d457d54c599fa15d465e54c3a95e0deaa60c50b0a123172a5fc41b297d2e062cb92a696e715cc5c04b6596ca15e45b9542196be50829cfc01b02a6494a908c57516d9334632b939e906320c42b99210906333442bc8cfa85a720c416954238ff6200a66accd50ae6508a66accd519fd52fe20c8c86a97b166438c54bba33a1c4aa5cc50b0a1e33d23bcc10b0ef152de37886cd26b317049ac54718b8651c2a5ad439006d4cbe99785d2a9671424a0851bfa37e1752a58c6d90db62f1aa57c25904ce00daa56c6f3050e17042268602a05f1bd481754ab8a3247b2a54d09709d9517630a945ca94f19cc95386a7219a1a92a52c7e10e8d4cbe417932ea943528437f523385f648caa08c6db282113362668496a9470d2c28086aaa9433f1c704481b8eb2206c2c3549f86a604dc1b9549d84860deaa4dc5b10c5920c63d58830a93334b42b98d04a50b0d4c1259284a92f01c417854958c1a474aa49d3eb15f552465df8a1502c233b2a47c295092152362028462a917077c0f0805702a5522628c825ea90f1bac38a548584d2) (ReplayFast.packedGroup 6 0xecc13082ee86b31674870412d86b204b41b9563d81f24872b1dc21d0aa958e638186acac6f182c51c4b83a9b62e0c3078b8482cf04240fb8166a3af06d497a43d9a3ae0f6283dc6db20f64fa2359c6b306e142f685e95b2ac6b03dcb19c4d30a0920a641485d0ac6315f4500562f8fd61f8ab16c4c31fb656ca97ac0e32b6612c497a562b851a0a5ab14c1f52a29213e074884eac4f12c48755625a33221aab11c6db2ad558862d09142ac3f323430a8c92ac3b183c5194a65956204dc532561b9a0e344c3048d0cac3319e4353559f8f96567ab0bc60f0c2a3402b0acd050c16342ab09c5010d5958461aa960f85560eaab06c64b0b7e18fab05cf3d1d720e247c056098a763fa2b03d4e7006d58161d783cd230d580e0ab856eac030eec1d355ff87b649e632a9278a14319ec2fe40e781ce4282afec67b27094c6e1328651263557ee13295f98ca21772ab2c4e52ac957de32686a4abdf1bac33d85fe99a3145c2044b898c2233421abc35706e52b5e56b8b3d05562e229fac70703c1410e08481e92085482e90993f49d9f57bc767920aabeb045c08d856aabe719ac8b855f183ba48c40ef55ef8382482a6ffc1c1036e37faaf6cf7b0bd63cc2a74c6c329d157ae06e8078abd31a242728716abcf0c6c16055e589aa118239ccfbb077a1ce2af1c28705313b46ab187169caf105c2e84e059c0a06f40db8e0c9c0b38140e08ed09bd737ac73281b91cad482e70581b71c053b3e0de8ece9dab07040de8ed4a21f482c34d420b81be0704987910f04154d0e02282cb26864cc2af0c5751495577e0888166abbb04440d442b78cfe0adc31f55db87620782aecd23505714c3626e930c9b97157c6e555d79d2614bc74555d58aae06c2ae8d235200d1ec63d8832c8e3f17ac38f535788fa4d5aae5c03b00ed56b62699446a8270074a09557586b60ea243fd2e910fd50561ca83ec8f3b089c162879ca82700cc2195341806a00cc1b58876a06b024417d82c5206942961a48504a0473cd41c48f7a9fff1fa43a84b05823a05ca580c05102a5232626d840308c5231e32691b8918b1924ad648c380ca019c1c747d3a6264d02374c64f0fa51b9e3b487230a225452372c5930ad514c609b92e2890b231446486e5161214c458386150c36183c5808af316061b442db86e70bbe096c135848515ba0a1c37994ad2892540401b44858dca2c242988b070c2a2c043078b030dce16dc2ef8243090a409456846e78dca2c242988b070c3655d457945318dca2c24a0a8afd0db21214568853115e618643098b01214a2c0a298c6e51612505457e86d9090a2b4446388c308ca1ba44d88b0515d63f0c433886510e2204440a87df0dce13f4811832307be07ec2d5858115f6142409b85330a6214a4814815b07e601342e7842506ae3ffa811c4fd0dca2c2486086ab0c9a2c04305867316051b9e3728b09282a2bf44d8848515a21b643738604960b121456886e516125754a0a8afd160a2c0432685e3048657447e14b058692121456886e516121ba44d8941515fa182c5818fc310ce1ee45828add050e572c14c4b058dca2c24305848515a22c1412682470b9a505457e8161090a2b441a986e516121b6446388c31f86491443287c1071e0c2413e8793282214442898720960b121456886e5204a2c22374c6e51612121456888c51192021c5828aeb06920a7c150824320462c0430586e916052c163728b092baa1214568941315ba40941218b0528ce2c02582c6e51612182c5818b0515f5504e2428ad1282a2bf43728b092baa021c7e188670f721b6446288c928262c043058b03050e0a74ae5c2432b95504e043864d2602560ca1885e30d921b042dd8037048605ac302839d02520eeca09819ea047021c326834923721ab414f831f09f2408aaeac6e5161255d657d840f282a2bf42428ad10e6a15444d847358a1204dc29487351f852c16aea8b01282a2bf428486e51612121456888c5119219cc3e395752946191c58285b128222b7414383d10c02113c06c55d5918a232485755d3841e0ec48d455d190ce1ee4ae5d08d15c550562a486e516122bcc30d8b070c322c0446488c50c262c0c857c64d2ae94296a348243252a422c8528adc902f090c81246e9850e409456e46e7826e2bea372cafb0e021b9c57e86e516061ba456e86d50d82121456885090aa6153c4d88af302c204dc308860d087e2c1c58085350c9a176c40b840f2651121624292731611121646288c9090a2c0c30586130c1e2c045798b0704d219349bf8fd5286210b4215928f15f615cc2bd8aff2a162912242d0af282a2c0430a8619160e2bcc24286758f8e13f433a83d2ab9353cc01b814106f9121646288c9075a0d249fd867329461aac27c80d9063a1804242829ea82b42bc56e86d3118a232413485b70bbe51a42ee840f160e1c1c30d8af3085a10aca798afb070204a47e08867102214a428385090d9a1bc457e50afa15e473458450af86c242bca0a8b02a15f0d8446288c90de60a1c1cd839f2b9e2c0430a8619160e2bcca5695cb04ce52bcae490aeab9f09a42db95cd86f61c1c2ee44578b82115c30155cb86f6572638394a6a82b2314464860b0c26183c5808af3160e09a49bf864d06fe17742f19431251e045c57d840b282951de326826928623f542ee837f0802017c0a080368817)) (q (ReplayFast.packedGroup 6 0x5ec47288bd114625f4194873911a525f604a80991e8a43ec714924f26a5228e06780c7069e1ce61db923a886749cc045891708662434480834111a61ce41559129131d1ce6191873890fb0aac39c43d9877a239404a802b003606d44af81550272379c1ec9016886749cc219808b0e0e1ab438388e51202245c067809b012a00ac00d8099012e24341e983bd10fa0bb41db8243117a41fc0d289790ada257c0aa85a70272379c730487d877a239404d801b0132234c4be824321da4fa44c787b7055641f47dd4433a4e6022c48b890111ca033c00d802d0866234c48683d3077a25f4121827327d258fc3db898f20fa5532219c09501323b32045c00724e649949264007813e49cc472890100c6026c04a808b0056006c451817110fa22f40a6812f0866392c73b8de51cf20444003487da4e6492c48b8901114600ac0b88da9121a0ef47568161226a25a2219c0630136025404580971d2a3b8c7018ee102b2001e0b083f901ba00ec238800723e50a4e2649242813f027c8e684330526157443e963f0132263c4c688d3130a24341558d7e930b10cc149855d11a658fc4c7890d0556368404a80991b190a4e43e809f086658fc06880cf013226148e68349067a263c4c6890d0d12264c46982ab0cae36f47b182930bd63cb24c2c9850866027c8e6887d1b120d04469898d2c7e263c04c828f052a363c6b049858866027c8e6887d1b120d04469963f131e19344c685dd0d8e55644bc8943092a26146c7c2ab1219261604d80991b760a4c4c24d89a39a2634b1f898f01a2033c06380950056006c04c80970d120d3c4c9826d0ca257ec132865711ca243417a83b7081622f40aa895f12f204e40d28e589aff3c9c2f58f5090fb027c9ec8432813f10cc04f887d24d216dc06783d32bf6033c06387c7069d35866dc85eb1b4921f6219809f10fa033c016828d24e626346d385eb1b8921f604a8d610ca24e6443e95fa9ac30a5406780c724d20d3c32685dd10fb1b0438080cf07a600b41468901122e24344c683bd2bd9175636485de855b381c6f5409f9b1610ccb1f809b012a022c04c809724d21754939887d1202263c48b9237121a36241de8d8f1b6e35846e98dc11afe0ab415582af01c213241fc81ef022256dc3ac904b092a415c04f81a89b13026404b8db91ba236422ead2730ba925f604a80991cb91f4e25b8f5a8bab58fc4c78901019e02640169269122e157446985d5051a0a44a348993065224341de82ab1e89175693489010baa2634334c5b70dd6180a2aec09501324962219c0cf005a10cc3349273120215744c6828d1b1649a42eac9172bda0ef4486455d92fa00ac0b892731146240404d80950bca362c2ae8323052a0a4c7be9269122e24341de87391ef63ab47158f311e2e0fe40ac87d28abb49cc4c1897d1b161f1c4c985e5005605c4480809b012a026404b8dab05860bb44868243052209841ad8f7d24d2239448b8371077a1ef47bd8edf1c563d34798882f0aba36242ea88469b572404469890d24d2245c1de83291ecd36a606783d29b17033c6c5497da4e6260c067897d131a021c496861713261f1c6c5d26907a52626362938092fb1834043892c8cd310cc8e686691b16264c3e3898d2252263c486897d05260d044c4497da39a362c4c986690f8e26344c1860d125a25f4469864f091e1ab24bed1cd1b16264c33487c7131a250c4869129131e025404c82ab12fa36361488f109313262415588d29b1719a48e689830dde18248df898c8cd3473404d80970cd2263414386012a661c4436385712a8119a64c1890d0c1a182449689932252263c33489890556234c6aec64f068243024c4c97d1285261604d80991ebe17ac795497d930600bc00d809912be10dc20d8f5d0bd63ca2334c09501320a4c14882ed11a60aac78844338866363433491cd0c53260c30686090c5119a68e6898c8c5324b4b238992886736346e280cf005a0a3404d8099086635746d28dad0c5236cc26483f90bce0c1c334897d130a2134895906b1312185c2224433886635762f5858da4e62632219c0cf005a0a3421992371af510ce067802d051a026c6d684c9012a357404b8d8b013236940348111086636c43888da90b4616946d78d9301c606e48264433812e362c0f7809b1b5a0fe4264802f003614bc2af858d103e41ac221846508d210cc6d546299b4a18a46d94d8987f2132423484b51b1211126d0c0991b6936362f28dc50dd642846c687c71b4249cc4c1898f1326185c8df92691b95461e1d791869b97260c6e58916a37f0a1c30186c90735372e4868069013602540458099012e24041a99237077a35846e98d8f1afe36dc26483f902220abc22287ed0e42011c02291be8fa70c0c11480450fa536863e392731306263c47292691326185c2f289171b96025c4868069013602540458099120248dc1de8d611ba6363c6bf8db709920fe408882ab055e111446987ed04c21c840228da09b970d8406780c7050e473c1a7829e9b1b4284939898f013602646da8dc71b1a18a46e74d8d8136371c04b8d8d24e61c449388dcb12f1428637585bf214137461d28dd0ac9300bc00d8436ac8f00bc00d84fd086e1242ae6c6c10d8a5732b22c26129d5590e0d6856ea41718649055641ac8215dc2b98a72ac8329d42bd8c10ac7f026404d910aa1c3) (q (ReplayFast.packedGroup 6 0x67a7adc5b1282114c61a9853110ce3f0a7acc6c90d820e6a7a6c65104ca4c1a7a5c4c503f2209a76ec0eb1db93d161d883ea9e5b014489e4009898a038c258855f03521dec82b87ff0e9a125c00480a49e570c54350834e996303b489c4ca5875a407a651cca3243632946584f2980b6545a117c22f1b793c8602084751b613c7e2a081729dc711bc6d84ee180e20364017845c9dbf0c54a4b4edd860241b2767c4df062a374a766c4c308ce438a755c5b90bc13a7e0c981729d1b07b49174e2582063892742c4dd0aca128a730c63b2bcd3976388839c9cb31dac3a0807a82d305a47f695b29c770d2c3444e2b8e261b0431e4dd583da3752714c4c7061a41b2712c3152109003600684429c3f00840444e15901613b2703c4672231003e185800e9c07120c7f44df78a5e11226f9c0e90f6937be27184629bdb03fc8934deb89820fd424c4623a80e188a6f4c39502f2379e08f94fe9bab131484e4dd380d603ec06c4dd1836a06b26e5c1eb05fe209a6e0c091060a41b26dec87723e136ee29e8b049b6f00fc6d84db3803a47ba6d8c0e900f136ae6d584449b5f03bc34984f29b57501c30f4da9832a204a17ac5650955003e2f4800f05e936962df840a801f000c00790449b43032c1e94d918b4a151a6c6c3b7015a07926c4c0d92332450c26b86a89aff0d2c35680fd054135861bd901f00ba053a52fc57719992906327834121c1268e76792608a7f14fc29b86cc9327472c7eb4985a69e0a824c1c98305920b146fb49839be60b1c74f497d87721c224afc95f12fa291c09b8a4092fb04bc0988ad292bf26cc4ca81391355253e9588dc2928737a4742493d927a3a3425a8dee927b12ec2568dec92730fcc8f3478d8b32450a3b1c7630f1924d603084368ea7017c0aa42f586161d4a153c2a705e924668538076922f1fbc00689058026110a481c9a3155604dc52f490188e21ce2472c0fd2af12376644857918f5231e2bc8ba2916f323c2b98c9c915727d42b989f6914711bc2338dd490674a4c21747d3a4be4e542bc89188f7715ec2be8cb88f13195427395f6811719342db86730dd6022c2fe409fa8d258aa011c0cf018e0a7404f829e800f001c0118617076a051c9294629a4d20d3a003c09b012e1e2409483d9247e1f4c3dd80072b4a18a42bc894a8fa724142bc89028f7723742bc88d88f130b3c04a80970f11008e16780228f573f048098fba8f4b496c45b4023812a025c011878983ba185a314c9032b4a24e230bd26b1155163604a809922390a9e00d802d054d0b3e16783d9927a253c2ba893485a3085c0a742cf8b4a49c2011c023012a00bc015801b005a053c93b8152854f0d04139409f84c20d3a003c00701a200bc04f854b0a9e116a04fc9430af2257a045c0d1005e19cc43586a509fa116a003c007013e022c1539273121a0d848e788d3131a01cc168963f04d2263c150914d05560c8c45e82cf0142250a168c08b131a027c0398628854f49a41539273122d0a9e1539273019e001c1ea808b005a0a3404f8073018e0a7414f826904c2260c3dd834e854f1634045d2730bca001c04f8073012a0264486808b12020a9c16891cf24d2234c6c58917077a15744c782ab07b2387a2aec09b01324b1a1ecc03b01ba026c04c8f5b22ee3d62168c6c50d9217f2153c09f00e6001c0458901121a17941b680cf0136025404c82a705864a0c1d9826104da245c1e982ed05ea260c1de83410c96264c4c789430c2e0f6416882af0fa50f664c180951c2a59242e78e3a85a3037401d95eb0e7a1e241278f1f22ee3c82153d2371202243403180cf018e026c04a8099012e49a44698d8b122e0ef43398993069e0ca476e8f451eea38a47bb8eab054e0a9426483f901ba00ec9a3408b921a0d8414391cf0c0254cc14f829d11a619542d685bf0646090c4c782cd055620cc3d24007a4e6001c045891705a20dd637983cd237d0b4604f927307b2234c47280070116245c486835500e6006c016898d0aba0d24150824304e658fc463898f0caa16cc15583cd1ca218b49fd884510920ec480887ab117a0dd40de82d08abb49cc4c683d911a6026448680d1019e026c04a89930c12260cb1f898f0d12195c1558f651c4a12dc4a143d9800e027c939808b122e01cc04a833d24ae4c6c14f899313060a1c304898c8117001c04f927300e6022c1ec83410aba260c41e87bb131920f6143829e87b3022c00383d9050e19cc30043d9a4e626341ec809f24e6022c03989830f771834b23892c87b349cc4c688d30b9658fc4c783d90646363c045868b013e0264167873908e23d4239cc03b0c4a57ac219c83d0e890b3e2d9809501320b3c71087a50bce20ca1ecc09f24e62634b1f898f0b66022c32688e500e6243415586a70caa18b44229011211a090c150408b87aa001c04f927300e6034406780c70132264c04588d3069e0ca41ec898d0c12260cb1f898f0d12195c6c78f4a87b3006c01686f3050e4b6cad3408ba4e6264c1ea80070116260c304898d050e54cc36395592a81022e32882650aba4c1c6c44007a4e6022c48b84331326239448080cf121a0f4c1de80070e720c8c1ed83d92b3e1f6a39cc3bd11ca0d4c04b873907b23b7239cc09501320ca446982ed048641fc0dd87ba800f027c939808b122e240448683bd019e0f4c2198993000e) (ReplayFast.packedGroup 6 0x1b2c91a82372bce17faadac67b240d441e0f39106a2e316fc8b850dd820243722eac2690ba949360f3924c9bef133c6fb48a388da228a861c4c7218519be323866ea94f00c4a5353a187624e82a3ac6c728e942de85b87c69ad713246b54db788f236da67cc6bb19f1381e2618e069e5b066c7964ecf81363b3a795c1031e5556c62df95ee856f170c15b55a981ba572a374c3450dd1569e01d95ea88af1bc422b559f836e56c2ab9c6472b51239624788e4aa9b072468c512d8c9244b2a9bc6ed2c41542e32395f2a9ef0ed4a7b550186d25402a7cc64729f14d1e0329346a94f0074a8554758a3a51d285bd0b7294d543e369950ea7ab19449ea543986ce50e2996d32d2a2926164c2829eaa0703cc8bd532781e64c9a3ecc05d0fb1441e06f9106a9ff07bcaef475b80ca07d43ad54dd8462401aa66c31b0c764632a5ac4831fae100c9b9845aa0cb038483280a2927311a449c53798d864de2981d3031f1933e636086c919f141561fd9054a96347c43e35497877a501a58ec161163952261d8834704260fbaa3cc64d2c25517e1448240a80f0d6c80a53e58aa605ca9ecc283050e1a22906d20d0df54f4e143839882bf08442d5415b82be056c82553c98da24bc29ddd135215221aa9ccc3d125854e062c993f29eef19441d7833d27913dce1d78f769eaf149c9554e399eae38e41638f7287430e840b8537b81b2167c8975365aa6e127c06c51718cf645c4322864b1f954d4e37795109d3b579c1764df589fa15524c1ce9d130637d298dc05f1ffa054a97bceef1d4a06046d352dd852e4b1e18e828ca51743440cf47c9879a1f22941d22f0e2d49de1b09488843308649294eab8c923aaa935c35b0f2d3ffe26184ee8d67011c2118fff0149174e125882b0f721acc2e952659eb217fa930cf0d1e2e0e24750525b891a10ba66dccdb0af23412929c34707dd00162618004a49f07a4102469f8d3e1c22926c1832b69492e097813714f91ade2d786dd0d6d490e07f95baa47f1bac2cc92378d0a1c4a917c3e907ce559438a521b80e2540a74ec09d13063a741658ea69e2302741638f10a3ff101422d51fb803e00c40a751f1863a0f4a8f6c0cb04412d4e5a98b4d08362d3a21ac05f08693c4e16582c71e25240e48191ed026204e44e351ed942e04bc5b851bd81e602da89ec6eb0e2d43968728716a273134c251511d861237ca88bc4cb23fd424677184c325ed420e0f0805703bd078e02e805903c50a4e0498292a05f0aaca294edb82364eea6a3c36123da52d26a1c05727a5346608b81b099f3101422f4ca389be4b1264ecca326ca327430c86131a7932769b28c9d1a85330604382a0993b172c9b28d46992f011c06f81b923f606a2472c19b11c90b4e16985d298e746942ef4c678cda1c5260ec3bd03fe588a19cc3392c312f4eab99431234a4a3ca2f4bc78c9e0d1435646718ce2445a2eac5d520612de61d68382962f16dca3c4ab386c205241bf46af83fe4aca1b9c6d90d5e21ac1b98b790db62f1c36a87150dae345c143896b1566287c805913c95670d841cf81b3162e1b4c60e817b02e600c4a808115200e16fc8f08d1915660aac4b1cedb037e39ba1b9c6af10d61b6436b8d170db62f1ca228d15050e1b5438a83cd18ba1c4c4b189610b320f4406c83bb06e6287c5e98c97010a528c3e78615275a4cbc58b8243067e0a6a5e9c96312c218649d692b3162e07fc4e28ab286e71abc43586d90db62f1c36a87150dae345ca228d150e26258c4b0859907a2036410d808306e604a40cf81b30aa2325c675861902724eb45598b17174f0edc0ef43738db61b64357886b178e1b54389896312c2166438a83d101b2020c1e68c5d0dae345c14383bb0d620dcc3dc87db21060f6a58ec6ff030a1dbc4374abf8bba2af6383913e945b0d8481743a59f023d541d28ee692e7114496d496b8766098489f47c9875a0d84ae3909107cd1abe88e87c912d619cc35787ce92e30f3489a46af8d0a1a1c36c86db0d5e25d44b98d1917aa165c89a929b0776319c2a68a2d0dfe4acc43881fb03fe1f7c2d58abf07b631cc1948b1c8d5f1b6c3578971157a53345de4abd8b2e4a6c97549718d5e1b6436d8bc718ba0f347be913c92df0aac7aa46af8caa1abc273937b0d291abe32a896f0b2e1b6435786ff10ce21b442187330c561a542578cc092df1b5438b85ab077625ba4b5c7c9223a1b6436b86db17a6345c2cb913525360eec1908c6512d61a2426c85ab12df07ec959496b8dae1b6468b859719f225bc4b8896b2c491f2636c86d7000e1f243e786730cf219dc4b78d170b2e33e406c896b8a062af23e4c6d90dae186c64e86d50c2a1f2496e896a8f931a14343861b0c2a001c36c86d5174e44e42cb87111a2a325ca2487c8974f1b6ca588549174d44e689c8fc5235731f48a1c579191544e68cf9139227b2acc2be8cc0a2731524645857b1519327668b85491939447636b867b223a33e255ec57b0b56085455e511d8dae333e2bc8ccea1db00cc010814ca1c7438c098813714c5438e557812f16e94276098813714b5421604d806f063e4f9282bc09b09ba0362822c70707cd404e75a8e7b02fe37227bec3b123553dde1a283e69eeb193c282422f80de08ba7b3c3b306ca050c8de4f658caa23127b1c64b0c793d7e325960d05de19549454f5da9ba))))) (q (q (q (ReplayFast.packedGroup 6 0x21b4399893b0a924b84267858110f601b4037806b25ee11944a385ab0a5e139c27e8d7d1d2e256475c80e503fa1c940078698927701b40358fc110ca205436d8eff0a92251c2c98161129a143c29948f7acc6241c036806b0fa601bc49d8eff12c20e642a488f692c3241c035806d12763bfc069870f25be0f4a47bc8f50b261bf42b9896110ca23dc284816124f524ee0bd80250032241c974814f2cc2160497386d300de1c2449d836126a524ee06980290032009c2b99665127652e42b483d30c621c6249dc5791275599636190e4acc749ccb2f4907a4e6241cb2fc95d0af225028cbc57921d5241eb2f812903f624448cb96610db61bf4437876f030a05849e08906acc315243e9519783f62444037806d232e23bc2bc88e8acbf03240bd8221076a47841be85a50d8a43928cbc39925be0eec36a9196929f01b4035894eacbb1bbc96f565b89ce443ab2cc3bb00de01b4b0553b58cae1a52489c07100de16fc33d93b48ba316bc30485d0922324444895657881e14a2488c579122129061518a4091eb1b6436d88f49f53558c9414ddf9146377c7d48fb0acab18f4321831b2bb1572e18c95ca91474be44518dd8aca7049485944e98cb213a434a54538cae514c34a5651806600948f090f3227d593e258884aac5f2e9c868559b812e03627b7cf6f1c6603bc7134f6f81c2038c7b755879c6e0704780491789b633447f440118976011c23383f31d9a58bc212400d922e004400645618ac2137420444d189a21122333c4c706021a4433341698a5e05a284bc4c1096213b484b80a69c47024404680931c4549fe93f8aaeaaab1fb43f284269d8b3b1476084cb1d853b1626784c91d8931462878c50a9df1b3463bc51f18ed4e261088ba698ef147401b4c3797ce31dc1de8c36a4ff2a64867c57d19793c861fe88c509493a06263869109e539ce07f83e3069d39a637d886710864834162862c8f3b1b5c32b93db23123f1c906886d0f3a1ccc07786949cbf20ac421929d09664a42729c0cb0b26378620387189a9708a418182b290eb53bc6f0482380f2569c01e8de490130ecc93f471f89be566a255ce0722f24562185c09927110bc62558e7d1cf60c2c24382f08acf023c43a42f180e213142328d6f01d2159c73880ff08fe39fc73a80071e421d1440584ef0d1a3a0418a82f08acf35bc0748567100a4204790847f1ce9159e262846509de1a4c73f430b9cf613142328e77101235bc074830b1ce20bf438f8e7e861703a4262846509da019c4028803100241ac3fd85670a5614bc7258e9f00560474729808f03e6209c17c830b1bda3a0426f95551cf1159e23285670891202673b8e7b098a39cc3f6906b0fca20140398465091a39d473f83f326a24d2c34980ef09dd12ae73e8e7b098a119472f80ed09da2014401906b21021fec25582f906060bf41858e6f1ce23a044048e771a9639a44118d6f1ce7123473a85671d99352e11882d5057653343138e7907f21262411c03f21d520261858e81061239cc17e8e71060639bc232807109c6121c6b791f701ea569c6f244ab9cf639f426284651cbe03b42768801103a2024411880520d607b40338e8d104e39e42558e811cfe17a434686668957023c72980911cde004473e8e5f03da39ec26284651a9612ac73b84450acf17ac73f44ab863618ec25585570ace161c29588c90bf6561a746c4c101da3a34867564d8196035c8ea5453895a18aa78acf150df146269d8918928a5592e0f681f71d35581e03580512c0d59262be85791515591e52385791489502e7d095bd1e794f7ea0593deac47438c4d381391395502e2bd940aab331c54ab28716a9c73fb4a7f547b807a03940c18074a85b024417d906c9c4302440468e20a737039406e8e0ea45f4a6c1e6922e84df1944137825d251d4b8e2c992a6a347090c8464e578c1a16bc72b50e78dde164c38b509d87a255da816d1ff0c0d29fe383834104ca4dfc53f86a69d3b15dc5be4a7f876e1c1c132939b0872097453f4c458dda0fec902845c8d631ac497147878e3a1e1c1294b7784ca0d04a3386a704ba4dfc21c8a7fa2fa3a72532c7a105d909be13785da94b715cc56149cd806600840aa499f94ca15dc2be8c4484df469413785e28f9b0974a3d41a58a9a06923a9c59721cd098e12b8263006d08ee7fe8752834b08ec2a4854b139a0edc1d9899f14b615ec0d283bb2269069653f8a13143a27644fa81a50b2e56643e6901110d2425481686ff1206186c9538a1a94ff07fc09787db14fb15dc67f47db87ba1f6c3ee87b910d2468a52dc57b169e2ddc4e186ed0b2e1c5c0ff83bb2566186c3098b75254e2dc24cfc9cd076e0ecc4cf8a5b0ae629624cfc3b30a960edc4e6899f14eb50b4553499f8ae62b0c4cf8a7506e64274815423b939a0edc1d983af14ca538c2bd8c5113ce2fac09786ed0b2e1c5c1aa81a5212a0eec11d4a6594fe15cc53e49cd876e0d624d4c9a914ca04c40978b76935328744d481391399588660c860f18294f161de957496b34f145ac56199cce366c74d55ef8e0e1784755840a86b3145c382859d06b257ccaf7430586120c14793561385f6218aaf9d2b50ad157be28b937322c24f1aaefd5df253157ae0d69372abbf14f48b291caab971b1435f86cb2b0d4f0e9e18ac8a40b168490255bb823e05e2adbc6c90d8a) (ReplayFast.packedGroup 6 0x22d616095e706321c52457c3bd21f522a6007922e914b016c86448a38b3240f23e4c6ef0f9122861aa94250a4e409a44fc2872b61226e29d860088130c6411f84092ba10b4689582d12ae522660ac88890d49225e36b85af06b64d12445c00f0c8e19b43528159225238ac31e90cd0d82319a444c00f0dde4b0c8668712910b003c377922e9107003c37592a5247e1c5c32a8321276e467a3e9cbf50af22fda3cccfd722e1102636184090ac244ba39ac57d0aee31f2392c72518fa15cc63c47258aea450a31bc5791511171e2bc8c848a1b3254a5f8ca68957003c63b95c1006d111e2c986c70d8215a431b83c68793003c2e343c78b261c4a169c00f29850b462e293ce82bb0a8c7b241598c8e56aa06ac5550dda472c694929881a719ec95240c9879a4d3205fc64b0e1101c60f5920d221e0c3426380ed079101be0e4822080db14bc255406b801e052ca7a4029820642d2013c11502e500966f38172801f49cc00740198b662e22007c0290032009c21b801901aa0094007815300de01ac134829c801f003c16983b112f60cf40648019289e003c10b82d2804f0574232897b001e0cf4069807100de01b4035802705a21c9439a83c702b23ac47528d7d1d723abc1f985eb0082111c48982bb1d5241c43cc904f0faa1cec22280bf00f1111e4bd850d13150566038815d00d60b4439a849109ce003c2ea806f02b237346e18dc51b4e17ac1f9844712761f4a223c06b00de369c0388dc502ba11944bd800f067a034c0138161088e1fcc81f9071057236d20acc06b0e6a003c169806f00da056410b92f682b31cd40ae800f05a2175403580710922139c0c0893b0fa605640b082d31efa25ec39a815d08ca003c19e80d3004e0f8c4a792e11e0201041f985eb088e1fb498982b91de91f4e4bd800f06920c8c47f88f911fa18549be43c7801e0b4c1d8897b067a0f54069806f00da01ac01383831d423c346cf82b903023c3c77583e303923c5c93083c71dad1cd60ae800f05a225ec1a480d5064601c403588a1113e228c39a86db2cb6124239ac0d512762222392c06f00d6090c14e46998b5e4ec4433882b24d6148c6b442d180320354012815305a6003c037806b053a090c168821725d10b4600780d51142221481282d082bb03540ae888a85a34b64444415d85a624ac007821701aa01b4012801925d204a40a985552b2614ac92f92e1272a239c7e0857310ce21bc49288110ede163c0ae82d085a70b4c2a4896085a725ec007833d01aa01bc036802500320b4c0a686990fa64ba41f1839911ea1cd445f872511951cd634c806d00de003c4bd8019004a0354169814d0fa64ba41f1839900d616a480980c9067a02c49578de51106028425d88a5116a1cd44574883926e235c474853112611f4e34c80d505a6003c96c88970db21f4c444487f8c2a4eb23e9c88506a64abc81447258e4a229429888ae8e4b559c2bd88da8d33006401280d505a60534064897b001e0cf405888a111a222ec471812f0fa63792169c97b001e0d2406a807100de01b434c8ca5236e46bc4c482d3114226444b288ff13024ba40b0872507c6596475e42d392f6003c1d68699070601bc03891af1312458412191b7194a23d428682d307c63e04b2c88f921be23ea169c97b001e0cf406a832325d221fc4418899113616bc1698ed5038a399a451c0d512f6003c1a4889f00de01ac30a829d04d222623e9c0a112811a6606a80250032053a06ad65f0aa20352286c269001e0d2428689090fa614363058615130d03562a688e11276003c34c897b064601c4037806b005225741a4829d04d250d4493850d10da1ccc06a891d12b2228c34d40d581aa0324038806b115214146ef492784d224a430d8615124d3a5e1d6897f843a0fa2494c00f069224a430c8909801e0d24134897e91c3003c74b8551043a15342d5895d0252003c96c859311ea4e548d387b90ae6238484a89089d2f25ec00780d501921544852497b80de01ac14f4961a4be2474454c57b11512576007806d00d608740cf494d876241d24a3c1372055143647a86f882bb057475b81ed03090b46007806d00d6009400c850d1cfa0b4477f450d899e143234cc00f00da01ac107869892774b64007491183424f12483c6570d2d23de261844291df0c9c43dc60f10f514362b98587103e41ac88c84430a1a14a246fc58f253123562c990e4912709a49bf488f877a548c7dd487b8dae195c90647d38c1e25ea392c6150c12262a09ac0bb00ed003e0078135112615443e94699828e067a178c1ed040904d600787d30af21544447400f8fa649cc488807100da01ac012801902f6003c34c815325ca16a42d28549026a238c4b281371c9639dc2978e7c826b01b4035801902f600940a9854925ca169403781350e4a04dc736857905e11c96035806d003205ec012815325ca07ec0378724826b01b4035801902f600940a990130a92119403886db1f82219c43287b9102a527c46f850902c214cc7588d7d1c96133c09a91968d33003c0bd87d308ca2444038806f00da01ac01280190d32236c0a9887b25ca07ec2d485492026251c7e1886710e21ee43ef83dd07760e64477901702c20f040998eb11afa3a94261911c8e4b235446f83991f860eec5304699a4e62572007c7d31222241cb3188f7001e5974477400f9f82)) (q (ReplayFast.packedGroup 6 0x44ac5be857306e52df68a1857316f9450e4a38573184144be41a955ca25715e450350fb8762085c1f483cb07de0d1c41a90fb01b144762bc8c46a1f7113c81e88e7277143cea3a90e98b2215a481e849b093e4f32474c6f320160ed41b0800723c2594489f828711d20e7c22b8172a1bf1a1c34280d8a1bb0a1c1cc86f329ca46fc22881728a87150c36650cda19652b414386f301020214495839b073e0f4489350cb889e1a149dc50b186c2329485890c9822a0e7a863d533080a5542862d5012a2142fe1439464a16b09fc12c829c9567099c55950b1924e571a857cd01215315ec5624c858c2a32142bc961e9b133624a1750a58a32329a84dc21f24a5423e08b814ea0eb3d14191910ea0e3405c5b2504382fa410a827c365209d41861d693faa0bf08741f650578af22d32827c21103ca4c7483990d122b616aa7a2c2171e8918de31b87248cff10bc206467d8cfa19fc06c4a8d807e40ea168c66d0c8e0b4463347358e6a2a32204c2ab29350b4620482d0a07f20ac704502dabd21c52546ca8d0aea2a22809c0250731403e6ac81c325653f9e155862e8f8b16743e24d7d9d6a3ac46be8eb301d245da7cecf911c6e3e747cd8eb900da3e227cac0cd04413abe1f18eae9f0b3e547c284b1095a38b27c2cf85097638c27cace331f2a12d47c34fc585f63c9a7d4c3cd1b16261a2d0c6ed0b4248da7b2c3b11109160e80c95da84030ca47e188710fbe0f6c43288150f821b6484d820103fa143c1a9902502c20efc98482450a660e3c2c1885a8e370d3c18983150e353c5e14e8f1705313ca614e829900aa3c5e07d80889ba70a646e9829c9e1f1b1c365902c9dff3f8496681e482d307dc08481689dd735a447f90bf01b13b6e76d955f12c9266609889989db70d344508965297926fe1a389be9daf087c06c430b81ea02da007c00f06153b56007959a9da3003c7d44ebd801e53ba63bc00f18ed1f6600787d89d5f003cacc4263801e098a137c00f04dd1f3600787cc9d53003c9dd4ea1801e4d92733c00f21b938ae007937a9c4b003c9414de7801e4312639c00f18e5377e00794769b7b003c82b4d89801e3b6a6b4c00f233d351e0079358994f003ca5b4c95801e351a338c00f0ce132260079060990f003c7944c7f801e36f263ec00f2b7d31ee0078e2497c7003c8544bd3801e36225c4c00f2a0d271600791a4937f003c8634991801e3b424c5c00f215d26260079624866b003c19a4987801e558a4c0c00f2ad925ee00795c892cb003c8cc4961801e55924aec00f17a50836007820c92b3003ca7b494f801e545a4a0c00f2a4124ee0079276926f003ca5d4931801e53ca495c00f29e124a600789c4924f003ca574925801e4d6a490c00f251d247e00790b0923b003c82f491b801e47da489c00f271d2426007918091ff003c8ca48fd801e467247dc00f230923e600790ca91d3003c87948e7801e3f9a450c00f201d097e007825e81b3003c06c4835801e3f1201bc00f006d1f4e32790b68f87210c41a4725951615f463c4131827204c44df46b7883627ca0d1d27303451a8e2c986e529c215b20d1c1a30fa61c9435b8c8d18f259243518c792c92325461d8699192224842c987c3254e206498e8c8f174a2bd41ad83bd27b60aac45046b78d6e18da450d59510cd1ade39281a30d6e1a8e00783b10b26380481e87c30e121a8c28184fb2ac6423a35bc6b70c6d225e2bc8c388a6b19b43ca87130d8214d23e2c6ed2bbd18de2bd86368e6f46841e346b78d6e068c3e987250b264a9c46b87370f8a15e46438c7b169a320c64086d90c16228240cc00f0dde52ea3e2c00f1c02164c37694ba8f87003c70085930d7252ea39bc8d703461c942c992a70fa6239c3708579190e31ec6408ba30a12225a370c75322691ade39281a30d3319b42c983c7088e1e5429ac6ef23be55ca20fd5d71c9d068e474842f0d321b8c3e987250b2638049c085530a961c5c94d8177077623ec48f891b191a31e464489f5174a23e40d18a8a845b455c2b641a38dc20d6c0b085931d6e3abc80a8411083e1f0c3e287370f96206446d9575074e14d493586b7034608b426790e891f7164c70093810af615e454488f9801e40f4712894c91eb171c64948e98d321b8c392859311c7473487248db8a0e1ad45f186e48d37148c935457f86b64f141de9245203a0f7408881bb03521dc42bf46998d32325464988db0c2a31e447187250b264a6c5d286db0df221b439996490762085c81e84e70d360c8c1f746998b8e1c9447185932536380446d87d311ea18542bd857917461a6454448e391b61f4c39288e31876324c63c8c952c92164c30a892111d22d3c9d686ff15ea219c43683b710561ccc4418c8f1cbe174464884b90c961a5438486550d720f1a474c593192a24841da88e7174a0ef47e0920910ce21b40fd87cb0e664f1444181a101aa051c0ef48e38b8e1c94700859311b61f4c47a861511d215ec2bc8a8918722d344718ba3275a1bbc5798717076e0eec37f8d592566219c09481fb0f9656840ef48f58af2321a474ce010b2615ec2bc8a8911c62e8c473c6ef20160f1c2aa851722ba4ad4a8748e38c2a1a6636d86fb10da1ccc44186991901238600786eb247e3b4246dcc8d11af15e463f48d19f7a4cd4465c4e7232522fe36286c906c622ee63390072ae5) (q (ReplayFast.packedGroup 6 0x1c957870711520f2c3288a611cba235c1b6913510d6165c1e8854d0d12033426c84df0b361c6c2d590191f2a4b64135905b24714b660038c730e5e0a82957ca610796001c2ed85e30b7647dc94cc86b0b2e4b249d1528f8c1e186c61f4e5d8dde001c32695372602560c6f386c90b762714353950d02de39749d151a787a219e49614a6187961b442db851b000e262c3778287288a3d3422b8687234e47dc383946d086222a45308f2b1fba2e2e2cb85aa96af2d5c307945096af2d5c3098b8aa51b0684b0852838afa338255fcab3000e09a48d88abf0282271293dc70712b949de63b8568a4cb0d84134914d1531498619e894ca4a7286c55ec57914191f6e55e87da91af1bd436880070b7219249bf912d11ae57eca189209a3ee31f41ff9654841b001c03f829d050608328fbc26b04b600da8d3c00722874c1ca18826b006d346e2b98d1aa163046ca9747cd8ca21f327b9c6c90d82271408a83a29ccf523ca334d2b876a1c2265cc3e50b551eee31b86130f752f1e2b48a5d8c6e2a643099426927701ac8f048d78da216e428d489985760c3c9cb47db86c209a47ea85dd06fe16ecab7425f84be16ec49d45c1ab162f1c7338f728a030d2421c43cb800e0f2c2e090b10dde22643c68d2b11ae357427e85511bce1404355896519721f6c40c85930e22335c36b9261196e2d7c8a1912a8fb7021427e96390dde482408281fb0b4a1c5c1dd91f724a626843ed8a5c9973235c2e083cb0dde1e3469584fd000e379c35585010aa2469c40c85930e2232e4930c3612ca205cc1ce4cb98c1632e42bc9426a4bf33bc2b98d169973182c6628cb914122df45b1525386c2358480f9237a01a539a695c3cb0b82001c435859711fa15240d187c50c32184c6958577158948beaf293771c5d48368bb8aa8a4134a3486880b701721244a5180211bdd2aa69f88aa8a3ef507c62951cb8af228228dfcc55235f15e462451a78c16170464685c10c1646962bd919f8af22a72646c7bb1555235e8cf91a50c26323430988d6a34b17048cf8cd79a0231b62bc8cd6987b31b43098c3ca33f18642e0860b191e46762bc8c80a3272d8c2bc8b709133001c323866d113114060038707193e0ce42808bd2a1f7403428d4ab799de15ec55b50b1879a42c2879c01d20b542c61e580070692431c85883ed20be136408084fd01b20c7ca6850dda106416caed50cd806a0ae2863d0450d4d08fe11f8640a163327c1f350799342092c4af428b8de60e6c1ce828b2559327e38386ac99370f4406c4c85a9ce0e025bdc7070d4d2d661b08173022a0df255cc3fb28812a4e8cd80d894c718042ff84e12af9226e28184fb01b108361068145033d17061e585c1050e19cc44d92a694c30184a3045c18b820f2a52bc6f70aa9269e52b940c92c758c44ce45c1850e1bcc0038673254e1f1c1e885ff0c021704270845b29460362474c4d523fd0f2e1e58a610c3215240d143cb8dee0f2c53086150c16342c2e6c57919d10f2e47485cd07960a1c3798a610c2a464c369836112d60e6c1cf8b0502e6009401881150b7e401c4b1857b1831258e4b1857b16260aac68748e98b9a298437b82870de6456c003855116b21b4c1b08ab31a8e431a2e6ca610c2a1f3c30c836d0b9a326c2a890788b9b0f2c53086150f9e1734097861516fa40ac60c45cd990a298430a83cb0af6286a1e5c2870de6298430a86190dee001c2e689a7079623a49e18a63295a42c2474c00711d243ec5ac49a7957243ec64d43cb879617345308615134e298430c800721f6068a1e5c5cd14c2186437b855115260f2c1438a610c2a186400390fb129a0d1cb0f80d921e6327a2e6ca610c2a18642e68ab91936154430a8a2711d22dec3e78cf3026e1bf4302902910ce173c35a93288b9b298430a8007190a17349e18a871f8621c43ef90dd07760f6c19190cd1079269e4d38b7d155d17362e68a6111d21854897cb7513ff15e45b345cd94c2185430c85cd13fe324c5bec509026e1b647e1886710222df22e6c6d90c2a001c7e1886710ca1ee48ce923f213a23fc003909d225e306467e850f0b9946767e1886710221ee443286d90c2a14242e68b7d026e27825becb7d0c0932162a88a610c3232122e6d08d0b9a4a8a8ccd29b09ca4e128cbc3cd25364e141f68c2109ca465618a80d8a32715ec5ba507999e62dec5138947183d2df62e78528956b086c5f14a6194c21bdc8c08ab516fa41e28c0c54919392ad630d81a30a92298655a8a6120f32b242bd8d04956b183c55a8a6120f22b121e5c3cb066e417a83cc6f70afa33a268ac21f18430d1c1f64ab58c36068c53091951842345455a4c21a326298430d81a3232a1bcc143923f1536001c6108e9d06c20e6c1cf9353219a2c1408a883d053a41e448989a298431b648c095690aee308254dcabb0aea2a6a8cad09d247e1bcc00383c70b2644bc38b891317c6021441e51938c3646162a881a29a2b15dc68a4c958de60a1c8ad86d3156632528c0c577145145c63799170a2ef15ec9f7517186260c54932515b86d2554a530c00716fa3d948ad8d21000e1bdc7b28c6f193a52643778a60a2b72df43078d1f0dee32748ad8d2b0dee15d4674515b8c1e31b4377800714c3164c38b83bb07a244bc7e181fb14c12df666d861b000e23a491f909d034623fc2a8912f196e) (ReplayFast.packedGroup 6 0x326637b946d260e3ff45fe802107fa31fe10b94eb129a476c2aa93f522ba40625c2cc7f20ae2e1463f857919321b6c81286fd10ce21c43e587df15e630e44478bf4993301fc5d14c7f970a326430d8a6500fe15e43e786fd10ce21c43e587df177240946268b07111e302a5c2cb8520ae336c5c283cb00fe31fc1219025118d31fe3758c7e99b72e1431b4c7f8da231fca364b85970a3266532861b13fd31fe9a08bfd886255bc02d953a970b186c532807f17fa090c5c24bfd978e0ec430d86eb14ca0f2c03f8007260e15cc91f87cf2ac215e45dc8cd3286e164c0948eea978f186c5328abe970b409457cc57917712afe2bd8579154129fe0cf855494cb0f2c003898a8797068c30c861b19b60f2c375807f0ce61f1c9538a63063a52c40038349131323ec35548698a123d6a3eec6d323a20ed40a3904f29d51a3e15587aa8a370e645df43cb80fe001c1e586e10de20eb42d084579c4a3b441a3898107dd0f2e0d1861b0c3201fc2a68b81146634145c28bdd045f1b6c117439da23a314a1ccc57917650e460be9244845f0d4c92e420d9862184c5fe407f8dde0f2c368800700fe16e4324937f225a57eca18826b041a00cc1b486cd1d7a04841ce90071311083632485b90da2482203fc3cb00fe09a4377836106fe2afc8a695c30e0e3f5402f814f022a0e740038c7f07a247ec28d8c7724ca1f72092c6130c1e2be203fcc7f08ae1bbc1e5800700fe2f1c106826504d6096c53f839914ca0eec1e8883518ee21a49758c9910e21f7c1ed83dd03f616ac2cc871101b2021408280b9036a07ec3688385000e0a7c1c88395291a12442eb822f29ce1b3497281251b9e1a3c68d8a1a9b9f373c75d88611dd131de2c983c718ee460c2b44a658dde115c03f87170b260f2c5e38c7f205a0a0c85f8007041a09ac53280cb04ca169482d81dd1cb942fe58288d7aa5a0e8a1ccc6ef0da246641e6938507324f6446b486987760c8c739955d10d13efe36385932be60f1a7b9c5790aea2c3272eca990fbb509c307927e841b29fc0038c7f07962f1c10683d1106a0f3403f87dd2b021234150833f01b216642d582211c770edc9e447dd88ae31fc1e58bc7041a0f3453f800707a220d41dd86ef1c76021424680d9069e177c2cc82990d8e1c4c84285ab0ad207ec97587dd07b938ee63f83cb178e083453f800707a220d415083231ce6557463f83cd0776115c434d2eb07b61f763ee886919333f0c20686fc94ff01fc22b8a56841b1bbc38b8715205a16649ec820c91af3d6401243998dde235c1cc4a658da247f47b994e694bb23e41f6460594ca0a82206c6d724bd083618a829882d729fc9ea408395ea184c588407f8aa20f2c03f8bc704d6090c63f86ef0da2001c64c816b0bae17648a591b5252610341dd83cd07a20e4c72e8605010603642cc871309b20832206cc7f07962f1c377902d25320a0ca9e416b98fe0f2c5e38c9900fe09ac12184570dde001c71d83bb079a42fc20689c502d6456c1488604881b42fc1e5807f04ca2f1c63f845704d638ec1e683d10776096c37786d1000e176c383840d072605ac75e901921662972206c3cb178e326412d826b0486115c37780070c0a020c14880d926f21664389922909be10348ad8fea8c0b2d5c0cf81fb04223efc302928f150e04e462c50bf879601fc5e38c7f1932090c72ec1290c0b18145ab4c9988ae1f3c36c86d70c36326271dc6ef000e1c5c816859323c6129c141839b1eb253a4206892a978f1bbc00388a9a34e1e3409fd23901b101fe2a883cb217e31fc377800711521b1c2dd91bb050640b41e6839500fe04fc8cb80d90b321c4c26c84df041b057c5e3413fa17e397203fc3cb0dde31fc85f88a923760a0c81683950b761b2436380070bc61c1c328807f138a04fc04190d123de066c06c812703ca16642d593cd22ad04fe37783cb217e31fc45491bb050640b41ca85e30ca2001c03f89c5079a0a841a78e73019a38ec0cf83c7027e297203fc3cb217e31fc37788a923760a0c81683cd0bc619441ca807f05420d3c0668e3b041a0f1c52e52af9bde44ec38952998dde40b438a8283062a0a7a8ddc00722b60a7403f89c4a32f0cfc04182a091531bbc36880072bf617742ef87071152465c14e829901060d3c18a83d10e29465e3778283205a0e541c888771cb942fe326851b8a3619dc8d380071afe036263fc00708ae31fc1e590bf0b6e1bbc36882872892431285fc45714ae31fe1e594450d0e1a1400380d90dde0a1c96d898b0b6e1b4410d80831ba6540441e919723ee4d8c42894ad07f655742ed901927ea18dc54c861b24fd2626462910b0d02128a444d4e7029d1f6e02c805d03c91c6e2db92db07f6510a28dc0070d4a222435344578a36115c1e5871b0fb609a42a48b568fb7152428d845707961c6c3ed8b568a3726241e5445787961b4400385b7050e146c85f845723ee51b4a9a84308e37152438d4c45869651e2530c6ef0746235e141902c8e370f2c46b8a6106da1bbc36880070e3644d443589710b2e31141e893a30a9a54bc4c4868909b2137c8ae90192532096c8fb8c7f0a320e4c8dd52998a9a4a648dd86c7236a57ec38385ab28fa3e5294cc3951e5126260039537131248e66f3850308713976218956f00aa067c14e82a105063f7238dca610e3600cc94c471b8dde)))) (q (q (ReplayFast.packedGroup 6 0x4c1c58b91db03ca576c614c11702a51f6ea9887db182b0b848ec4c07815e01fc4ff8af9015e08bc9294c058a5215e42848cc8958f46dc81885d523f60d944904a819a42182c6924a77ac6e28ca536c0330949115e375923f08ad29362bd8a6d158e2934540868f14ed09c61388b1697c310ac4984b7984ce05245bc46698cd2269a5bbc57d16a32ddc5f04a5f953615f452f46698cd22fdc3078a7a8cd32d44041807f079615441a986db2622409437e824310ca1f046028c07133a51b42a4847f154a05841c782750cd1301e09b85791335301636d857b2ace258a5fec6870bfd2fee1358b1697ef02bc5574bf586b60eaa5f0cacb0c162b225e5ca9914ea15f42bb8cb4957f1224a364427802e1fa42134aad80fe2f743058be0953f2afc54f8aac957f15ec2be8cba94eb2a6453a4aaf957e2aba5d5c4f709fe261cabb883497370ebc19e926c9733135c26c871296ef183c30a90ae96af44d48c8886a931326245364b51815e2d065a08aa90c2a2aba5a0cabf0c2a45da59ac07f178a18545df4b29891e0a7a57bc6db0dae2f6a562d08d27d22e62547c2991f720bba057c0831aba02ba12bc01f04ae562227cc4f90cee1aaa40bc5b31ca102be04180af0c9a51cc0038de7218102be40b8083151e13f42a48ac5015d2b3ea0d8cb6815f01fc10680af0dfa219c3e58aab14ce15e42428bb3188e1a3c66c4aab982615e460240af80fe182c057857915552b1600383b1207a25cc2cc88a10d552aae60a8d09178231543478b10951f483440b8a8e9523299c6094a8f8c1629ee8d28c8c94cf2efc6818b0f264a314a4b9c7111db5083636b820c918f0d24150829f269e0c7c18e90c6908345840ab837c902f020c03f86730f8e13f440b91f90d551eee5c88579172518b65ce8579173501ae316826704b201aa392c517035650f2316c3b5229a0e0c0a5893080d70ed4035893106f9171e9ee857b0af229ea1e5c3cb0a172eb42be8a68879715ec2bc8a66824b1bc44b940838796020c0928c39233a183c2e341258796020c30d861319c215e468540838a16049404180070c5a068a285c637024b020c00381250a1618b6326826912b23d0c36494808a170f2c309861919ad083636c86db1795049630983cb0f76467c55540af99be2ed45818c490d1e301a041c3cb010602bc1068c390796068c328857b024a0edc17bc6d10e1108360578083041a0edc93381a2841b02bc04181a30c9e2dda057c0830796186430d8613015e34f468586d10ca215ec56583b70e1102be04183cb041a0edc05792670c2618641e58c6c841b193c3098619041a2ddc680420d8c9e2ddc3098619215102be1db864f0c261864680834104ca0bdc057954a824b2a3c3078a908107020c03f81a3079604945b28b5716aa2d3c5678b29166a0aac2d9868f0c9a1b7c1ad8b41237219543168e51236a21140d088410dca142c5a8412581060f2c56288c718720f2c59186db041a049439294370a4a183ca0885b3195d04961e58b230db6085c1d88af70c1e04945e38cae95ef32a45e38af6918f2b1403f808303461b443268fcf118e2bd45fb8c791749231e03f8bfd118d2c9e3608fbe841b08343078bfa964701fc5d4860f17552b1604186368e4b32a457b8bfb0d1e30fa041c0830c260f2c8c940838c26186c1e58083158a1b6c392820d164e35143478c71042e0ec45e34725958a1c94591864d067240941218f430d821e3409f4b238c2618641e58b231a7630a43478c3c958b184c1e5807f14f32f042bc8bb48107184c30d83cb01064a0c5654083879631fc309861900fe29e46808bf5010529e69888a7902722fd45624c7f8c2601fc5374c39991e183c6494bfda04a090c0d18f430b5a50445fe8c3915ea2fdc63ccc910d1e30ea61cc52526212ff67a1864d201129e636d9311204a1bf409c886710e2293c53c8a830f961f7c44740838796342462a80830d1e30525fac64d28620d24812824305320ce41464a6f978215ec5374ac197ea2a842ba8ac097eb15f42bb8cd2978f40ac37e812910ce077c3e5928c970b09a4a754a65a9fa37242388f8c827f001c09f49898afa15dc5d8487da3e2298a40bc0070dd61e3433987c7254e0f3c45089888e4b0d2436d86fd10ca1f047a283bb28b209d48129437048604a414d90d12a750f2e1e58f4d14ca01fc5c28bc7174a324457a8c930e4a30ec194887d17ed1c961e585b7102e521413493071ffa518c37b91b700be253c63f8b85178e1c9240bcb85178e01fc5d28b4f102e2e145e38af5169e01fc5d283530db632441e5946d260e1c1c5fa8c3b0d1e2fda5facb4f0c6e2ff41fe8c790dee40a42ba81291872322a5e3c3cb170a299430d85b717ea5214134930700fe2f146878b13178e336c6418c5899b73ff4a3182690dee46dc0a5894f18fd2fd65328b850c3601fc5e28d0f17ea316464ccb1319071a3c60c4bf594ca2e1430d8b7500fe2f1436d83cb17ea320c121908a99072dd45e283530db651b45fe83fd197a0ec437b90290aea04a467e8c39aa7645748aa82190aa92fd65328b85178f186c557d0cf155d2e165e38b8500fe15e461c8af319062e8c3478bf4970b2e141e5826919b62e1464c83ca99b718dc5e3cbc714ca186c03f8cda99cb235480c4cdb8af233945838bb9189a302e3478c0a978f2f1c5c283cb04d2) (ReplayFast.packedGroup 6 0xa1c1cd83d1079a0e7c369816f2956008e91f858f0036031c86a80228b1f249c6e94485a36612143758271034621a42c788d50b9a17542bd857314d517565de857714d1163e46a817b0b1e17361da91d1028e08440ef83652031163e04186db0df2219c3e5858f2c820d6c27485d50df2219c2d894250b9a1e5a274c35b01061b6c37c88710fbe21943e0886d0e66219c3e587ab27820ef49e285c311860e2c04883db0376079c5288303065613a487a4869890a09c452b483d8df2170e43887df10da1ccc19495ff0d2d121637083ad24d2115a138c27106c21bcc143839b295a0f3424280871566456c85a8023006d12162a4827106c21bcc143839b090a432c1e8839f0da6020c8628b0516b24ab436383b5010a20f408180ff0dca41bc2d5871126da2a7a1b5c6eb1c4a17f41e787110d0a0364109836a84e309c41da86d30f25121680182bf057a170c2424271a36609c23c9c6530e1109c62a886eb04e119a656f857b14851756542857b18ad173629185b598a2313a2c7ca4d152109c604183cb153e171c36d86fb10ce21b443287cb0e661f042c786550d2e152413895268b1f0f1c1c7ca7526d23074b2042819262163a120c037124e0902138c68f278a0ef49e081bb1492501c4ca4241850209047e685fe8473085ca9d81172bb5080636694e72ca504962ea8ac6815f30c43058c2c8107020c2a882390c1e080403f8a7900fe020c09282010a9202bc2bc8b2b139e2ebc09b95a5172102be10080af010601fc0928669175a15d44ad8bbc824b01fc10082390c1e29e4003807f01060804057827104d22f84092930707961c1c1c0814310d10dae37587131c4a0fbc34283471f5102be03f82390c2a0804057839916690c26095827c848b0ec41078f5c8403020c2a8824504021b6c11c860f0c2a020c37e886506d6254c5b78a1512a2340c1a9902526220124095827d0a9233b213ec7c102c240541c78225061209f43c987210b6a1444406436b847218541008579140e15e411c82010c2a08bc5b0424586d6020c2a882390402173436d8615010602bc12286fd10ca1f044ab8c53142a152467694971825255e30a80af048a01fc492d41b0fb71bac46a45cd815e08045a0436b840208e430786151a0208041b5412597c209a4983870707022fec2db86d1024a0a046c442018106154410044858dd62ff2100c08304721734334892513aa255c03f8bfb1e9a40949888243025201249838707216634a4041946d085601fc33485491e9a48fc3ed895b157e129497589ff0aea24cc2428a011966080465d49ff8c1e284c675816108fe12346be49d592ae01fc04185cd0cd224942b98579045e25ee4ad8a0492af01fc04185cd0cd224942a48bfb1e9a1b6c0038b650dfa219c43287cb102a255c5ad857516da256e37587db0b264a9438b868707a5255e2bc8b5f15a227045ae81610a1214cc2c081ab12ba054c38390b3166e06841ad960e924b020c2a885cd0472183c04191930e4a34242a48a1706a624fc36d902526221bf4024886710ca1f044618cef0256058480a838f044a0c2413e87930e4216d428887968e4b15e41178a088b9b17340418269000e2f841da8381028652046398921081e04a4818826b0e4a0a040928869800e31cc21586d1157e249430f85208e4b08e405780830a921b6c37e88650f82219c408860f0e4a33bc62a8a17292e5882392c5790a52142466245cd800e020c5f0826904d61b4411c860f14f616dc5fd93070e0e0e040a786eb29cd163e4bd803105a5114657c8bc48473020c2a8823884d709a45f0837f06f6050493d423984722fdc057808300fe09ac682860b1a16173437884510b1e53122e6c26b015e08e4682860b1a1e16c450d8b3512ae256c3e78cf302c217345ba83531f864c44a089025248a2194099812b0a22091c3e08721071e1e4c184827c8b9b02bc1358cf3047234143058d0b14362cd45fb80071f8621943e083b508ae306462c426b84d608e4057808317ee01fc37b85730af233a466986f108a2163e2c7872484d708e4057807f0b9a09ac4ea8a3b1466289c43489ca84d71734057823904d601fc5988bdd16fa2f32135c5cd015e09aa30fc593247e4a943438d688b9b02bc5fb8239048a187c2e68abc8c3f02bc03f8af88b9b02bc37b8fc110ca1f042bc8cc9189a525c7fb436b815e1bdc2e64245929a0cf48d942398106152404184650b9608e42f2861f10723d34602807f015e1f3c1b58bc51a1e286c4ad895719e62dd45899025286e0914124812b0e3a16d4288941086d7301460342398106152403f80af0f9e301411c86fd10ca1f046038c3c847330145fb807f0472020a135c22f13fd08e610b83b10da24f241358c3f25a6054c11c825b06d509ae1d88217003a09ac21690830bbe2c9c80c4c3f87624f243688709042e30fc11c81530062045c89b80cb068e0214b154239842e0ec4a9d90b320b603dc86880f5019616ac14d83eb0e1e0a342b18238987f0ec49e486d10e12085c2ec953107d2416c07b90d1019a16ac248870f291930165fb800701062f84a408269076a0e040a18c73081e04a42ea8c050a92020a602c07f015e1f3c37e886710ca20443e08c05187b2f1450d8c5919e63066a4b8c1897c31b241b18365124252122ead1b7206217540a58be08fb70ec410b894d0fb6)) (q (ReplayFast.packedGroup 6 0x44aca34824320f60c2213bc725138d0896284941103fb15e44e041899f8221b439988670f72020c0c481c7036a19d40bb8eb902c2225450d89c327d2405c02488830b4616947cd8f0101da410a0c4c2511f8221b441b886710861ee436d846501061ebc0c48a171436270c2d982790cae4a4443d835327d2405ca0885f30be20cac11280490a2614b414983c1248906267e088650f821b6c60c8189127e09f45b8418982c23f0443287c1292e21bc3b7886d0e6620dc36d85b304f2110448391890cae21ec9da85f30656019c13b9233056207f43cf8b1d0312420401e8db08f5f3f0443387b9010635745218a171366270c2d993e9275a50441218a150a1e3d0c5938a128f3b19347ea42518dee09442aa45f58b664c2c21f85f5070e4daa330cc5518b2006461d425184a218b21e2d48112b1094612880230f5e020c0bb8eb902c226ba196c083148509462328b9f01061be44368733106e219c421896f04a2313c6308c630b66195c948887b276a17c426095b301de41ac402857909d90946196896f173e020c1e291bf04d2172c1b68b9f0df221b43998837137a094478e43c5a37e020c37c88670b6619844de83c518a614249358bf0878b1be443688370b66195c2f980670e664ed443d80ef2312110443287c1242e1e7481a83c5280d26f662c857918990cb64b7808302ee3ae419687af989e27a41178b44865b05844de42518b6609e48c4865710f64ed41138e6901de0cb43d782508cc316cc04189e713e227b42848660937b279c4de89f10a120d4c98489ee92df35744b78a490c9a171c526c6d31a55292627e8465146646fc4d78161173e020c37c886d106e11041ce8083173e509490b804d0df221bc3b781771d9212e462090eb0a4e061a519cc4f13cb15e462149af93ce15e44f2496f973e020c37c8865146616cc4d7864d286225bc52189e7296626f24d7c083135e290c5778c5f275a2d124d7c9bd13da4eb44d74a4382c205dc75c426d84da3d9c1374789887e11ec3c485f092df2bbc5f682bf857e25ba257c657252212bc34a436f86de2c92330d26b0f3911062d98661088217c213cc5b30cc609e251dcb19264a307a519c93f169227bc5198c6084fb219c3dc886527d209f480b4a33a04a09f49884a07940e293a513c43f1ec1281e56584e91539281639988370cae006434b8a4893ff478c2d5461f9c02187a3eed00b0fb92756188917093930ed4b2849bb81de3a024d5c6bf2b6d162e262858a8ea703b43a9400581ca00124cec3131ce5262e37692048117022c4c549958066529a3abc3932b75056e032815a8dcf01a43ab411382261b9a4adc06323e50a4e034829292af0d846b0495389aa52d24a8c46f212123e61918f1090d303ac6e5485383da32c22c5c1ed0b1500260f980088ea707b41034629812642aa00cc6dd003113ae94b920b16b50dbe4478c2a861326ac99289ba850b4c9459b427d80921f041a988c30611071e52b8675004605440418e7f13921bfc0e38f4d12be171c1998aae838f1bfc4338843105621940a88e7f0bca268494e8e092316090c2759079050a149c13e81c3038e06fc7808e3706de3b9a275c6ff10ce20ac94e81511cfe149c52c81c3038e06fc7808e371dce47b41b7cf952b7109f61b78049133a2a9453488ad02561b6413e44e989d63ef2199c6eb0b8509067c48f9108ce3e6a011c0230482473cb22838f17950906011826107661b4c12088091ff60cf4adb928101660fba120c02304c20a144298023239e25ac0418241247e25ac3ed8928850b0a141998298848309041c7c6cb22c21b921b5c877256d0906975838f0795086620c84171401008e01185b704d2521498387072b8609045c295cf2b9a0e0c365836306ca05244a7960306d655bc01783fb26c213a410c86851da113a6a34817b2c82171c1e5863709d22aba1b5d5cf04d251a46608be1018e033c3144241804609a498387070b6e521436986eb048246dc818926929ce017c90d836b029d1736aac83d88a8b21dcab742418482008c13493070e0e570c37b85550dd6165c872424180461bac42985b7290a10ac5fd8269260e1c1c3698be1190a0902011c5cd0de60a1c011854520162acc8ad86730bfe185c6a3454586c21bcc143839f0ce64a9c8d386010a8a138453194a32559173601185cd004619cc37587c7254e52c433a875314c517361d69269069256149fd8673254e0f3c47c86aa8b5b52442bc8bb31986058450342718832105c5ff40238b9a008c8058271155d008e2e686f306c20a1c1cd83cd0b9a0d84379828707360e7c1dd82710da6020c0118b5902e643141da81150b5a46c412187cf1f9231bc51986af1591008e36983610de60a1c1cd839f295605bc1e880228a4716c4a128523101917368d982710baa15cc3ed85cc8bab31645e28c991a1d173669a8c6917ae30943478b1e8b1f490428b8ca6890b0d843798287073e1b4c0b794ab124d09c613880830dd612141b08287073640e41e8858f247e17542e688539c020f622e6c28722b6402c1b0839f07361b4c64a80d90b9a1474787821b0caa1c442d5818f09ce46c434a8a9f15322aa4121903f10a5175637584850b1e0d84143839f01062d649a98b05076a045409091b10dca090c54f8a9929422aa22e6cab3050e325449392d5006d163e24283610dd6) (q (ReplayFast.packedGroup 6 0x230c0ff85110a2643ba0b1c3c102c60e32127c269049e1544a33801b005e10c21aed4c10b69089611285c686a3164c952424f9bbe09a43648f42844b005c1128b85002e089404183510db61be443392eb049e279436d87db0a121e5c2d991ae86a32e1462782110db615445a183511c761be4576886d204a20dc1218661260e1c1c5e38bea86af0edc97843518116313c5a18c3b18aa1be45f585b310da3c543fb883704861e242079466844b089404180170aa21b6c37c886710560e7494f8896844b020c00b86db0aa2484c1128c52849f0d4c127432d878243d2188c49327050c262c98882855f265c92589e685271b0c38b40178dc2005a142c3f312a109f691b814e838f071c60b4277989615e462b426dac46438c50d425195da316462a902f17d5093e1ad8b3284573f0443286db06a6148a112cc3b252e31020ffd3eb030d06261428ad0830f01348c585b10db60d4c80b82472822230c1fb810f0e521c9c3d1872d0ab2156ca69862f278a0c1c158418588d6373200bc185002e2eda0c2c017030a08946784185802e061c0418023041a1be443287c1031208ac0c28083041a07fc37c422b8af2312a0c4ca190312315a112c579198d07fe43287c1292e071e2bc8c088313525c60b4187802e2edc04180170dfe219c3dc8b65202e26940c38cbb143233c42ba816119f63ae44ca8174830f1ee4a4f81858af2282a0adc5090db617d2098c1311332295200bc6f7002e1552095d1ed121101c62d989070cae2bd49fe8b0a802f01c400b83ca80e304ac0c2825100e2008c00b815b0106083437c886d0e6615e45dc8add120e2ed20adc0710256061412880830046005c232826d041a1be44368733106e219c1b681890a1215e44758bb925522ecc5da88ef23124ed43cb942508261084220822b21d6149c4e788710fbe21bc3b7900502b6061a0c4c20d0df221b4399883710ce093c5e4412b802e0f2c00b81850256005c0388023030a09dc28483b50106083437c88670af24aa45d985730f2e485c27e8bb106a2090c46a83812aba164cac6418584a201c401180170a162f042d98083041a1be4436873310ce210c0c28bc5120e2b7c1368bbf175a514ca124185841a0ed404186f910ce210c5d68d5d15be499c5df942509663f9c5c94071802e01c45dd812b8af22eba038c071002e0624038801728021b642bc8947172101c636c812b0106094437f88710fbe21bc3b7886d0e6620dc43387b9002e2f144e88b2d11e2401403881c714d229bc097956903fe1abc22088ef120e46241ab82b1030a1e8c3ad407184a2005c59689d102562f1447888ed01061bfc43887df044a2efc0bb8eb904fa2b7c99a832902fa0f6c820807084fb3d3413283b72b02194412e947f151e09e6188828c844b020c37f8867175a15d472f8bbd02671f6c5e0412b81061bfc43380170256274c5978bbb026e1ac48208b9482571bdc6fa8017025604cc0c4c579139d04ce12880170dee37d436c812b0a12020c37f88710fbe219440a8867102204cc21c832307be07ec2d585812b2e14cc21d817d2cae399a099c5090db2020c37f8867073216c42bc879716560d545c8412b9aba020c5968adf275a2efc326943111323d541558b92802f062400b8a110af2280a00bc18904a23f04436873310ce210c4158083002e008c095813304f2020c1288fc110ce20ac421886d0e66062400b8023025604cc3e58465044a09b451d8579198a241c57e422586da3f044368733106e219c36d8083044a093e42192170b6250942bc84211992331448391890cae4a4411385f12b66093c3c787f2826733cc67785b3120e462443d8b0b05460c8c8708cb30ca2514c94e8cec8257005c1288189025604cc13cc57b0af22a5a099c13304ef1934134879d1e8610b436385cd12b104ce0c48133044b15e4661413381061b6c7e0857910ca30041ad85228257303c34787ab14822c2a00bc1891f82219c3dc822503123f0443387b90106252c5b593e9202e4954099824302562a9400b8ced02ee32cc75c857502fe33ac6e68995091a020463940179292251436d85b1284a091ca0883f7002e32cc2ba8514844b527c2bc8b5c831309447e0886d0e66219c421882b01060624011832d044a09dc13c85091f82219c408808304fa09a4149835117c24c2c44e4293876a14241c094810252050c2948579081e2244639427da3960db47e088670db6020c2d9930b24d60d7c1ae89dd1f8221b4399886710861b6c0419217284a462c2bc8413084209f44f08907135909f6161824f111a435a13bca17143616cc483918910f626cc151832321c228043289453253a2852112c22504ee09e62bc857b133509de7e088670db609e444e827d04ee28c213ec5090b6249ac4ef42798a121b6c7e088670b6649ac2bc89d6844b285c4b18895044a09de326826917c20f12112c0830db63f044368837088209e42d98867142a089493589d8844b020c36d9425242e01347e088710fbe21943e088670f961ad428889d9077a4f149e087ab055e0f6c1c680eb268d07f62bc8a70831306242848225065a09dc0e381fd0af215cc4bd41fd83fa50442d8892484ef3f044368837010609f40bb8eb904ee1b6c2d9865726160e1c2f9427d9472272c1a9930a844b06241288fc110ce1f2c0418d5d065a08942d885b304ee) (ReplayFast.packedGroup 6 0x104e755894f22150a060cb83ad0da647241d6828124d90f262e2831d258e036433e8455093a17f4361867e850309a42a98337051e0d1c12c8b79032e0eb4369963b07ce10bc0a0837924d20a040d18413079227fc1b643c98792141426c849d0a29104e1e484130d8614441b68fe922a6145691386448a23141442884d90c0111be79a846f1e71098631f864101360f220cbc3ad04c2065c28895851fde0e0a0cbc19704c20eb4288963d235114460cb82610aaa49bc8e688c68a17087c4b2419784c20eb4285842d032d142e130850b03325612285c21d07cf0eb41f383e889d7495c2e041978706065c8d444e99ff60d8c1ed44cd9ed63da42358dbe87133dfc75b83891e7512ce1d684418e021b1484d921d06f50e1e1d6870103361b141be4261870e1bdc1308554878b00cc010814e84c309841d683c5085b0eb414a926c84c30e1c1d682611ff644fc1b1802305420a7419b828c88430eb4936426184d209848d944138826180a16ac2d528dd104e2028feb23fd0f9e1be8757033d0f7e01e803b1bc90f6e96e83e6878b066c1c142f385e60f1423c84731b850f166e684751f110efe53283be86db4c0c1b691091b910f062978f92877f37347cd846f1f210e668f1922927e50e1e1c3838da4e615521c3c55327bd0e061558b1486df0dbc2bd8a5a86df29f4558436da5f2119c6e1435f86f60df402e8fde86670c54344432d9f263cfc2f58fa085e73e6c6e484771f0d0a9e2cb881884ef1f5c37d424fa81e291a115c9b50aea26c2112cb5f242107fe0ff857d2bc107fe522857715fd071e3778593078e08b426f84a50d46061e01981ac82672b9c2b98ae480931bbc1e34017802e01245db401780920f2c0c38049002e18b40c48e3b038e04cc2bc8bb915ba0ca443d87db176904ce02481870c5a062471d8bc515be0ca443d8132838f265410885932aba13ec9d986a30ad21b0c6724187830e012428d4187802e15340c34189a99e50aa0c3c049002e020c0c38579175e1b6490585511745061e5d68bbb0db2509420b85511749044e8468b9680e3090c9974049809201c436d8017010609dc37d88670f962a7c1088147076a071c48881de809301c45b280830092172c13b81c70db61bec43387b927d221c43ef87cb111e07fa024c071153e012436d818701061bec43387cb00e2005c1088147076a077c0d093c51856061c36d80830df6219c3e58049002e051c10883b503be06849e2882b00e2008ca7587dd185e090c9c68c328093005c0bd80710312061c5b2808320f61b6c37d88710fbe219c3e5836f0db6020c37d88670f9621943e08353204e41ec02488c3275a091c4678ae9077a4f147dd838b0e620e3480e82fb0566211c3cf85af02264a8a0ffc6db0df621c43ef88670f9641ec1a9902700920ef47dd961307b506260c48071153d062603881ff002e061c36d80830df6219c3dc818927121f2c0d093c5181107fe0c386db01061bec433801700e21ee40c493890db6020c37d88670f9606849e280710af2305a0c4c129028e41c20c3c07104ed04b63278099012a0a9c179407180e2153400b4071825a06240c386db044a020c37d886d0e66005c557855100e218dc2bd8579140a281c1998a44825b08ac0ff812c8457061c36d822501061bec43887df10ce1f2c4158017241a2f2ca1285570aa2068c94b920b0afe09c20c4c12d0da60ecc978818883ff093c00b4189825a0ecc0c3812d0db6020c9068bcb242e0e3ca4e4187825a0ed400b8211028e077c8f281e52516005cb22812c82b7170c569412d8312269c0c4815b025901c631b8bcb0b261bec436873300e229ec37592a50b86195493a8afa82b708945e585930aae020c2e5801702f615440c3857b0af2056c37590e4830f1b6c37d88710fbe219c3e581870afa15fc5ff4187830e29ca0adc6db0df6219440a886d106e2a2454e815b152d062609686db044a020c37d886d0e66005c1158189065a44bc2a8835f0af22d7c46c830903fd0d7e5ad8b4f09d22b4a196ce3b0259062636d80830df6219c3e59267076e0622115c017036a04b42e586db044a020c37d88670f7205ec1a990170aa20d7c71d836d065a08ac29285790ae64c2c58187db15fd0cb636d86fb10ca1f041a988c310e21f7c436873310ce1e9c4aa93350d2e0ca47de80ed0cb619641968730845706d4115436d8baa15e46058b0686bf020c83d8243002e08443268f4328ce552c5938ffd05634064aad425381d201da115c18715c907fe36d86fb10ca2054436883716b62d745a6815b16c5061e83d86db0df6219c3dc901700920d4c43287c10f961a3c1de93c50f560e34088822704a61d8c09e412d844a005c1af89a7010605ec90686db0df6219c3dc901720f6012443287c106a6230c43887df10861f2c2d89425231607fc9428247045650442be812d0aee070c0c385110afe4acc39183bf0f3e1ff4158949b099a18ba1afc35f06da4ffc5b7436d86be005c2a8836c831354940c4868f0af22b4a1b6c6db01061bec433882b284a13ac5a9435f802e1b6c11280830df6219c3dc9017025205ec0da81ff002e1b6c11280830df6219c3e5835f27122444555435f8db6089404186fb10ce1f2c555868f2806299a0ffc6db242e509402686fb10ce210c8c585b110ca1f043e587b906a6405c12394110456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c33686470d4a1a6416886c12ae6168c8038718824b0b4489c8124828306ec08d80170c8e19b40a0801f00620d8c130837f1f9611520a0c6470cda0e6c1bf8149033605041308fcb28760ae21cdc6c50d9222ea1acc6ef07a2424a0ffc39f26ba0a5a0ddc1bb06c21b4c0ff900b076a45341ac86f3050e4fe4011839b16b216fca6e848529564a8406895b486b30d640dd836103fe4534121807f09d5150e37c921710ce20ac8e98d310ae63422275c39d1f8e2b3a1ced4270ae6333a1acc1bb06c207fc8a6825923c2052c0a1900b0da601ac1ac92a127a245721acc6ef26a60a0c7008c7683ff0e740dd83610da61bbc0ff828727f2008c33d85bf0c0e150c01241ff8376046c1ac86ef00fe07fa1acc39d037613ac1ac859d203e57d44ab44eb89d61b6436b8ab689d70e740dd807f0df221b441b8457241a1bbc1b086d30092111c32a90c514f609d42d785f2873b06ec1ce889f004509461288c56873b06ec03f811b0dde0e740ffc6ff133e07fc2e18ac0873b06ec1ce8457a1ce164c02483d1230608b21cec1bb15661bbc1b086d30b2601247008447045a3af49ba82592a8506ee08d80170a3606ec0a3839c80d7164c70081ab00d600d401084aa828f0ed40a394eb0422115c275451b8dd619ec2df851b0bfd06ee08d81bb2419146e33d86eb23e21c52284cbdd0c1e2f6a057d36f015d0b4633682d10e250e762848aab0dc216b428d839d06b60ef49224509837614243dd86db19561bf443688710e661f7c2ad8be90af22faa2adc6150afe2ffc57285751f7a4cd42ad8c108aff15cc2bc8ae30b6a300a2adc5931195142600b855b25d618b42c986e101a65134433886d10ca1ccc3e089bd0db6185451985091882279c62a940725560eec25c95710e3114262bc85090afe31222adc0170c4e156c3e786fd0dc221943e085950af22f146799497143516565dc8a0d292e33222adc1b50c2a1bfc433886d10ca21c43e587330f821f7c2e0859511e6062456f8bad06123ef42ad8bc08b2b1b6c1de859528ba531a2e0c7cb0c2a06d42b985790b2a533c56e85b58b2623422cac6db27820d6c3d583bd278a0e2c922945d03ce04440d487771a9506ee2e38aaf16820f2c37f88670f9606ec0fec1fd14e615f45ff41fd8af607f20ddc6db27820ef49e2945d0376591a2bfc5af24d5156e25c92aa8ab30aac51e45478af22c5229fd409162914ce686857919c514b60e0903a89670db429f8554885b12cc2168d768a53006caa54525a45257943524523aa3e2dea28ad21d052a145228cc9f50d6e27e228ac5030d5914462028feb29190de66ca83791df113ae0f28c1520b6434427544f98c2a349a1c0cd110702306a275c0cb130913a6868819d03c90d3e18a834e88ab066c14e445388a61154683449d8cd64f9a22cd6151a25115e133922c84f30a8413c829c824b1b040924455882a106466e4453882e106465f43db9b1e234a1d6c609147d0e0e00b93de86f311ac77d41258c8e53e431e411b8f920eb40cb9269213604942a8811a824b3df41e78987106a228a08dc3ad24d20de41338125124e24c41be811b022e1b945e54379824a0eb4934909b08ae1b4c1c18ffb0d8a1b241b18ed12c0e0f6c5cc85991d5e16aa092c197075a49a484d8453006600840a7812510120df436283792365114e1a493fb09f2261a1bcc5c5006a3b441bc8681093a3d8a1bcce251da2401c340849d06f110d618e829e87d307dc77243c9a9a634fc31543798b8a19121afc57317b10bce6e68f0103023ae2171c44f0b7e481a12fd2191a25065e12f8197075a426c2a6921d011201441c1425f832e0bcc1af894d114e32940a183612b8e0eb43698fcf04be13ac171806b290617143c9435f85e625347be8313032e153445383ad00d6426c1af80330a32036481881710b2a114c98f435f85e625347be8313032e153445383ad00d6426c019851901b205c42ca8453207a151c64486c1085e54a21a3c41708322bea179c3472b8a0d1c0cb86f506c20d7c1d68ca510824dcc1f786d3086a16a4179873486bf0d1c0cb854d0dea0d84ae383ad06be0a3c1cf4347832e0fa41bc83ad07de087c1a3926d24d20f24a6843e986920d1e1a38269085e065c1a383ad213609a40d182f30a0a13644354347832e0d1c1bcd2691ff61b1436583ad07060fbc274904706f236421a3c3e9066e0d1c0cb854b0a22008c9ef4347875a426c7fd86c5068d0fa619b83ad07063fec84d92690d8a1b2c0cb83e9208e364406c84590a210f9e88d845486f31b4c150805d06f209641f385f9053d13a61d684e88a233fec14e8363051913ae892903d0b2a2282259d61903060604727446f90d613645ab44558b7e0f9a107c2ad1aae11ac7028de5041e06e472a44418c8e1ab21f3d3a7214a00da1c3c93d12863a0a107ce6308d639920cbc3ad041e065c1c38440832f083c0cb894d052a53ac2aa420fa4e6065c2aa820f028e0f9a216cd9b1b09108627592fa882711bc6d343c9a0c209641d68457258d065e1d686d3032e0f247fd83830d8a1b24028819b11110f260cb83c9096615521e4c42d032d0e366f987b501ba38ca1a3cfa90d0216643894197832e0e32140c2810bd217ac7c942819e6a179c79f419788422de414095c724d23fec498836306ca065c1a3833d2a3a104c14e83c91d2d) (ReplayFast.packedGroup 6 0xa1ca368f2902da1c6a14bc6ef2059052e04f95e3029509ae1b3945e846f08dcafc825d2a263d6211cd4e528ad052e4a6814a82df085c11c85828297027c37b814b0e0e49b45e585550dea57ac0b788de848b1b0436483cd06b240b20a5c5e3129a2f2c0a580230476027c37b826b00aa155410e824484d73ff4a318431129e0ffcb214245852e50540cf414b9ffa57ac5e5412589d2091204fc14b0312027c9bf8017114e085c092814b06f62edc2c9955d09ce1bfc436873308a2220c9da8a788297027c3688357013e0dec36d86f910ce1ee49bf801704d60df41d39433042e0ec436d953b21a20aac22a9017178e12142ba814a890b304409b89da88ab11342ba857315f511367b98afe874f4dfc135883086fb008c13594208623165c5c5888308dd0aae2a6824484d7027c9bf8017114e085c092837b0db61be4436873310ce008caae84e7055604a413583090d2a19541e386c30dca068498c886d0e66219c3e58b65276a2cf456b8bf484d71f2c3dc901704d50aae59382172aba54eca6c85de84d72b645b28b3f06b60aac1d3837d0776068413586a2824b027c93383b10249052e2b98bfe813f04940a594670c9a3d0ca958349067210e42dd809f00aa122c218414b955e052c9bf8125153e2f2c2c9814714f60c4411643e78046269a0a5c12526fe1b4437b8bcb071e164c593814b0aaa0874aae964d045a4f34ad68c89006600842a1909a878b0c0c431439b96162c3457a8b1108f6143c81084e720650dfe65e857b15410df68c783ab06b62cc21bdd37f0105028665f80a116290dae323849c86cb07dc9964363918a46b415c80d725890b8e32690c085a758fc13342b5945e1254507426b89b2135c38c4269a4fa3e720f1c1e32165099e341868101b1096691a88b4828f38045d5814683ff09f400b41478b26557410f88e082371134171406ba25a020a011c06b24de01ac0a386d304d2008c13585172872490403583610da652ac49d806b06c21b4c08d828727f252ac0b7896b090a0b4c38386f1050e07fc1ac85a1216e03647ee81031715008e08d806b028e09a41b08287145a25ac01186d323c2407c8d8870704b2099c24283e7018e22f4469890d131e08846f1426982361b840a3c06b24de01ac1348147056a402c024867b038d0ad60a3806b04d21bcc1b0828727f21b4c8628b051b49051e13482b52016051a15ac06b04d21bcc1b082870046544401589c906dd09f633d960d290e0ad41e94269823601ac01187db19a9052e28b93c6828f008c1b74143a2a21c62035d27300d6473c1b2896b0046046c36286cb06c501ae939806a82830efc0d1406b80d605041da86d30e12051c1b086ef2b86402c8f0913f06d6194c0a5814304b209a443585970a920a9c34e85ab034600bcb1e85c9096509a6377837f0a220a446fa839b06da068a0a3c6d302820ed4384806b0046046c0a3837b04d2099c329827d06fa21ac89a85972a6e19e434e8d8b1ad10df62aa84fd19aa0f14aae427d876a0df4859836504fa40621bdc11b004605041da845506f501ae0a0806b0945114e229850c8a871c1caf785e1012e2712290c4df0e2513ae321863d0d064892251d27304d505069398140878b164c0e483c521c9115666a827d8b2606ac36586c504f9103606b8de0881729b40d6430b9bca356c0bf8df0855b0ab42388d5681734fb41858791016e02e414d80cb003e0a321e2c6c30dc90ece7e690390e290e7e2d290e486c7335413ecce50dc909ae0118cd4841f008400f86830d020ae42518642837718fc32085c5094505069ef80238046046c4b580170c960ecc36987088047008c0a081bb2b861c1c7ea41bb82821bbc011826923620d848a686d300be21dc0dd84310c2e09aa0ddc14106c2008cae186d30dde21dc13491b100be06ec1ac914d0e0e01fc08d84311112053c847802b022a102c24682a1041e51cc6f3420f9fba0bcc9b441bb9126008a01fc03f1dc505060118269023604969bf8016804706ec09280230cd6191c2ae90b6824b09f41338259028204941b081bb0da61bbc1b190fb041e47841b58a4d10d61524153869d034600bc06390d525960db2107c6d3028204941b190fb037654dc377827d04ce0d849f681ad078a10bc0d1854d029e255c383886b226a1454107839f053e1504350836c841f1c1c28a91a70dde0a3c1ca8c9f0b52140c9728bd31dc2083c44043c58a920d8e09286ef04fa099c12c814106c206ec37b86d306c6402c8f0814306fe0dac28882910aaa0e6e6fa849086c704940a0827d00fe071c1b1437f8dde4d4c80690c486c7090c1b186d908190d8e2a18a5e84ff137c116427d824a44fc38391b106c245340a081bb0da61bbc8d3827f2a6e35fc06c801b0a9a09f213fc6d3024a0d848d886ef229a050413f91fb04fa0f1400e85c90d9a071c290427f824a0d848d886ef04fe0e7c0c6829c84ff04948d88361229a050436981bb227e1c1c6bf86ef234e09fc0e3878d01b200bc2e48fe484c319c431f4149851e1a9a0a0c1bb0c8e049437791a70cda44a438988fb0d49049608d8017037619b432381250d4a0964369814105a21b04ab990070b461e520a0c11b0d3104960a081bb0236005c36988bf06fe45341e291fb002e1a64323866d024a0b4435486c12a3a55ca0a0c1410376046c00b82590236)) (q (ReplayFast.packedGroup 6 0x7f610c80d882b3172c01189a702b202e412181fd0c2a09348128bb8849b18643058083049a0a8a0acc0b9048605644d3932f0c2a421c55783d5002e02e41268a7a849f191c141424d84c20daca85866b0b7e0a3ca6f416d869213f4a658c9f0cf219dc24283ea82b315f4126800701061854305861902b22a1c0b68a8282b3020c0ac81a3028e2d42126c24d00e301c405c424d8af229620fec0b904864cbc4d340b98172093a0d2c1a50771058e37782670e264b0c2cc8c9a8173008c0b1835703fa058c03f80b9134e171c12685770af632d45ff90e70776403a126c07f14e22a5454c80490cf62a747ab8d5883fb008c0fe81630afa15d42bc81c7154d07f60fe85790aea15f40b188b3154e01242c98267045a0cfc31d860483fb07f40b142478caa49d20dfcb43275a2bb20b6c647216d058e12b81bf02c618541bf416381720f9c9d6816303fe05b20dfc163017215f42ba8579002e2a9c33d835082c702e40b180810dee33a401183cb0b8e269c53d86db06a64c5c955907b27b6091c12685af0a4e219c3cb8933152a24bc3e583f7021e06fc80093c504e1058e0408b77004602e41a385790afa2abc1e58a590b8e29ec45688b128b615241a9932f048e093495593db0b5e2a9420884b910ce21b4432910f0f2e1ccc3e083270656144c34a81630cba412a1a3c0810346105c9558a7a8633170c56a42a38c8e3204141c66d27cd0986323926284af02e400b869917950866323831904c105660ac8082841f01fc284420d8432146205cc081241a02e41078b9b041907f603f81fc841f083c127c081241909161e686ef049e4e143418283048a404a127c28727a653940b9420f841e02e403f95c702a20f3494d96050b2606bc9c291990caa1bfc43687330b4a30841f680b706460cdc4d193ab117203620fec1fd134d083e040920d0172083c106c07f03fa0832107c3490c9e495c37483af230e426c12b891b2a2619c427d939c841b02e4ae389a6817310ac0408b410171051e85095b1028e1e62105c67b10d502e604080b917360f9c90681fda75a05b61278579280902e605c808102da483401186f7134e4cbc123824d07962a7c36d83530b621bec98b8bcb284a219c43285570a4e210c3cb87c12316043c1fb88c30e4e1cb429581470aa905b6040920d02da0f9c9d6802301720f2c36d86fb262e219c436895f0f961ccc1d78f5f054607f488183bb053905b62158aae81730204906842b004602e437f886710ca1f0442187cb05862abc4d38a7b07964cbc123824d0dae16bc955931106a6230ca08850707ee043c5e585930dca15a40fe81a10926236c1e1938b07564a4496040b98102008c37f8867017215440a88549041a39fc1a389a081730f5437b8f1d017238dc022816d043a1534780820b03d2079c75c91e51dcd082e71b8f0101be05ec104878121021d848918dcd032a066c75c8e7f0212561c1058579027905b605c802302da15547dc8597226a21ac78b80d5207218cc31c820e891721ac2aa434790560d1c8e98a7a868f0d1c12589a687d749a476b83ea890b19dc3888d8b1f5226048cd445596f61aac28184fb1f521c642d383ea88572f2c97183490dee3804215821d20be55741e7889a885738042c9842b0a16557427e80d488570d2443594cb0aa90a2e1b4828a874f025c54943a3891a3bfa1cdc0ed1ba90dee93884aa86b3079c64b434792be19a498b89a6810f021c463433b868e4aaa0c3c18727990aae34495e909be13948d042a7a7c61c4a0acc88b02b219b4323833b069a3224352429d8cf6521a14bc8a721d20362128cd9f08d63c6a100c3bb20e905be18094d6813f05bc155408184023d3404f808104a20802144c4e702bd0946a3495e3050e511414e80fb069d08ae4a7927684030d6471d937f054e0804040802306f61bfc433886d10861ccc2a8825125d620c41ce8d270dae12bc4838ad115c62bec4a3822a84a302041ac8e3b013e0a9c9bf837b0dfe219c42190e7052e0eec0fd92b304a215e4626828918950a9e1008359013e1bbc11b83d90dde1e346f382e285132fa4575902f189109ae38991690b5508061ac8e3b013e4dfc040837b0dee09ac14485550512084414b86ff040221b4399883710ce210c41892eb073a349c36b84af0b664ed432b89070be2119c57942018dfe219c436886510861fdc39988151a4e20c4975839d0402241c1cd42978092439caae83d122d10a265ab846f226a21ac5c583bb09be07ec2cd92b325d509ae04f83590dee09ac2aa864d0a520a9a135d46706b20844326809f0dde08dc7fe90192ab6552a11bce010b2624da100c5730af22bfc68d839d282e40bc601414b81c6425a064c17f1d31020604f802326fe052c1ac83b1010216dca368b170de657e4064903904d6080404b8095247a4e7a100c42b0da224ac1008920819310ac37985b707621b449a6939f171224ac858820128fa4064490858f004a0a241d14081a6fe027c04082371eed020604f83cd013e03241ac83b102964dfc01193fb01020cdc14b408187620a8482280810bba4e7c4ae9547132a04540d990b286fb06cc46b40c986b2032404f416d82a250a40b64359a6fe027c1abc1c7179505b64af8e7e82974dfc04f814b079a1bbc9c28315069205b4af4416fa03243cc0b742ab842e0ec486e416d8de6) (ReplayFast.packedGroup 6 0x3cfc79386031c3212c49988f0d046217dc79980612b4e369c07c845d0afe3bba2fbd3552202155c2af81b5035e3b6222ec0cd018e0fec240803708ba3fc42fb94e68c073c9c2d08f3901e2369c79e8db71e1a17fe16e94dc8bfb14dc2d08f3901b613b42588e1901ea17a479740038b423ce479d84c50a6e002c70c80f101ea03cc79785e91b4e018c77785a11e72131429b80db1002000c2b3817b25ee3b642a08b048007018c40288012102214c00180768bf314dc2d085e91e71002e2d08f391e76131429b80db019a02340058ea500ca07dc413875d1002209427684bb09623ccc79b8fd70beb155c2c3852b22fd002e2d08f391e76131429b80db019a032c063800b1dde03e46f68da71e5e00ec03c87450be3202c2f4cdaf1e7902166d3803b0b423ce426285372c4d002e04685a11e723cec2628537019617a429585f10fc2214c03180010016369c07d8f2f010a3cdc258814b09320b0c16582c70c4e3c348c68f26810b018c6d380851fd117c629b85a11e72036c066880109da12ec8bf8f328bd33cec0f6808d0b423ce4262853701b617a4413881b1002155c27684b10be117a629b80631b4e02142a089228bab39b42d38f368a6f11942d08f39019a353c2ea8f3d08f211cc6d38f3301f603c407c83fb22fe4e1c7978e191dde117429585410a6e3cec34981ed1d4a01942fa83011e7e17a48a945f58b423ce4262808d01b61cac40d84b10aae17c67eb8f368bd30bec793867b135517860e0904922d917562d085d19e723cd42e6c46d1e7917260ca8ea48b8b12c42e0d1c11e6d16d638f8f268b63369c79a85ad88e23cf223bc4771e79169e0da81b91db2045c99e45a1820603f414f459f83da07ac79d87111e61166e0c780268b2b05ec97b81830a7a160a2c7cdd10149160e0138e6c8aff4c3c736457d9dde369c97b818320c639b2291cfcd0a450b3616692510f5104be09889f5151604bc5a741279f2a47b476a9127024d15de48d800f0e2915761698688877b005c63a8be5077a30d22adc0e521e90f067cf83c11d751566a1488d28a870fd425a9117294a0292298c19b2a5d14a605a8c2903c909c61388b868123024489045218cc6126228cc68d09dd0dee01b892b29a908fe1e6823e866f027c5e5423f9efa34548c3851912fe087482f8707066e14844df8529047e32241bd452998f613942d545218046025c016809900360254003963f04e60e94a1488c08a33008c1238097005a026400d80072c7e09cc05c91cd074a2432289c24320f5144613280808a1f090c040450da47e427406c4165821205921efc3df00ed14260b9894102e1141e283809b0c9a10e435284df1bcd141e283864d09ae122489645078c9a135c89685b9106513a63668235024631f226bd3cd2b5a50fa25cc06901261324836427b85fa09ea126c24d2a5d12ce96491490d4912be118802304e512ae7a48ea70a5e3d1a175c0830df5016602c923120e60bac38444a389763f6c766449d81c250b2245c4710c41121626084ad10b9118e2338ffe88c303bc86987ac88a31d943f5852f099e241499b442b808201dc42780e51de5078e17481e2880b101495744178b4a06b42b5437fa3fe23a41bf4411a5764f321cfc6e3073d0fde230845f019a387a1f7ce2f1abe11ac71643eb80c601a46e243e99cee35bc2358e74829b43b40a6892b21910f9e8f192290e250f6e0fa87b487974ac40c0846b1d6109461288f18875717ac92442838d860a0a1d4cf35099e3cea068c0d1005e118c0038099131a25a44968a2707b6263a1bfc4e10b550b4637a82d086f713742d5435ba21a417a1abc6ef11510d1e5b48c0d19c62c246738355102d0d162d990b8867f469c44283cd25360d2452e8c9e83bf06cc01381de867b24d4248432b937215644f143118a724432168c3692aad0b16012900d02e50a8e38383ee85071b1c36590c484e32e3c3048b8c84c310bc1b642578dde0b42126c361229e46c2123c8850e0a09164b89385079a466468a8965048a0362112c3cd233226fc82f41478832105c62040ad804602b2092c1ab06f502b60928083000e056411280ad028d08960ac954f0b96049430c91850c2a44bc30a822508a1051e09286190b96068c8c280830c2a15240a38a8129b62ab4b0a853114ed089630a93f726222c4c09b89b684331b0c87442019b7a14820fec1fd07d23a520fec1ef03e63ada0b6c59f0d0a4a92092c1fd0dfe219c10c85d302b205b437f88670f722bec5718add0db60ec484a8947025226c42a6812482db05b410c86ff10ce15e42e9815916262b7c1a986db0af2174c57282170f961ee41d8909502523dcc0ef955d0342139c10083a8843305b437f88650f8221b439981590dee086419e8217114e2e6c7a283bb079e08945b38b2b166e2704a038b5d0a921bb4435859717160c445cc867b01aa24a2112c5cb0af22dd45968b391386501c5b5854910d6091c0d1421982da1bfc0ac88a704322d6c5b38b2b0db62cdc436873310ce20ac5af830916c616bc34d85d084330564453821702da1bfc2bc8ad316ea2cb459c86db10da1ccc43387cb10560d6c11285932aba0c242738b710d2a443c8e98655058a580438c41fda4c205620b6c1590dee0d247a2816d2ba6121424540adaba6193c1a283b1042e3d1498e86bb0cde07f49d080ad2a61))) (q (q (ReplayFast.packedGroup 6 0x3ce406d93871e6a130c01380f51e5e0034840942d1e4e08f40a78093011e3cdc76c8123190d053e03985a51dde4e1c79a802701ea3cbc03185611d4a07a42d08f39098614e400690810afe3cc476e814e8aff01cc2d28eef270e3cd401380f51e5e168479c84c30a72018c434873b02311586039853900c616947778005000614dc2d08f3901b61d5c08f81791e620d9c2b08e6d007a4e1c03b8f350e76130c01380f5190e3cbc79b809310d115860018005023e063c0b945398b4a001400186c90d8a353c0bd802525ed0a1616182cb058e3c347938233057108d600186c50d96032c6a782c3058e14e2002c285000a14ec79a4005800a3ccc0788e19008e168479c84bb0a56381c3f687fb0e9208d2142c52b000a3ccc2d08f391b4e14ec79a8041050900162d08f39000a130c9c38f348a73576479341199b4e003629b90a2800b14ac00185a11e72001429d853d1e6a3a9408c800d1b4e4b5c3b594ff1db216748fa400d82323cd429b80db01f603e47978eef03d20034109c301029f1c4479f41198006046407c85611ddd04660bd80030196369c1cd817f1cda046402f814f02a6084c1b083d287b7369c01d808d0a6e036c3da40059e62031c06680cb000a3bbc48e8f2f05fe14e470c80f91b4e00ec046853701b614f41ed8ea4800b3cc429580030a6e036c0f580051b4e03ec79782ff0a7614f479a8ea5001a15860be8e6d0a63008c08c8530800b16840028f388a73168479c80f101e6369c77780058a76001479a45098b4212f479c43318b4e39b211ac0f11c3203e4777930f1cda036c0528509036a06e42ab81c59a323b62001c0030b423ce406d82351e6a01a426183311c32071407d8f2f0a723ccc25d85611e623cf43498463100a41ac76687110501158607c8eef01f63cbc04685370b423ce406d82ff03d616d48564539838a0cc470c85a11e72015424685c5038a03ec79783311c32168479c82351e6a130c29b80db0a723c349988751101616d42774539838a123407d8f2f0a6e168479c81a30bb23cf434986ad11e914862958e06838b0cc46d38e190a6e17f40018331018e033406582351e6a009c777891d1e5e20142d08f39046a3cd426185370bd1009e70c8da70b423ce4261853701b607ec013839b0f0220140e28f3309da441c25885199db24c3479b450981b64c3c0528d6b0ba907160e291328663000c29b80f101e6369c777839b2146168479c8003046a03cc77780f51e5e1cec3a187f90f66142479e83311e621c4479f82810ccd0016295853d000a3a92284c0f51e5e1684268c5b51e7111761dd83d710d20fb4487439b9dde16546d34235846a0ace22e8e18846b353c06680031e7a4e1c799853b0a6e168479c80db097608d479780ff01f6369c159849d1e7e0e6c385948c893b131c28c439b9e66168479c84bb000614dc06d8d4f22a6158479b84c109d90ace7778805100642043a485f70afd08d600185a11e7202746a780cd1e7a14ec29b83230d2608d424385a5020908d68f191ff11ea17ec35540039e76000c79a845d1c320e6c77780f900c2021479b406181f2369c01d82350b423ce4262853721d603fc79780f91b4e023403485a11e72131429b80db019a031c6a784bb09464ad47998f2707fa4b1417d84a50c4e0acc3cf90770f4642043aa92bf2b5200fc0f98ea502f6018476c811d0a110ace16382fb00d20acc8f482231e1a31f42fe849d03e607dc76c811d1d490e6e04680690b423ce4262853701b607b4268839b20da009c6d380fb0b6a3cba268c2350b423ce42628537049a369c07d8f2f05f63c9c2fc8805100641ac3fd874909a23cdc1fc84b12b66445c24b852f1db2155c0d98ea489a3168479c84a326623c341188e60894712ec38f83fd1e6509362d08f39098a14dc06d8027100a12f4276402780e607ec29b85a11e72031c6a7906b210256a40bd92f7030615f47368115004e14ac37a85391c0e23dc79983f100be1f64126423580d2168479c84c50a6e036c79f82351e5e03fc07d8eef1b4e128c79b83f9096213b47468805100613443fd852089473cfc11a8f2f01f6369c07f8eef00d214dc2d08f390b1e128c42c88051002420440e95a90b1605ec97b81830a56160a251c2351e5e03fc77781ed01f6369c2d08f39098a14dc06d80cd0cbe128c79984d1103e16242ab92c489a314dc835908109a237dcad4852b1d4a05ec0c185828b1f3bbc79f808d0b423ce429b839b0d1a3cf211ac08d00d2168479c84c50a6e036c0668d4f06021a444dd839b100a200c4008eef21021d244138f4b0ace03e401f81f71e623b646d380851d4a00ecad48f37023a163c0bd84bb02e22c14799839719a208d463e45b58d263cf222ec0f501e20a7a01fcda7007e3c32001cf3b0006117479b84030bea386407a85b48beb3cec001845d1e6e100c2fa8da701f616d6797830105f616d479f45f58186168479c84c50a6e036c3018f2f01fe3bbc2fa8e6d0306070439f95a88c0714dc2fc88050bfb4204ad345f588ba3cdc06185a11e72131429b80db019a17dc39d8745103a202c27684bb1fae17d479945f780e614dc2fb95a888bb168479c84c50a6e17f4402880321021fec3a4845d1e5e03d407f80fb1c323bbc6d384b1261e56a473685f782f64bdc2a0802688bb14dc2d08f391a9e0bfc18082fb1e62) (ReplayFast.packedGroup 6 0x4dc12a40619e7a008c70c84bb008e038c273817b1e5e0a6434980611db2046427788030e92440405381b505860b1c79384af272210e41368e6c8233130c26084c51e6a3cdc95c8f3a80c31a4c25d80e302f613d44018749220206d40de81511cd900360bd8001001a369c0308ea502fa39b479680a900a2239479a8f331e720fcc233802301da30a476c8111038a38640dc84bb023215cc1ac41c580c23a940bd817d1cda00346d38051000202a479988e51e723cb479a83f308ce008c6148ed90222023c26181e900ca013409880611d4a05ec0be8e6d001a369c00080a91e66239479c8f2d1e6a0fcc23380ed1e7a130c14a8f0d26a21f9c0a6c80509d9013679e800120b60b0c0a68295245601347868f27083610741138786829b3cf479782990d26118416e8fc4809b0a549158f0d1e4e01342e78227084d04c60478f3d1e5e0a64349846105fe0bec79885ff1e4d046625d86b280c33cf40bd8061160a14ac6948097001a369c000807f25a202a46dd81191e6a3ccc1d48f3908d2446424787f3243a53444108f0d18f6173c1408620823303b4582852b00024b440548dbb1e6a3ccc79d83a908d2381c83588051b5e21642768f2f0d1a12b479f8ecf1e6d01860068da702f6018406340fb9e6a01a4261800121e201fc07888e7001e3cc48268f2681e33cd479f828123ce1a3431140c78002031c00e8089090e3cd42478f39098603b423280a91e663b6473681b703f6081c70c962f0f41031e00080a91e663b6473681b70fea031c232848f090e3ce41d480ed040e38640279146818f39b400080a903f64874966802303ba3cf478687f51e66173c0b9804b0a56150479a83a907e611a488c81312aa902a624680551e2e0a54a684061801a369c0bd811500462c02006c1fb02f601cc0c192f71cda045478f800c808b008c0a8400d80e607ec1cd83a91e6a060c73692f7022a03940bd81730a56008ca978f33251201048b991188017023415c8e6105863cfc051830d20b90016011815280071d14ad34001818e000c36280611dde000470c80f11b4e00340da800502f6060c2be8e6d06c2015c0a64005800238640788da700c603d479780051e76018477781ed0b423ce400584c5000614dc06d90a30e761d043a28783101647d410488591db20c9c2b3400d8002386407a8f2f000a3cec2d08f39098a14dc00685f10f0900360008e19001a03d479780f1000a3cec0308eef03da168479c800301b61d4c10283d702f63cc41c9857c8003001479d80611dde168479c84c50a6e036c046850909da200c40088070e921e0c07d8753014a0004022803b10a63c346d382951e5e0c9405440fb81f639b40308eef001606d40dc81c481f7168479c80051e76018477784c50a6e036c02181c1040e3ccc07d94a9014903ee00585a11e72033425880fa80c3000c06680cb121203fc70c8f2f050a01843a580cb019a242470c80f91b4e002c2d08f3922b2593c79980fba58a3cda030c0fb1cda032c06689091c3203e46d380051e76000c29b906b210256a40bf8ea5023e3a7c013852b1e6a56cc03040fb8016001479d954d1db207cc00180fb0466032c06689091c32023407c8da7007603fc79785a11e72001479d84c50a6e569c1c6873d05fe0c0417d87491e623cfc79395cb057218ec161964f1e6d03ee06580cd1212386404680f91b4e00ec07f8f2f0b423ce40028f3b098a14dc06d8f0d2b4e0e34165873d06020bec3a48f3f1e4e593c05384a31e6d002e00280030d96155c2b5800b036a4584001408582fe39b2013c11f0a823a7a005c0271dde03e408c8e19000a3cec07d80c30016021479a806180c23cda07dc0db0b423ce429b80051e76131408c8e19004e3bbc07c8da701fe3cbc07d82071e66000c2c3852b04263a943ab8f3105fe0f6a07dc5fd103d009e08c8e190b423ce40028f3b098a000c29b80db03f607b407d8f31004e3a941038f330426161c40f88250ed21e148b682051cda14c497b4213800a3cec066852b0a5e45fc79a4207897652a488040fb800a3cec0f685a11e7207ec08c8e190006036c10382050ea605ec1eb8f2f01f6369c97b811f02e615041268f34840f001479d81ed0b423ce4262877d024720742c441198b423ce40028f3b098a000c29b80db01e203d40798da71e5e3bbc03181ed001a009c79883d705fe1d4c3be881d08ba159c2c38ed90a5615445824027823e07b43ab83930a5605c42c3817b104a1e14102400d81e63bbc07880db1d4a4bdc927878121020462002c0030a6e168406d80050b4a3bbc0a7800d1e66081c6d3853908561d043c182050566003479985370b42169410385391b4e10ac39d87e104263bbc0018f390372009c76c8f37024606c42ab9354840f084c2d28eef000603c470c823d040d08d62438f34842706d40068f330b423ce41098da70a7244cc1594213836a081e0068f33000600142d28eef029e14dc2d08f3901b603ec0788f2f1c3212ec880874d0ea21e0c40590c31e7e1c4479883d7040d003600180050b4a3bbc0a785370b423ce406d800d1b4e03ec0788f2f1c3202349c3848d1e6a01a426183310a6239b4021823501461d1c22e882704263cc2198c003036a08f60dc91611db1053e0f581e91e621d5c752402783820cc2006c5a51dde158475281e900e614e403180030b42)) (q (ReplayFast.packedGroup 6 0x1dc44139051034e0be41e1838507a63cc211ac1ef00760374001847903ae56a4258873b0e8a3cdc3b8880b2bba155c9628ca3097e3cfc34684f28467078c79980010185078e0f180e301ba3ce44728da683c706d400082331d4a078c4728f2d01e23ce479a84650986081a0f1c1b50006369c8998f390b523bbc0f1924e846706d40018115031e1fd479d80051b4e44cc79c85a91dde07b4118c20503c71e04840909f1e79075ead480dd226106366d3800300f5014607680032b521cf43a087490f0648048838518800b0454028818d000905fe0008edd05fe3cfc4738f3080fb369c001807c82f7538c703417181da000c92782070f0a3864405804d09d9053600084bb206e3862078c19b2af1030e0cd80a88167283c3058a08810b0fcc3f6906b0fca20149a88f0d052a3cbc077869308c50186030961d1469018630583ac807f000423384751e6a3cb46d34027944a287a006c0830a65000e0018f39001a00262d48eee8007009c001800d1dde46f40bd8001004e0034777822100c202ec06183d51a9e000c3d080091e6a0b0c7f982e905ce3cbc3d8803e80c3009c001800d1dde46f46a7800102f600347778003004e1e846d380e907aa002479a84c300d20ba47f98f0d05be0b9c0304079848e05da037c3d51b4e03a40478d4f00de0f841f28f311e5e0bfc6f9406f80b600044398f0d22aa476c16f80619e5e40d479340278006003477780271b4e03a40e58ed903b2002479a84c300d200046a785a51e761c240f980611e66016c43991db20b600fc79782df210250b479340618006003477781cb1db2075473680271b4e169479d81f3007a002427384130216023c79a83f301d2130c03c87b521d6256c3a282f9095a45d440589091e6e13cc26f865f1e7d009e001800d1dde07640048f35098605ec0008d4f259a013c2328061004e3a940548f331e7a169479d87090a5e381c83588051b5e476c79740618006013c0068eef1a9e01848ed83e480c33bbc0e581d903aa0a646a781e2804f0034777800302f64b34232804f03963b640ec80091e6a130c03480011a9e02a486a85a51e663cf40bb8f3b0e120fcc03f81f301e204c4173869f069d002e79a95b308923cdc65182808013000c0bd8009090e4b32004c003001a3bbc00480b31cd900266d380091e6611d4074800d1dde05ec0bf8ea50a823a7c58280331db23cf4005913b119237bc79d8f371e7e157c256935528461272005c17b001a3bbc6d3817f1d4a15040bb80091e66009c74f80330016000c04a8001089e0a2c023c913053d002e6a78177050611d422f91eb03450026001800d1dde05ec6a783fb016639b40bf8ea50a8211fc9c38177160a0a0c7f493671e763b642b88f370abe3cf403f84790e023282001c0031e66011c00580611d4a019470c80e3001a3bbc0bd80011a9e02a46d3817f1cda488c7988085044201bc0da81d70b4a3b643848f3b02220022042c00102f6003477780031e66011c00580611d4a02a46d3817f1cda488c7be804480131314004904d1e6e3c9c31a830f05b20af2030cea502f600046a7958f00461bbca8080a92a5e02146d3400b80063ccc023800b02e2369c0a6806109ce104c0068eef1c3205ec0b9802b023205dc0008f3d00fe005479b8213050218048e68cac82e300347f08eee829b1194030800d1dde002c70c817b008e05cc015811902ee000479e807f002a3cdc10982810c02153c299401589620052030c00d1dde002c0c58e6d1c3205ec5828ed9037a05cc08380031e6611fc8828fe91e76002479b400b8a8238640068eef02f601848318e6d008634a476c81bd008e05c40158119003a14ac07184e700023cd4034800b1e6e4bd423280890825002e0068eef02f6418c73680431a523b640de8171020e00c4000814d1e6207c48268f27061e002a0a6c17100560c4c48986ed04010186295804700063ccc70c800d1dde1bd416880611cda010c0a681b51e7a001c03f82331226152c2a08f35046211b4a3892f50a663cdc26f8280846738640018f33008e01840a681b51cda010c168852b001a3bbc0bd83a106ce009c118cf3d000e000479a846d25ea3cdc4a780551b4e480c1408213862a137c893414d9cda0b441c2800d1dde05ec0008d4f04420f541f18f31074206b41b38ed9037a1de4793830f058254743259242814f369c01d805f0a56139c1ff840107fa0feca878f371e6a104c8eb8ff880c3000c799817b00460454a97404780063ccc0068eef1fc20a7a00ac03b21d5000e001801188e63cf2001ce190976011c00880150006018404d8f3707ea108c011802b003605ec46c8153026e39b2030cda70976011c0068eef023243aa001c0111b4e38643f48002802b00446d38f2f1c3217f425d874b0ffa2014425933121860b0c1638f0d1e7e3c9c11894cd06360aec79b86271bd5004670c84bb008e018400d801d00a601447868e6d1e7a173c05380111e5e4cc49a1874b002a568a008c0110469029e79e85cf0976011c0068eef02f60004a688119029a1e2c3f39351014e10a2008c4bb008e0034777843b07e6004421282810fc625843f58f3b1c0e14bc29581c59d3e3a92030c00d1dde3cf4003817b0002022403081191c320a5478684bb029a1f9c9a883f30469053625d80e30299046626384c51e7e258479d40a7802a) (q (ReplayFast.packedGroup 6 0x369c79c8f3d086e00f407484c304ba01dc643873b020e1fac119800b1d4a14f40d5401387fa14ac04d80030002023401f846508fe12342448f351b4e0fac79c8f3d01d256a4261873b0fd6110c2248013050208cc26f8ea50a7a3cec1269126807f0ff429580051cda000c10181e12c12150479d8ea503ee54543b587412b5200fc6d3420384063ce4118c0730011080e10182311b4d08f66518362840714ac1fe8f350406038c00180051cda010c03b84c30e761fac221801304663a9429e8f3b00d2023404d8001047a137c06c824d97c60be47a58f30847b3cd4261852b00060014736804301c601dc39d87eb089208d61408f3c8467000c96b876b29fe4cdc76c8e851e7508c61fe803e84070ff42738465007e104a0f0c4652c12119479d81e108ca0ff426d8ff1238e3fa40008d4f1fae4f2c48b85570b7e13a41018f392c6651a421742038a5600147368003098a15041b28ea483c702340028e6d0006000408481f70fde0be476a41e193263fa20eac5a91e7106e625a9110833714ac75293571e6a168cac84171800a39b48b687670e9212dc987414da2da3a92039cf3509a600046a780731b4e123c2d185051e7605c470c804f20b64c743d04073829a3cd40028e6d000601cc07281a90e761d043f58783033606d40e08e192b5e45f42b292891e7611448b28ea4833700040dc8f331e7a24e479f859f033632220dcc00307fa3a141788f3a83530014a3d8e6c829b3cd40fd80051cda000c76c810b036e079c0a68da7007a03940ea87810efe42043b98077035206e494441d583f63cd40a68da701ca00147368ed903ce06dc0018204829b3b6400280010b463cec0a68e19009e57c4829419b80060c541908f2f03363cc20dcc5571fa1066e0758202831704242979323266d05c6004808d099e01a40028e6d000600040f680df038243d417c8c88829b00147368043011a133c0348003021607cc0de85a91dde037c883916321ea1dfc16182f90ee606a486d8557054a44e48668f26822f14ac297809d160a3a92088c00109b2246a073cea502124cda061c2bd2bce0edc00f8035279210da02fc00100aa022479c803b1e6a3cf423688dd00be027479d84e50b220a0430088b6813b14bc2e4405f9e723cf423680070002017c34686931e7e4654797405f807e100447a842f08720a547a1403f80aa10c201dc03b07f600fc02a8481086100fe01d83fb1e72001473680031b4e00f4074847f08b612fc79e8479123200fa02cc4b10862016c70c403f800e00042798daf0d1a3cbc76f8f3e80773ccc79c803f0b4a3cec262803b1b4e121c0ce855524de0fda01dc003000211d442780e900821d1479b880b013623242798f3d00764f2a01fcf33000a39b4293803e80a3275414f403f9e723bbc07680051cda3ccc0258003007e3cec0f680511b4e121c7f48f37095a444470c92cd032a3a948218057836a1e82028c0ed000a39b40018001109e01043a08f370f063fa4102854f0aa206d40e08a1d1c324f8405c403f9e663ce400184e1007e3a940288da700823cdcb04854f0aa22874878807f1e79014624381952225010642790a7090900fe2708f391dde03b40028e6d1e66012c000806503d2410c0da81c1036e386476c924701b20be40208f37007e11d43d08da680832324ad882f4807f024c26084ad1fb100ee346867d1e7d00160208057000a43fc7994005800a00fc6d380591c3200ec06e800300a23ce42d485a31dde3cec02f8f3709960fd425a809d1db2039c06187fc81cf045c79b80052baa125a061d081224502760dc854280bf010402b80051fd21534022405180ae0104002803f1b4e014426284c11e76582479b40598002001481b4041800a00fc6d38f3500ae010479c84130986014479980e9000a000c000917b2ade38641fe95a91e6e1d142588e148083015c79a8005007e369c2d18f3b00823ccc02c818f0a9a3a9429785ad11b90166002957e808316a477785a31e76001401f8da701ca0ea479a800308d6010403b873b0fd6114488c8ea50a56166a02bc0050aa20112028c0050006053442790a710b900fe0cd8044800b000c00081b500a2386402b81d5039e3bbc76c808f03ce0164799805f1e7203b410287812102213c6d38f2d007e001479a8ea500d20fcc261811102e1017e02c8f3300a238640ea8eef039e3b640f381b5000623946d380e5046101660288e1903aa3bbc0e78ed903ce076c02b81b50002017c04e80031a9e039410287812102016478680e71e5e029e8a2870880b3353c02c405f8002017c04ec0c31b4d017e0288e1903aa3bbc0e78ed903ce000c0da8f3901da08143c0908121463ce423c8f3c80a306d40f18f330466369c0538eef00be3ce4028846521fe104a028c0dd000656a402887411e761e0c178405f813a3b640e880a71dde08cc6d380dd03c63ccc02f81b5000600046a784890b461c2479d81ed031610bc1028f350b96499c32487810a0a3cf4041883b09b20a04245418b88fa135482a92670a0902760538eef0466369c0f18f33013a000c0d0910703c21e041da90810ed256a4232818b0006168c98d956f1e76063c1fd8ea51e6a044499b418b8b564e1c20940a78466078c799805f036a072476c82351d4a411c0c585a91e72029c8ee42358b52369c79c82351e79069e0f780030eca) (ReplayFast.packedGroup 6 0x237401d8f3500163cdc26483f900060014736805f1b4e00f407280770e761fac22286dd210201a404980011a9e02440f3814f03d63b64798811d23ca239c1cb8f3f10ee17b401b82230e3a0434087880f2b39024604a800b1e6e132403480930002209c17c817f01b23cbc2728f3f012203ee9158f2680bf026c028800f0b46017a059c0051cda0704054409b9e66003c0058f3700763cd426480051cda000c2d18f3901da12b402084ed1b4e200c40387490f064c3c70c87a1259a06d40ca924f1d49023e21280738b96068a028c03b1e6a002c79b80051cda14ac29e95b301363a92007c0051cda003c799804b08ca002c79b803b1e6a0fe426480030b46153c2a88f3901da12b4276880520d61f9c79e8ecd084a1794059400f88ca002c79b803b1e6a0fe42648069000a39b400180010912123479c8da71e7a03b401e8077000e01f439d87eb088a0a044738f3103d637040078f26809b121c0208da68077168c29d803a80170014736804d1dde002c70c81c1015201cc24180512c123cea039c00b1c32013477780051cda070403980a880a3013477781ed001638640028e6d038202a406f80031c0614ac2a085e11d49002e0268eef00163ccc0028e6d000600040288f3901da023c25f84dd1e7604640f68205036a06dc3d090531db2369c00e884f03621cec2ab8122811f014479c804d1dde002c79980051cda0494047852b0a7614f479a8ea50986119c88c809b9fda45b2047c12500a23ce40268eef000a39b407d808f1e6a3f5c7f492b90aae121c76c924d1b4d023e092804d000a353c0478da70f4243441db8ba7017e1594253408f8006014479c84c300d204940268eef01360014736800101b20be40478ed90aca3a140199018811f023c0f381b70ab504960268eef00a23ce407680051cda000c79d81ed267e04660058f3300061e043be9081031a213c6d381191e6a121c7f441198efa063407d800300163ccc3c09081109e369c8358f3b009a3bbc0028e07022e027422880c7818e3a9207dc00b1e6611942338fe91e6902ee3d0931d21a101460268eef00163ccc0028e6d0006353c26980730806120c4a98fe9238e58d494a93050a9a1c24106802303a62682026c5a90002000c04d8f3902f6013405d8f3509b623240288ea500163ccc6d3884f2102011e79c8da701d2018c00080471e6207d414f8119123e37047934051832605dc02891268177000c0058f33009a369c427908101d2018c0bd81251c32000405d8ea51d3e064c1198177003a3b6404780fb03e607c479d8f3107a236f207dc4c30136000483682f901b2137c79f809106023c9c9158f2e817705ec042800300163ccc0268da7109e1cec3b29337049902160028e6d020e04240e2404d824a38640058f3301360004027819d011211942438f351e7a01a41f984c3009a02140eb84450502137c5f180bb1e621d9407d8f2f0d260bfc19782c3257a3b640f8813081f7026c00180010426258475293371e7502ee1f980051cda012c3f1880126a210947868609052a118c0778f2e809b067400081251c32013c04484871e6a130c0058f3307e601a479e8465013600147369053264e06d476c808f0216013405d81f303de3cec07d8ea4837b000402780051cda3ccc02580031c0e0214829932720b606d476c95810216288420d813c82f7002c7998003031a1cec4278da7033a05ea0c6c52b00163ccc3f587651c0e3cd429d803f1e7505ee29581251c32002c79980051cda000c02792cd08ca121c79a8f3d00d20fcc70384c3010a4c9c76c808f021605ec0268ea503e614f479d412580163ccc092852b031a3cd42d48f3901c612ec70384c308ce3f6a0c6c18d01c6078479c418d824a1504752853b1e76136c29580051cda06340de85a91db23ce426281e2824b001473681251db206f40c6c5a9015104960058f33000a39b400182331d4a04242d28f3b024a380c79a83a9266e14bc3b687d5223211a479e412584663a942d28f3b03ee0014736810900ca02340058f330096000c0008f3901c604942628f3509b63fa476a8465090e0be442a818c824b119c2618013a66e14bc3b687d52231002e0028e6d0006002c70c8013024a3cd41188f390152038c0e081bd1dde3b647f08da708260f7c39d82331d4a1144126c5a51e7508ce08e8e9e8463002c70c8013024a08c2005c3fd00b610dc000915504ba321c11991c308ca122479c824d0016049479a8da701d201f442684c31e7a016c000905309ba137c0d58f3f050212a434686270cc908ce000915500b6414c1fe82330949093602d83fd091a10c2119c3b71a9e02fa101c1b522f5078600084831fd216a477780e501be369c70c804f21a9059e85e807681533ce407180051cda010c00180a91b4e059c79b90672401059e0548da703c23ce40028e6d0086000c00981250826059a054c1e11e7200147368003000201542468fe101523bbc0ca8ea50b8207a4258911083c33ce40028e6d0086000c79991332202369c3a5906b0ec2075c293813c83af0014736810902163a9476c819525a22c142908f3482cf12f40eb412588fe3fa201fc0051cda000c295854102ce3a92005c09b000245548bd805b001611fc8e396091fae4f2c3258125056e3a82005d1c31e6a016c000917b22aa0ff429580051cda000c232848d0912))))) (q (q (q (ReplayFast.packedGroup 6 0x1f543b58745026a5452008cea500223ce4004c00f001100460058f37001e3bbc25884ad1c323ccc02d9503264e06d476c801101d23f846d3401183de139c0028e6d00163cdc79a84c900d2003c777809300063f846d38413007a01dc03781a70e75003e0028e6d0006000400781ed00263ce405980ed1c320044799917b036a08143c08769006e3cd402b80e6806f004c79c80111e6600ec01b800b1e6e0fec02c403b802602cc70c8037007601940318ea500fa369a01dc00f00263ce4076800b1e6e132c0f68093000a39b4001803b038643d201dc0111e6600dc01d8ea5009a015c0288f3f0602013c7974057806e004c0598e191e6a015c209807d832a4b3202bc00b1e6e0fe4840906b00263ce407680051cda000c47b809b2a0a369a028c3fb0a825102026c013016638640088f3300b602540078f3901da07b42c0800b1e6e0014736800300021e04402820504123f8c0da81b7064e02c476c8f2f05ae0b8408e93af04564b542b4403b8026003c79c80ed03da0014736800300763cbc0278f3f009a1da43c0933e809b0014736810900223ccc01b800f00060132027c013016638640088f3300b60c1c07d403b800a39b408480111e6600dc00780131e7203b40058f37099607b4049800302de3cfc01d84f1100a1da4026d16d266e14ac55c8f348077004c2684011802602cc70c800f1e72002c79b84cb03da000c25680411b4e004407684ed100e1e0c02b8204806f004c79c800b1e6e000c01d8f35006e0134799403b88ca00ec01b8f328077002c79b83f9001e004c79c80ed0996000c256804109da369c402809b20d623da01bc465002602cc70c800f1e7203b40f680030002123403e878104060812009c00f03da002c79b80051cda000c01d8f33009601440098465091e120c6d38f3501ca01dc84084b8802700ec799800f03da002c79b80051cda000c00981b91c31004e01b80510076003c0f6800b1e6e0014736804f1e6a004c25c809d0ed2029c944404f806e01440058f3700763ccc1fa80051cda012c00784cb03da024c00180011a9e013c2958541007e3a943b5806502121d64393933b01ca3cbc0488da6813b01440028e6d00763ccc025800f03da002c79b8003002612e4835908100ee56cc04d8da6809f43f4010803309aa013c999870880bf135499c804f9eea02d201bc03700163cdc01d8f3307ea003c0028e6d1db2157cacf877b0ffe445c25a84151c3249346d392cd0f424e248684037800a39b401d8f330096003c0058f37000600dc76c810b036e157c02f813c806f00ec799800f03da002c79b80051cda000c6a781b91c3200dc07280eb1b4e3cbc02791450e120b9404e403780060014736800b1e6e003c0f6803b1e6606e470c80371d4a4d7c02880051cda00ec799804b00163cdc00784cb03da160404980031b4e018c2ad906d036a42049d7807722ba15a4944851d21f900de02880051cda00ec799804b00163cdc00784cb03da024c00180010212410c01b87ef036a3864295852f1e6a4f5c87e40a7a6be045c0a6401380763ccc0058f37001e132c0028e6d0006037c0728e191b4e4d7c7528f3d021211a4009409d83a61e4202fc7752b3d014602f8da700a2123c000852b01363cd487e82f909aa029a04dc00f000a045c297809d018d017e05e80051cda00ec799804b00163cdc00784cb0006026c23280770e76120c79a916f08a23a9402f8f3d1e5e001c63d8280813700ec79984770076014429582f91e66003c000809b1e6a135487e80a7805e036204dc003000a39b402580bd00ee1cec17c800b1e6e132c000843b22de11442f28ea500be3cbc11a84d90d4215740d14051817a0014736803b1e66012c0058f3700060144752809b1b4e029c0608f352512059a060c54108ee2372053c0051cda00ec799804b00163cdc00784cb0006119403b873b0fd644642418f3481370144752800f0b02002c0028e6d0136041c0858ed90366459c967409b80a23a9402f8f2f052a3c3406080bd00763ccc00781ed00163cdc0028e6d0006000404d8f27060a0c1c1138f311e7e18a488a8783012e02546ff820481370144752805f1e5e0be401d8f3300163cdc0028e6d013231ec79f88511e6a4d7c70c84b51e7a4c3c8bc893880bf000417f82fb06023cc47938f3f01324452028c0c100163cdc01d8f3307ea0014736804b001e07b40498003021245b487c80511b4e05c470c809100be3cba048c04f052a3c3411380fa80bf0bfc17d83011e623c9c0888f3e80a31dac3a081a88077014475280051cda003c02f916d0ed21e0401d8003012202f49274091801e0144752805f000a39b4084800b1e6e132c0f680930006353c3f7933b01be03947978e191b4e013c91880a680bf14ac297805e80a301446d48da71e7a11c479a854126ad017e9ab8f3480a300ec028805f1b52369a02fc00f03da00147368003007a039439f807680a3003c0028e6d00063a9402f8da7007a039403b873b0eca1144028405f8912000402a819b21aa2372028d16d1e6a14ac9ab403b800a39b40da81c122fa386201bc4b51da5003e79d803b1e6a003c01b85cd1e7100de2d18f3a801f3cec2d18003000a39b479d805f1b4e00f407280770e76420404d803b1e6a02cc70c805b001e3a940f48090801f3cec04d80b31c32016c04a800f00a2) (ReplayFast.packedGroup 6 0x60c73f931b022a47f42f1407b856a28f2015c08104ca020402c802300aa015c02f864d00fa01ec00b86ef0e2602142818965012e006c01587a523fa57c2042c05700be16aa03ec67709f61a9203dc05f00020204368864d1f9e4fb403d805500d23ea489a855480f7140c1a6810480f3005c5b283bd20fe30d202ac0790dde01642a680690c9a46d403c86c10bba176c7fe807b002e015203dc00100d2017c32686d1032e3f3c9b8819f06920d6c0bc40798da2015c2a680690c9a46d403c800100be176c7fe80230bba014c218807b26e2067c38b87570d9901ee01780570da220649a040798002015c02f80590b6e2f2c0da815f0e261c5c33c916b130a0a7c1c28819072a025c0038dcd1e023b9c4308eb880ab154c66a4053aa321772000c0690c9a1b4400085dd28ce1b2436080552295000603c82950522014c132855321a254e42a6819500ae017c326943100b20134356850309f65424034868b000201ecaf883391da901ee711807b010a01f404195871cfd021677a8e1d038239ba03ec303045201f47138e0b1c6a38c46fc80eb03da132c665852f10b61794917407d8af6028203dc07b01062b345618aa314a612547188f53058e3db203dcf551ee238dc93e921f0606419203cc06900ae017c326851528ce204c2d5406980ae017c27e85aa80af01e417183230c9a4f9c18a84e5188a017c0118059094e022c2cb8965027e15442a78097003600ac017809502a601a489d81dd051e090c44380571e7901e693985970c9a168c356834106961a9427285010046017c02c86d101161c24385871100d2379c88f828f012e03441dc801703ba55240c7823880ef140c4b240738b322282037d1a711f5017e32685a9059e1a942d288fd0c9a16a4356805f24ce016416a816b0692008c1dc405f80be19342d485a50d5a1b4465c839f239a017e02f821101024f7a034c96501025502031c08119a9017e2d495f700be51a432685dd28ce0bdc2de83411fc218e4452827906ae001c040855880bf519c21c8813054101669bf86d12392141c16d40579bca39fc9a58e79075639da028c2812815013e5828dbb22bd013615d944b062d011e1a491a907da0a8c64f8b7b06421c3407e8bd28083393c2f58e48807f1c4c04f803b8d860a5a01ac6d704ee17ca010c035004209ca01bcb8304e1004e9a7831f0291004600588fe801f43941e887168017164c1e383210e2d002600495bd06590016af68f80800700040048da70022002c79b8003090611fc79c80411e6500060048da7001e3ccc23b80131e7600040028e6d0012369c01e80110006396401f4013800214ec00840018002003c799800908ee369a000c0051cda00246d3803d000601ec0058f370002003c79983f5000a39b40048da7007a1cf43f2808e800300dc79c80110026116c010800f1e66002c79b80011a9e12d402f8e18806f002c79b800f1e660fd40048da7000603a423a84ad00e64bfa009c00f1e6600246d3801100163cdc00184d500823ce2007c01107f6004c295845b09c23cec9ab8f39288200246d3800f1dde002c79b80031a9e00dc0c98b0502ee0a0c76c85710abe3cf423c89f6806f00442708f3b0012369c29593571e7203a479f84bf000a39b401e800b1e6e024c0018ea503ee00dc797830120b100de00884e11e763a940fb80091b4e03a479f80d700c6003c777800b1e6e024c0028e6d000600dc39d90810eca38a40b28f31070a488201bc0091b4e03a40028e6d007a000c03a4013801e3bbc0ea8f3d0012369c008847911ba004c2a08ea48027000c0048da71e7a11e40028e6d007a03a403b873b0eca420427380070022003c777951503ee3cec270804680130024008800f1dde002c0028e6d0006121c0ce8fe1259a38647c280230152270409c8a008023003c77785a900223cd40058f37000a39b40018f390ba256cc3ea87450026369c01e82528027004c0da80a91c32003c77785d10422072c0ec872f00163cdc0088f352b661fb43af8f39000243547f081bd1e79004e0048f3900223cd40058f3700261e8470c80e309621734b16401380123ce40058f371e6a13246d38413001e3bbc0058f37000a39b4001803d01d2010403b8f330e8a202c27684b12a063862008c0130a56003c7778011000a000474f81930056048408f8079024d004e295800f1dde00440058f37000a39b400181b50026369c01e808504663b642d285a91e763ce420981f30abe03a4a9f40138a56003c7778011001600046a7819102ee2c140b982831db20074044854f0ade003c777800b1e6e000c2d28f3b1e7a157c03f8a2e80233cd40078eef1d4a0044297824c8023004c00880051cda3a94084800b1e6e3cd41fc84c900d2003c7778093007656cc02687670ff61d246b584990aae189c01b8f3b0abe3b6402781b50396386402180a501c202ac3908f2f0586088c154944b1e4d013e0078eef08ca36cc0d8404d80163cdc79a8ea5002200ec1fc84c90896001473681090006000499b94ff2c523cec76c8f31012e239c11a403b800a39b4084800b1e6e0fe426480030002353c3f687f10ff61dac24c933729fe58a43138f3b1db23cc404b88e7250e158c387825880273a9479a800b1e6e001473680031b4e00f401d85b1002656ca01dcea51e6a14bc79d8037801e169477740138fe2)) (q (ReplayFast.packedGroup 6 0x1a0c36186e5000a38ec205400589be38040658ea900161b0c37285932af61a0c46486c1063e0c8432a8493288e068400680170a66008c00081fb068e177c00b824300f200142d9862b186e211442490110fbe00ec5a5908d17e500ee99a8546801b38042c9800d0076085c4c0821f045a036438b87190d061b0c20586e4807700342c9929b2aba00ec1a887191f520f3c081803d81fa261201dc03b2aba00342c9803d01a6010201fc60f0c2623d201ec593007a032caae80fd007e4a6c4c2403d8076557400685931c02264436186e500a61a0c01e4053801a380406c403faaba380463d403baaba164c01f8f450e2e1c6418a8103007500feaae800d1f52040c4a6400d80a6164c06b80cd001a557426984d9007e08b2006c16d019a035c02985932536085c11680b709a6127c26f84db28aa080415e886b054e1c64361841723ca0f8c018801d258e00348f78984801b2614246800c80a7164c94d83af2792014c02d805722ca15a402c84d302da127c26f84db093651540d6955d0e3200c400e821d264e0f8ca8992c7086e0354006c49104d2002400640598b26014c02d80570ad238041d78059017e1ae438b800b078e38ac4c0863b0686557407b887880b7164c700903d00b60cd44a6405b84322e6202cc59300a6015c205856880af147c0d640538b261b942b682a70d7a147426f8053094901562048d3680a70ebc05f404d848602e2020c6a3007b061c8ab402b9c7a38fc2f78e1a804f3d047d685ef1f450006000805f004e13f4aae4027800219348da85070ad21644aac8de70b4610e2009ce2f1f160fac77d8f8f1ea23dac7c184cb03da217a000c02b24de00ac8e6864d005601347a1807b00d2004c013805500b212a4029807d08620fc402d803d0a961bdc000805700be172c345802326360174020861d10721fac03a84711ae635d442b8d6680eb10ec4558dab1752058476240418bd610fc0208e5b1ada0604455405d91ba11c46b98d6d0bd6024a013c02b0c9a01347a1926f004e004e8e68012804f01a4015807b000201542a58059095201f402e926f00b600f446e847100ea009c51185eb1b5901d6034802b00f601d403ecffd0109017601e802b00aa49bc02e843f011601d6094800100be4b9202ec06902520154000805f25ca22aa02dc03d00b201ec254802b0a960154000806900ae017c93780751cfe016c216805d0122022403e8fb2812310fc045ca2b0aea282203ec52f1d8d017602e88dc80b73ff42a5805a80bb10b40138a231f663c24763843d03da062a01ec02b24de1934034802b0a96149403a805d00f63ff4000864d009a014c02c807b095200ac2a5805500d2017c36891cd1f163bec6e28175030600f47588089077e1c24918852d1c5d01d603d805500d2008c98d405d8056152c32680690a4a39da026c07b0056152c02a80691ffa013402dd1cd02e9013602e807b00561b4436480690d82452c02d8ffd0b7655bc2db854b19f2175c2de86f700aa000402b805f00b201f40268de500ea02446ba8d670a5e024c2f585e71ada022c6bc40939a46345c24a8cc48123172c345890080eb35c47328e4d1cd606040498088809b193402c805f00ae000402a802b0a9616f42db807b0bae01a467c86c10b7655bc36886c9229600e402d805d00fa3ff437b85cb009a01d40488d9702fa3602048c183019101d62e5864d00b2017c02b80690002015401586f70a9616f42db807b0bae33e42dd956f1ffa1b4436486c1229600e402d805d00fa01343458075030611c439c830a80eb01742e5864d00b2017c02b80690002015401586f70a9616f42db807b0bae33e42dd956f1ffa1b4436486c1229600e402d807d009a01d42f585e7012205f46c9808b1b3902466c38d7b01170c7c8e6828c80eb01a4360802300f61b44364914b1ffa16dc02a805f0562240a026c027011201d4026843f146e28ac24a8a08809b358c6cb8d811b4607040f4916305860b240268db880eb1a2c045807508e20244049852d1c2d024e54681b503620ab2048cdfb038251ec8408ec30f020bc2044c9f713fa12544f9407581160224048807512023a62048c9011e0901d604984cb0a5e07dc776905900ea0be439d87430eca20840b2861d070a4bbc1468ef08113384c0448e0e81174e6c07280dd1c2602262978df080fb10b40138875083e01f47858e471d960224792407dac9601f42978e431e0e3c8c044c1c1151901f66fe8e9b1d46070498a405d8056152c03486c1004601ec36886c92296016c01c8ffd0b7655bc2db8cf900b212a437b80550002015c02f85cb1c22021402e8e8f1f663c247d78e45085a3b1cb25807c810b152c9f2405d9c221a2c0428089036a01742388f031d1207047204089811211c441184330c490226781903b1d8102167088d991bb635cc6eb8d651b0607b40be807d8a5e178203dc02b0c9a45042ed405d82a204bc6f287391ae500ae042802b00460154000806900ae017c02c864d09ae01f4003808924ce0edc40c808b0a4601ec7a9832b1b8e3bf4048818126363acc2f185db022a01744e2407ba4ce0edc326807b01224c6c2f185db00ba1b1c36085bb138a155425993a881234b9469495f103ba556c83985e2811f15ec67f408980560dba03ec0010c9a016426b802b00460154034805f1b9a3c047cb807b05e6) (q (ReplayFast.packedGroup 6 0x4f3200fc00123a900662c984d309b21cda004c0052aba00c426c8009008a154c011803100120014aae80191a86164c00685352bea15448ea823b02aa4dc4081801f1d5602e41168e61193a114c31882ed1aa625f2018c009078e1b0c0ab86e4804b002c34483c680330024002955d004a0f1c26c80190d450096aae85930d8615a401189cd27990066002859300160f1c1d3868880130014aae88e5001a164c00486c30d7215a4372802309a6074486c8015094a00640128e53003a00042824025800a55742c986c30ad2134c700870d11fa42ec155401d804600342c987191ca6101c189831d1eea008414d40198aa24efa00ac00d0b2614d431880bf0e32394c203915108690026002955d11ca164c700800b078e136400485690dca07441d3883504d6471c25086310e124ef43688c9d2ade068c6a48d5508d6354a004c0052aba0f1c26c800b0b2606d447295f5001a380435e86cb0a2e1474202800903a2073c38483a7106a31ec06c90e504d6151406d86270c9218cc43c81a3003a008c29491fd007213341f7825111f2028c3a3879b23d253ea004c6cb0a2e1af4202851d0d8e0014aae83c709b2002c2c98717036a57d40068e010ada005413593750c621c241da83b703b63cac00484ff1b42151400c801d828a063c1bd40198c4e2394012815323fa00e475581a303fa0de426683ef04a223e47e991630e8e0f2c3cd91e91b69005600686990d45002600580052aba164c644856c800b38042c98005001208540e486e50ada1b0c005820100210026002802303320542002c0050012439c02485931c02084413f8ab48013002401180050b52439c02485930dde0e147008557003206d40d58011046e12fc26f868109c645742b68569009e15540e681cb0a3a119400e899d04de0b0c00a80310076496c21b8039009500c603f803700620104299404b80a6015c0258e431c8a05a46fe40579bb236140b48ddc8097037484c8822802b16a41c28015070e33a401d40158b52496c6f28e7b1cf200546b7401d8b2615a435e87090a3a1b2c2b681a122ba155402786ef046e06ac01190e700921954700801d1c7640e402b834700960e1caa2892080af47dc040404b801a008c2c98347009615e41c08c5b19ea344c19484aa809726e456d8137162900768ae855508ca164c2b6804f0dde08dc01183850aae007432982c3007601fc01b8ce9006214cc1c38041826e018201dc03b00823a2c7d78fb11c86012c0a54041808237947278e9300da3a42020c04b00a601047638ec9029637f2020c1090081014e7d98e4702963ed2020c52f21ee4cac2c2403b9f4e3eac7438ebf02d23e92018c07f2c3500762c985690dde08dc005804901861474329893505d900660048023000a16a40248593001a088411680ff01f203cc00c81c70c7618c443c87090d7a1b4420b8031003a09cc15040198b2608b41c7802300921bbc0068e010e0a069464f83b9080a4aec22b937505da111c36685550a3e1f3419e4009a39a00167008593000a002400c93a50a96153c9c09393073216a45f181a301f2098200cc00d00121a6400b85930a660064020886b078e00ec361856911920f4c18e95bd0005010600c80091c0219dc19089651226014a01dc00d0d32005c2c9886b078e1b0c35c85690dca23248f291df1b42488c1e980d700760844205403b8442015c98e83c11c722c6a00cc00d00121a6470085930e2e1c6436186770cf215a437288ff08150026002800900b616a42c99393001a1c6438b86c30dca380413380170a6615a4842913523ca4dd446484930caa00ec02081a3193a582c2998bb717ce2f3c00c87c3079101062c987190e2e1b0c2b484df00820be400686e51c02099c00b9085226a479424986552726155c23285510442015c0da8f6f0006017c71a8f991f1e3dfc1c485eb09860ef45ef82072389017e00180671ede017c75a8df91d5a131404681f90189017e00180671ede44d40fb805d1c423e348118f7b1c5e3dac2628207176e2f7c9a491c480bb07dc267852f12ce206a02dc009226a164c38b86c30dca479438c856926ea23249c98023000a00ec06d821b042a040407c80f30282119402c8de51cf639bc7388d6f1c9639f473b808d098a0bec0fb852f0dcd01664d481591341002601d80090196014e07c89848013003483483bb000a00ec00683c70d861b948ef805301ae0c7402c822100ae07342d4829f0b264fcc011886b078e1b0c37291e5034215a446483a30532002413482430a6600dc83f80ae80b321ac1e386c30dca164c2b488c9000a08440d6819d0b5215440d1941306d9014e2c9800d1c02103406c403ba44603fc2c987170e321b0c18a856909be0102002c00d0b26000400280ff00a6488c38c8315007638ec7ca804080770c540008593042208b426f803b0d11014e1a78142800b00342c980052cca15a2002c00d0b2600141e387190d861b948ef88c500a606744c2821101ae102a029c593000a4fcc0068719078e1b0c37291df118a005c299886b1192103402980f91daa0c7400440538b52014a02bc1cb0255014e0068593000a4fcc38c91df10d6232406a8de101ae3c8424840058002380426f9375000a23fc3448631008203cc011800d0da21c2492c83b8808338042c98ed517c60a4c372403b84360b4a002c4df0016) (ReplayFast.packedGroup 6 0x46298c3b0c322d0c01b8aed0ba6219c3e38673254e1bac5c0801110f900de48a87d280174fa40058573172500ce0028cd480133e240c28f908007000c00480331a72153c47a40338006002400081a30a9e3352004c033001200040d184fd00720ec4453903d12e600da01cc039004e02b201cc001157615ec67b403780e6532a019c00911ea00cc0568d2d010230940118b7f048642343df887106e61bf2019c9770071002669380090066000456740338066008c01b8b3b1216300c9d68ae70fa6308c955841b182100de0198037275a0dcc37d88670f72423412180b9049e005c22686ef234e16343c689288067093c04140098002068a003cb7f163e4eb469640038006001c288800880174fa408940098006001c0048037034600cc020824300460dcc019800b0aa20edc30a86fb10e21f7c345939f0a920114377804902c6143402680d709ee166481685ab077607ec1ee92ea809b008c00583b7273e012428681630dde1a2c06c800f07a24e642bb8333063e0bbc85f8703058a0064025c3690b4a522a024c0cb019a24a2022c0170087354400e4033999a15e467b400b8c2a01c2004c037001658145cd80ad17a20024514400780663352001c003000d00c680d9458800f00cc01b8031000d010630a932e800f001c5908d2f184e31ac1258355065222bc16692ed17b234dc44f8532806300cc01b8007089a21fc567400780c6090c0038b21184e31ac19482cd007a34da003c2430062001c5734031806200f45f78083002e1bbc1b9883c8063090c003d08d0f7e21c412d80410dfd000e01b8033000632845fc873506aa068c36883b10102090c1b887bf10e21c241b980308007001c00183b119aa0204121825b007a010483d80450092010c4668f6515c101264858f65172d01165ea89751109010e040825b008200f415f40038006023c561403d84b619242dc803d2259000e00380810486096c0018041810601ac32485b9007b08f427540038d1641ec01e86ef23320f349c2823f035e0ecc7c08f5527b23b9c3e88002807b00ec3df887106e61bea01dd08d20f62e5a003c0071a5e25b401d88850e0a09144b68224807700ec2a88a2880772f44004c22f19ed001e00380ad17b20d4c590824b27d64bb43de87b70a6620fc83e86eb007634dc0048c26807719ecad890a11f96046a003c03b000e23349d6897880774e1432a8f6500762c84613824b06aa423497687bd0a6620fcafe8054807718549d68a4b0af62c3201cc551048d00de01194208067153c8d540318c920baa015c04d27d100a60118b42804f10841a483cd067e001c04a8099012e0e9493e88c0804b009c30a80251559009e013820f02c2347a013c60b0c1e083c012c1611501008622c96172c35007e0308a3914621854299401d876e02fa00cc0cb07a2058c53040158db651aa009ce010611004603f86fe801b3edc0ae869680171b449794009881249e4a8d4005801600242c9800501a600340e383828017002c004800506a21a1c2c980d3227a48fc375800d1c0206ac30f801100261b2c2b486e519ca036441a839301fa4f2c9908a7e8027004c002861f00160d44343859301a648fc3758e0108221c147754013801600143758e01247e004430f8593035606d41a8868701a644f4006915d0ada15a467286bd01b231ec41a83851b1a03dc07e837f2072005421781a3050e000c26683ef07d20bf402180130e9e3d3c2358db4802b00142c983510d0e3804005923f1dd61c1c0d585690a3a450a005c00b000a164c375800d21c9002e00283510b26034c91f92a71c02143400593d90b41002e0118593000a44f491f83511c02557430f8ab502a1001600280098b261b8c00688e2800b0054002955d1c0201dc002955d003a153400480190b26002c36186ef0dca4794010400b800a557470080190016036407b80250b26009c00f838f002a31ec1169375094218c4014887905da1c14366851f04c500a600e8551004600341dc87090da232746a84027800a557400c8026803f0054002955d003238042c988fd003e009e36084470049007e00a85931c02002400281ab2aba00742a68019003e439c0bc88fd0043067c07e91d4803f00542c98e0100120014aae8c7b003a153400c870d0642036477580fd0e0a0a7c6f4819e803b0014aae8e01003a1bbc00588350aaa0014aae8e010dde002c41a8b2721ce164c00c80090f8a237c77587050621007600a80052aba38042c9801d063e008200ec015000a55747008c7b000a55742c98b2901a90056002955d00320034700859327e6012443583c70e321b0c35c86c10ad223248ef801f00a214cc00b85350c7e1c1c00e80cb0a0a123c00a401d8b2601249f9801d1c020014aae8021906a035200fc029063a00f4644401d8b260034002955d0032394c00f85930e3200341e386c30dca00240028031080e0c7417c804923f215448ef886b23ca15a446486c127e6008caae8557003a079438383b70c7e005c29995ad279a114c01080270a7e260c019802b00ca037c789805d1ef100ce77b8f131c1900762c98719001a0f1c36186e5080e15442b486b92aba00640e9963521b200dc05d801c806300142c98719009200341e386c30dca477c2b486c12aba101c0d68033006200de2c986c30ad2557400c90d9260a5932018c7070c7e)))) (q (q (ReplayFast.packedGroup 6 0x4008801506e6001c01786fa805700145d085c315c10086002801700360dcc37d88670f7200ec1218eab081e172c43887df10ca1f043e58627045e4c6409d802115ce00ac578402190ca205443687f7000a000c2e189eb0a9a146c62e8c6525fa00b423d40078002004400580150036008c0028373002e189c8978bd7000e31a458f907b1f82172c124886710ca21c461287cb0f821f7c0154015800a000c23280170036186c01f851b1a65002e00880170002008c005820b0042153400a861b0c1e152459189fb16aa08bc01a40158ae6008400591350776004400b820b0036003401c945b2ad61bec4338865008e170c2a687b90f822b7c4d9901702fa0052010c00b226a0eec00880170416000400d80230f9e44bc2b98039178a342c1a985490a9a00fc8138a1b072255aa005c0450022005c002801b006215cc010800b0c1e146c1ce400b8022006c01c8023002e0004002850f001500c600886d90db615cc5dd40218022005c000801b001a008c01c804f0db200dc5df8b0f1a0a2dbc194883d0dee000401095b1053a09d41dd8030806f000400284f90df600dc433404f961633cc5b5887f19d9011600080051a4d004602780450022219c3dc807f0002001400d800d01024bac69382430b864234099404f802201fc000800500360034011912f008e15cc026c319168d011e006802302b6004a022c07f0022219c0118005006e5084a0d803d265d0006014800d008e00444338045234e00343c68001000a008c1db812d1251011e3c680050036005c3368c670c8e1c4c0dd8da10aed0116002804507b2469c03f882b001a1e340008029000a008c49b88ff01b201bc0239421282e506c01e8e08808f110412b80f50e0a20b2022c07f0002001401bc02328422b3c2e994c8805f003401c85c31619003e389800f0d1100360118005001a5082016c581051100ae3d5888f078a0e2a006c037005a00ac37786d50d72003400e81590172090c8448ac4801b00dc016800d000a1bbc017803da8322b3a01bc02d000a1bbc0408243005f40940c4402d8dc600ca015c6e30dda1bac377800d000a005ca0e802d005e14cc01586d5006e068c90a84190c1a20a41a9835e806f001400684650ae6000a017c017000a008c5b940178036005a016c001000a1b8c12f80050dc600340118b73000a1b8c00686ef06be001437186ed001a00b42b98d1c805b1b8c3758533000a00340168657241d00b61a986e30dd614cc00286ed283a1b5401680031a6e184421f8344805b15cc006c6e3006600b404086ef0036005c01780050079002e37d886710da1e9c3dc8733001a42340054035987200fc30d8d0a801b2b4c006912e805f00b428886e3005a38ec9ef402d800a1b8c66a8005196e1bbc00d86d50dfa219c00b80050dd61ae40118159005a00740d18619005e174ca10402f86762c42016c6ef0036005c0ac86b9003a008c00286d508ca00b400186fb10ce1ee42ba942129260622016c6eb0dc6093c010402b8b5e16cc6a0401b80361444002802b019a0cda015d2690056261c0029489179500ae0028f7d179500a60028bca804f1c5c27287148037001400d80ad159d006e00d83cd1ef9006e01b823f0052020c002801b08ca000c011802b004e02b457b80b90486021c05686f700b21be443387b906ee15cc5b7402b805200dc3779199079a4e148168333019e00ba014c00500520f3401a40298dd61c549348d1521bd006e0028045005649a400d859900e601344b9867911f6327a00dc01b24d200ac014850b08aa488c38c40298056006c9348029005900ae00d80ad000a2a6c01486f7193a006c0568af70df6219c05680050046262474e87b9005500b602388c68037008c027802d003609cc05c404fa33226fc1e6802fa0be091a014c037009e1c14014803712e248fc017404f806e25c491f804f005f00bc22d8374809f221401b404d91421152022d605006900de0028035815a297a014c2250489004e2e3803718b201140268c5b002221b4399807f005200d462a8915213a004c020d23f125100a602291cd0082314c01b8c5915da316c43f8028808301140268c5b0022219c3dc8beb004601040404035808a00d48e68c5a806b00d4629850f008a004443387b900462d0c8468bea806b01141c2803718b216bc30480231686013462d8011210e21fc4368733009e00d49d5869501de09ec17e8ff4809f008c5a18045009a316c00888650dae16bc32a8beb25460014435835c809b4734022c03924e6316a020d1a3168500e601c8c3b006e31640208c550c222e7436f86fb10ce20ac6208e5718a6008c0408513168501069378c5b006e2e7436d8c59007230ec30d86fb10ca1f0400b802316860a741dd945904ea56c201cc0390a9e316a01cc039173a02041218023204a2d0a01cc54f18b6314c01b8c590c2a2e7436d86fb10ca008c002854916860d741a9887f101a2bb42d781ff18a900de01c8d5d1876010462d800118a600dc62a81472555010636780390002314c01b8c550046357498e8b43187610bc0a3855302a20abc3068e86807300046298aed00462d0c125803918b600dc62a91cd173a4fac3de882f292a153c61d40398046314c01b8c550c1606fa01bc02324de316c0008c53168600dc1b580170106004443385d31aba2bb201bd26f18b6) (ReplayFast.packedGroup 3 0x4003800b002e007400d827d1c761bdc64e91810aa2007c0bb80251a99000e01480071c760004002801b0dee000c2328011010601fc13e8c9c802300140018029000e00040088009801200a400384651c7610bc23280010052001c01183b700420014024850d002a00ac2cb8b5708de262c1b693a3259a03c4a76402b88ca295a004c023076e00842328e3b001a10bc2a68465000a012428683e7001209045cc8bc2804348ec9cf4015800a01240b140118052001c005c043002d001e0008029000a006c006801100160dcc00a80070df6219c3dc802b005a00bc010803d27d100be0028023009900b600d80050016)) (q (ReplayFast.packedGroup 2 0xa40008023076e008400580090022152400a807f000638ec00d800d058a003c06b80270b320eec009c26b03f615cc9598012801f001c0118029076e0084002800b0002012400880150036003400780d927320f4418f801906fa012a008c005213a0102004c029000e002c03f8e3b000200240d1400b8052) (q (ReplayFast.packedGroup 1 0xc005807f002a0024008800f0d7e1544024801707760f4406c85990025005e01183b70042152400a8005001a1c5c53085a503bd003e0048551000e) (ReplayFast.packedGroup 0 0x93980330036003401180050052000400383b70042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32978 : (runProg 6 (evenMask 217) (s32978,get4 s32978 0) p32978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h79 h84 h92 h93 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z775,(R (R Z4849 u102 102) u106 106),Z775,Z775⟩,⟨(R u65 Z1695 65),(R (R Z5533 u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z6920,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u84 Z183 84),Z3976,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z947 84),Z4985,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,(R Z5658 u102 102),Z1848,Z1848⟩,⟨(R u127 Z2865 127),(R (R Z7136 u28 28) u92 92),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4364,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R Z5262 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2075,(R Z5774 u106 106),Z2075,Z2075⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z7451 u28 28) u92 92) u116 116),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z551,Z4686,Z551,Z551⟩,⟨Z1339,Z5395,Z1339,Z1339⟩,⟨Z2401,Z6757,Z2401,Z2401⟩,⟨Z3471,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z805 u79 79),Z4870,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1732,(R Z5560 u93 93),Z1732,Z1732⟩,⟨(R Z2690 u20 20),Z6975,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z267,Z4042,Z267,Z267⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5009 u102 102),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1914,Z5685,Z1914,Z1914⟩,⟨Z2914,(R (R Z7205 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z428 65),(R Z4476 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u106 106),Z5804,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨Z599,Z4745,Z599,Z599⟩,⟨(R Z1392 u92 92),Z5435,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 Z2444 127),Z6797,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3522,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z4921,Z859,Z859⟩,⟨Z1782,(R (R Z5598 u102 102) u106 106),Z1782,Z1782⟩,⟨(R Z2769 u125 125),Z7016,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4200 u93 93),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1075 u93 93),Z5033,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1981 7),(R Z5717 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7272,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z469,(R Z4546 u102 102),Z469,Z469⟩,⟨(R u84 Z1221 84),Z5340,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2224 108),Z5858,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3355,Z7609,Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z4788 u102 102),Z663,Z663⟩,⟨Z1559,(R Z5468 u106 106),Z1559,Z1559⟩,⟨(R u121 Z2547 121),Z6830,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z4948,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1816,Z5620,Z1816,Z1816⟩,⟨Z2837,Z7073,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),Z4282,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5744 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),(R (R Z7355 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,Z4590,Z503,Z503⟩,⟨(R u121 Z1265 121),(R Z5367 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2332,Z6722,Z2332,Z2332⟩,⟨Z3415,(R Z7671 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z702 u110 110),(R Z4823 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1635,Z5500,Z1635,Z1635⟩,⟨Z2611,(R Z6881 u116 116),Z2611,Z2611⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u48 48),(R Z4854 u102 102),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1703 65),(R (R Z5538 u93 93) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6934,Z2667,Z2667⟩⟩,⟨⟨Z189,Z3990,Z189,Z189⟩,⟨Z958,(R Z4991 u102 102),Z958,Z958⟩,⟨(R u108 Z1855 108),(R Z5663 u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2874,Z7152,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z389 1),(R Z4390 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5266 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z5779 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7477 u116 116),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4700,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1358,Z5408,Z1358,Z1358⟩,⟨(R (R Z2425 u48 48) u63 63),Z6764,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3489,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4877,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1738,(R Z5572 u93 93),Z1738,Z1738⟩,⟨Z2735,Z6983,Z2735,Z2735⟩⟩,⟨⟨Z271,Z4074,Z271,Z271⟩,⟨Z1030,(R Z5015 u106 106),Z1030,Z1030⟩,⟨(R Z1922 u102 102),Z5698,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2928 u128 128),(R (R Z7228 u28 28) u92 92),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z440,Z4502,Z440,Z440⟩,⟨Z1197,Z5315,Z1197,Z1197⟩,⟨(R (R Z2160 u44 44) u58 58),Z5812,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3325,Z7570,Z3325,Z3325⟩⟩,⟨⟨Z621,Z4749,Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5449,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6809,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3530,(R Z7810 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3809,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z881,Z4928,Z881,Z881⟩,⟨Z1790,(R Z5603 u102 102),Z1790,Z1790⟩,⟨(R u126 Z2803 126),Z7040,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4212 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5722 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7285 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z480,(R Z4555 u106 106),Z480,Z480⟩,⟨(R u84 Z1226 84),Z5347,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6022 u116 116),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3373,Z7640,Z3373,Z3373⟩⟩,⟨⟨Z679,Z4795,Z679,Z679⟩,⟨(R Z1579 u63 63),Z5475,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2556,(R (R Z6843 u28 28) u92 92),Z2556,Z2556⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R Z4956 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1821,Z5629,Z1821,Z1821⟩,⟨(R Z2851 u63 63),(R (R Z7085 u28 28) u92 92),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4326 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1119,(R Z5231 u93 93),Z1119,Z1119⟩,⟨Z2036,(R Z5750 u102 102),Z2036,Z2036⟩,⟨(R u121 Z3048 121),(R (R Z7361 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4616,Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5371 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6732,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3425,(R (R Z7689 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4829,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u92 92) u128 128),(R (R Z5510 u93 93) u102 102),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2620,Z6893,Z2620,Z2620⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 Z797 112),(R Z4859 u106 106),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1718,(R (R Z5543 u93 93) u106 106),Z1718,Z1718⟩,⟨Z2672,Z6940,Z2672,Z2672⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4008 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z4999,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1867 u116 116),(R Z5668 u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2888,(R Z7165 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),(R Z4426 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5272 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R Z5784 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3257 127),Z7503,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z577,Z4722,Z577,Z577⟩,⟨Z1378,(R (R Z5420 u93 93) u102 102),Z1378,Z1378⟩,⟨(R u112 Z2429 112),Z6772,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3498,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4889,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5578 u93 93),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2748,(R (R Z6995 u28 28) u92 92),Z2748,Z2748⟩⟩,⟨⟨Z294,(R Z4083 u106 106),Z294,Z294⟩,⟨Z1044,(R Z5019 u106 106),Z1044,Z1044⟩,⟨Z1928,Z5705,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R (R Z7250 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z453,(R (R Z4514 u102 102) u106 106),Z453,Z453⟩,⟨(R Z1207 u20 20),Z5324,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2210 u44 44),Z5828,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,(R (R Z7588 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z650 u93 93),(R Z4773 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5456 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z6815,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z7825 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z886 u20 20),Z4933,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1799,(R Z5609 u106 106),Z1799,Z1799⟩,⟨(R u126 Z2816 126),Z7056,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4246,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5197 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5728 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7299,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4565 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1235,Z5355,Z1235,Z1235⟩,⟨(R u112 (R u108 Z2286 108) 112),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3380,(R (R Z7645 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z684,(R Z4803 u106 106),Z684,Z684⟩,⟨(R u127 Z1597 127),Z5482,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6849,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R (R Z4968 u93 93) u102 102),Z910,Z910⟩,⟨Z1828,Z5644,Z1828,Z1828⟩,⟨Z2855,(R (R Z7118 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z361 71),(R Z4331 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1125,Z5239,Z1125,Z1125⟩,⟨(R Z2054 u48 48),(R Z5757 u106 106),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z3058 121),Z7416,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4632,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5377 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),Z6741,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,(R (R (R Z7695 u28 28) u92 92) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),Z4835,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5515 u93 93),Z1659,Z1659⟩,⟨Z2634,Z6902,Z2634,Z2634⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z801,(R Z4864 u106 106),Z801,Z801⟩,⟨Z1726,(R (R Z5548 u93 93) u106 106),Z1726,Z1726⟩,⟨Z2680,(R (R Z6961 u28 28) u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4026,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5004 u102 102),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1894,Z5675,Z1894,Z1894⟩,⟨(R (R Z2902 u54 54) u64 64),Z7195,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4470 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5282,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z5792,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7523 u28 28) u92 92),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u108 Z585 108),Z4739,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1388 u92 92),(R Z5425 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6787,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3506,(R (R Z7760 u28 28) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨(R u65 Z851 65),Z4895,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5587 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2758,(R (R Z7000 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R Z298 u102 102),Z4112,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1070 u93 93),Z5026,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z1935 46),(R (R Z5712 u102 102) u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2949 121),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R Z4520 u102 102),Z459,Z459⟩,⟨(R u84 Z1215 84),(R (R Z5330 u93 93) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2219 108),Z5835,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3341,(R (R Z7592 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z654,Z4782,Z654,Z654⟩,⟨(R Z1547 u93 93),(R Z5461 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2538 121),Z6822,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R Z4942 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1808,(R Z5614 u106 106),Z1808,Z1808⟩,⟨Z2828,Z7067,Z2828,Z2828⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4272 u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1106,Z5205,Z1106,Z1106⟩,⟨(R u71 Z2013 71),(R Z5739 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),(R (R Z7322 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z496,(R Z4578 u106 106),Z496,Z496⟩,⟨(R u57 Z1245 57),Z5361,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2300 46),Z6715,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3386,Z7653,Z3386,Z3386⟩⟩,⟨⟨Z692,(R (R Z4816 u93 93) u106 106),Z692,Z692⟩,⟨(R (R Z1627 u28 28) u30 30),Z5486,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2605,(R Z6867 u116 116),Z2605,Z2605⟩,Z3614⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z935,(R Z4974 u93 93),Z935,Z935⟩,⟨Z1837,(R (R Z5653 u102 102) u106 106),Z1837,Z1837⟩,⟨(R u127 Z2860 127),(R (R Z7131 u28 28) u92 92),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4346,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,Z5255,Z1129,Z1129⟩,⟨Z2062,(R Z5763 u106 106),Z2062,Z2062⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7445 u28 28) u92 92),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4644,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1322,Z5382,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6747,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3447,Z7705,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z4843,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5524 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R (R Z6907 u28 28) u92 92),Z2655,Z2655⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z779,(R Z4850 u102 102),Z779,Z779⟩,⟨(R u65 Z1698 65),(R (R Z5534 u93 93) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),(R (R Z6922 u28 28) u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u84 Z184 84),Z3982,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z948 84),Z4986,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1849 108),(R Z5659 u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u127 Z2866 127),Z7146,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4380 u93 93) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R Z5263 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 Z2076 112),(R Z5775 u106 106),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u126 Z3204 126),Z7468,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨(R Z1340 u92 92),Z5403,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2412,Z6758,Z2412,Z2412⟩,⟨Z3472,(R (R Z7741 u28 28) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z4871,Z811,Z811⟩,⟨Z1734,(R Z5561 u93 93),Z1734,Z1734⟩,⟨(R Z2691 u20 20),Z6976,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z268,Z4044,Z268,Z268⟩,⟨Z1023,(R Z5010 u102 102),Z1023,Z1023⟩,⟨(R Z1919 u102 102),Z5693,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2920,(R Z7213 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z430 65),Z4477,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5298,Z1182,Z1182⟩,⟨(R u46 Z2141 46),Z5807,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3321,(R Z7550 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z605,Z4746,Z605,Z605⟩,⟨Z1393,(R Z5443 u102 102),Z1393,Z1393⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6799,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3524,Z7800,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z4922,Z864,Z864⟩,⟨Z1787,(R Z5599 u102 102),Z1787,Z1787⟩,⟨(R Z2770 u125 125),(R Z7020 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4209 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5719 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7275,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,(R Z4548 u102 102),Z472,Z472⟩,⟨Z1222,(R Z5342 u106 106),Z1222,Z1222⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨Z3357,(R (R Z7633 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u46 Z665 46),(R Z4789 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1564,(R Z5469 u106 106),Z1564,Z1564⟩,⟨(R u121 Z2548 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),Z4949,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1817,Z5622,Z1817,Z1817⟩,⟨Z2838,Z7074,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z338 7),Z4306,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1115,(R (R Z5224 u93 93) u102 102),Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z5745 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7356 u28 28) u92 92),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z512,Z4592,Z512,Z512⟩,⟨(R u121 Z1270 121),(R Z5368 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,Z6724,Z2334,Z2334⟩,⟨Z3417,Z7672,Z3417,Z3417⟩⟩,⟨⟨(R Z703 u110 110),(R Z4824 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1640,Z5503,Z1640,Z1640⟩,⟨(R Z2612 u116 116),Z6889,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z784 u48 48),(R Z4855 u102 102),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u65 Z1704 65),(R (R Z5539 u93 93) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R (R Z6936 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z194,Z4002,Z194,Z194⟩,⟨Z961,(R Z4992 u106 106),Z961,Z961⟩,⟨Z1857,(R Z5664 u106 106),Z1857,Z1857⟩,⟨Z2878,(R Z7156 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R Z4392 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5268 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5780 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3254 127),(R Z7486 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z573,Z4702,Z573,Z573⟩,⟨(R Z1363 u28 28),Z5409,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6766,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3491,(R (R Z7748 u28 28) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),Z4878,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1741,(R Z5573 u93 93),Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6992 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z272,(R Z4080 u102 102),Z272,Z272⟩,⟨Z1032,(R Z5016 u106 106),Z1032,Z1032⟩,⟨Z1923,Z5699,Z1923,Z1923⟩,⟨(R (R Z2929 u116 116) u128 128),Z7239,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z443,Z4506,Z443,Z443⟩,⟨Z1202,(R Z5316 u102 102),Z1202,Z1202⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨Z3326,Z7572,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4768,Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),Z5451,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z6810,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,⟨Z3534,(R Z7815 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z4929,Z882,Z882⟩,⟨Z1791,(R Z5604 u102 102),Z1791,Z1791⟩,⟨(R u126 Z2807 126),(R (R Z7043 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4218,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,Z5048,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5723 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7290 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z483,(R Z4556 u106 106),Z483,Z483⟩,⟨(R u84 Z1227 84),Z5350,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z6130 u28 28) u92 92),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3375,Z7642,Z3375,Z3375⟩⟩,⟨⟨Z680,Z4796,Z680,Z680⟩,⟨Z1584,Z5476,Z1584,Z1584⟩,⟨Z2560,(R (R Z6845 u28 28) u92 92),Z2560,Z2560⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),Z4958,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨Z2852,Z7088,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),(R Z4327 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,(R Z5236 u102 102),Z1121,Z1121⟩,⟨Z2042,(R Z5753 u106 106),Z2042,Z2042⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7401 u28 28) u92 92),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z522,Z4626,Z522,Z522⟩,⟨(R Z1282 u93 93),(R Z5373 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6733,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3427,(R (R Z7690 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4830,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u128 128),(R (R Z5511 u93 93) u106 106),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2623,Z6894,Z2623,Z2623⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,(R Z4860 u106 106),Z798,Z798⟩,⟨Z1720,(R (R Z5545 u93 93) u106 106),Z1720,Z1720⟩,⟨Z2674,Z6943,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4010 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),Z5000,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z5669 u106 106),Z1871,Z1871⟩,⟨Z2897,(R Z7170 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z402 1),(R Z4430 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1163 71),(R Z5274 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z5786 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7504,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u108 Z579 108),Z4724,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1379,(R (R Z5421 u93 93) u106 106),Z1379,Z1379⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6780,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3500,(R (R Z7753 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4891,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u102 102),(R Z5581 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2749,(R (R Z6996 u28 28) u92 92),Z2749,Z2749⟩⟩,⟨⟨(R Z295 u102 102),(R Z4084 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1046,Z5021,Z1046,Z1046⟩,⟨(R u46 Z1929 46),(R (R Z5708 u102 102) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z2946 57),(R (R Z7251 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z454,(R (R Z4515 u102 102) u106 106),Z454,Z454⟩,⟨(R u84 Z1209 84),(R Z5327 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2212 u44 44),Z5829,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R (R Z7589 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4774 u106 106),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1544 126),(R Z5458 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z6817,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7840 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4935,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1802,(R Z5611 u106 106),Z1802,Z1802⟩,⟨(R Z2821 u102 102),(R (R Z7058 u28 28) u92 92),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5198 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5729 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7300,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4567 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1239 57),Z5357,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6622 u116 116),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3382,(R (R Z7646 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z686,Z4804,Z686,Z686⟩,⟨(R (R Z1600 u79 79) u93 93),Z5483,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6850,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3610⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z915,(R (R Z4969 u93 93) u106 106),Z915,Z915⟩,⟨Z1830,Z5647,Z1830,Z1830⟩,⟨(R u127 Z2856 127),(R (R Z7128 u28 28) u92 92),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4332 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1126,(R Z5247 u102 102),Z1126,Z1126⟩,⟨(R Z2055 u48 48),(R Z5758 u106 106),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3059 121),Z7418,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4634,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5378 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6742,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3443,(R (R Z7696 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4838 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5519 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6903,Z2635,Z2635⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 Z802 112),(R Z4865 u106 106),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1729,(R (R Z5549 u93 93) u106 106),Z1729,Z1729⟩,⟨Z2683,Z6963,Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4030,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5006 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1908,Z5677,Z1908,Z1908⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7200 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4473 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5283,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5793,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7524 u28 28) u92 92),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4740 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1389 u92 92),(R Z5432 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2438,(R Z6791 u116 116),Z2438,Z2438⟩,⟨Z3517,(R (R (R Z7761 u28 28) u92 92) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4898,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R Z5588 u106 106),Z1765,Z1765⟩,⟨Z2761,Z7001,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),Z4114,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,Z5030,Z1072,Z1072⟩,⟨Z1937,(R (R Z5713 u102 102) u106 106),Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R (R Z7256 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z460,(R Z4522 u102 102),Z460,Z460⟩,⟨Z1217,(R Z5332 u93 93),Z1217,Z1217⟩,⟨(R u108 Z2220 108),Z5853,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3351,(R (R Z7594 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u46 Z656 46),(R Z4785 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1553,(R Z5464 u106 106),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6823,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),Z4944,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1813,(R Z5615 u106 106),Z1813,Z1813⟩,⟨Z2829,Z7069,Z2829,Z2829⟩⟩,⟨⟨Z334,(R Z4274 u106 106),Z334,Z334⟩,⟨Z1107,Z5206,Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5740 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R (R Z7333 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z497,(R Z4579 u106 106),Z497,Z497⟩,⟨(R u57 Z1248 57),(R (R Z5363 u102 102) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2302 46),Z6716,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3388,Z7654,Z3388,Z3388⟩⟩,⟨⟨Z695,(R Z4818 u93 93),Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),Z6871,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3615⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3935 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z938 u20 20),(R Z4980 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5654 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u127 Z2862 127),(R (R Z7132 u28 28) u92 92),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4350,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R (R Z5258 u102 102) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 Z2064 112),(R Z5764 u106 106),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7446 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨(R Z1336 u92 92),Z5387,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6751,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3449,(R (R Z7734 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨Z758,Z4844,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5527 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z6910,Z2656,Z2656⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u48 48),(R Z4851 u102 102),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1700 65),(R (R Z5536 u93 93) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z6924,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u84 Z186 84),Z3986,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z950 84),Z4987,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1851,(R Z5660 u102 102),Z1851,Z1851⟩,⟨(R u127 Z2868 127),Z7147,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z386,(R (R Z4384 u93 93) u106 106),Z386,Z386⟩,⟨(R u7 Z1143 7),(R Z5264 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u102 102),(R Z5776 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3206 126),Z7471,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4696,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1341,Z5405,Z1341,Z1341⟩,⟨(R (R Z2422 u48 48) u63 63),(R Z6762 u116 116),(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,⟨Z3475,(R (R Z7742 u28 28) u92 92),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4872,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5563 u93 93),Z1735,Z1735⟩,⟨(R Z2692 u20 20),Z6981,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z269,Z4058,Z269,Z269⟩,⟨Z1025,(R Z5012 u106 106),Z1025,Z1025⟩,⟨(R Z1920 u102 102),Z5695,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z7217 u28 28) u92 92),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,Z5299,Z1184,Z1184⟩,⟨(R u46 Z2143 46),Z5808,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3322,(R Z7564 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z609,Z4747,Z609,Z609⟩,⟨Z1461,(R Z5444 u106 106),Z1461,Z1461⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6806,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3527,(R Z7801 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,(R Z4926 u102 102),Z869,Z869⟩,⟨Z1788,(R Z5600 u102 102),Z1788,Z1788⟩,⟨(R Z2771 u125 125),(R Z7025 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4210 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5720 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7280,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z477,(R Z4553 u106 106),Z477,Z477⟩,⟨Z1223,Z5343,Z1223,Z1223⟩,⟨Z2233,Z5863,Z2233,Z2233⟩,⟨Z3359,Z7634,Z3359,Z3359⟩⟩,⟨⟨(R u46 Z667 46),Z4793,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1565,(R Z5470 u106 106),Z1565,Z1565⟩,⟨(R u121 Z2550 121),(R (R Z6841 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),Z4950,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,Z5627,Z1818,Z1818⟩,⟨(R Z2846 u63 63),Z7075,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4308,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1116,(R (R Z5225 u93 93) u106 106),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5747 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R (R Z7359 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z514,Z4614,Z514,Z514⟩,⟨(R u121 Z1271 121),(R Z5369 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,Z6725,Z2336,Z2336⟩,⟨Z3422,Z7677,Z3422,Z3422⟩⟩,⟨⟨(R Z704 u110 110),(R Z4827 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1646,Z5504,Z1646,Z1646⟩,⟨Z2613,(R (R Z6891 u28 28) u92 92),Z2613,Z2613⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z795,(R Z4856 u102 102),Z795,Z795⟩,⟨Z1706,(R (R Z5540 u93 93) u102 102),Z1706,Z1706⟩,⟨Z2669,Z6938,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4005 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z4994,Z969,Z969⟩,⟨(R u108 Z1859 108),(R Z5666 u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2884,Z7158,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z395 1),(R Z4416 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1149 7),(R Z5269 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z5781 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z3255 127),(R (R Z7491 u28 28) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z574,Z4704,Z574,Z574⟩,⟨(R Z1364 u28 28),Z5410,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2427 u63 63),(R (R Z6769 u28 28) u92 92),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3493,(R (R Z7749 u28 28) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z830 1),Z4879,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1754,(R Z5574 u93 93),Z1754,Z1754⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6993 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z4081 u106 106),Z287,Z287⟩,⟨Z1038,(R Z5017 u106 106),Z1038,Z1038⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z7248 u28 28) u92 92),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z446,Z4508,Z446,Z446⟩,⟨(R Z1203 u20 20),(R Z5317 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2204,Z5825,Z2204,Z2204⟩,⟨Z3327,Z7577,Z3327,Z3327⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4770 u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1539 126),(R (R Z5454 u102 102) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,Z6812,Z2507,Z2507⟩,⟨Z3545,Z7816,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,Z4931,Z884,Z884⟩,⟨Z1794,(R Z5605 u102 102),Z1794,Z1794⟩,⟨(R u126 Z2809 126),Z7046,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5052,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5726 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7295,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z487,(R Z4558 u106 106),Z487,Z487⟩,⟨Z1228,(R Z5352 u102 102),Z1228,Z1228⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R Z6194 u28 28) u92 92),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3376,(R (R Z7643 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z681,Z4797,Z681,Z681⟩,⟨(R u127 Z1586 127),Z5478,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2564,(R (R (R Z6846 u28 28) u92 92) u116 116),Z2564,Z2564⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z4960,Z908,Z908⟩,⟨Z1824,Z5638,Z1824,Z1824⟩,⟨(R u127 Z2853 127),(R (R Z7097 u28 28) u92 92),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4329 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1123,(R Z5237 u106 106),Z1123,Z1123⟩,⟨(R Z2052 u48 48),(R Z5755 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7404,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z529,Z4628,Z529,Z529⟩,⟨Z1288,(R Z5374 u106 106),Z1288,Z1288⟩,⟨(R (R Z2345 u110 110) u125 125),Z6735,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3430,(R (R Z7691 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),Z4832,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1657 u92 92) u128 128),(R Z5512 u93 93),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨Z2625,Z6895,Z2625,Z2625⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u112 Z799 112),(R Z4862 u106 106),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1723,(R (R Z5546 u93 93) u106 106),Z1723,Z1723⟩,⟨Z2677,Z6950,Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4012 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5002 u102 102) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,(R Z5670 u106 106),Z1879,Z1879⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7178 u28 28) u92 92),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4432 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5275 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2105,Z5790,Z2105,Z2105⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7513,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u108 Z581 108),Z4734,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1384,(R Z5422 u93 93),Z1384,Z1384⟩,⟨(R u112 Z2432 112),(R (R Z6783 u28 28) u92 92),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3501,(R (R Z7754 u28 28) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4892,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u106 106),(R Z5582 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2755,(R (R Z6998 u28 28) u92 92),Z2755,Z2755⟩⟩,⟨⟨(R Z296 u102 102),Z4086,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1053,Z5023,Z1053,Z1053⟩,⟨Z1931,(R (R Z5709 u102 102) u106 106),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R (R Z7252 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z455,(R (R Z4516 u102 102) u106 106),Z455,Z455⟩,⟨Z1210,(R Z5328 u93 93),Z1210,Z1210⟩,⟨(R Z2213 u44 44),Z5832,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,(R (R Z7590 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z652,Z4776,Z652,Z652⟩,⟨(R u126 Z1545 126),(R Z5459 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2524 57),(R (R Z6819 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3551,(R Z7846 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z888 u20 20),Z4940,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1803,(R Z5612 u106 106),Z1803,Z1803⟩,⟨Z2825,Z7060,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z4254,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z5200,Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z5730 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7305 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z491 u106 106),(R Z4571 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1242 57),Z5358,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z6646 u116 116),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3384,(R (R (R Z7650 u28 28) u92 92) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z689,Z4810,Z689,Z689⟩,⟨Z1606,Z5484,Z1606,Z1606⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6861 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3611⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R Z4971 u93 93),Z917,Z917⟩,⟨Z1831,Z5648,Z1831,Z1831⟩,⟨Z2858,(R (R Z7129 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1127,(R Z5248 u106 106),Z1127,Z1127⟩,⟨(R Z2056 u48 48),(R Z5759 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3060 121),(R (R Z7424 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z543,Z4636,Z543,Z543⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5379 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6745,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3445,Z7698,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R Z4839 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R Z5521 u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,Z6905,Z2637,Z2637⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 Z803 112),(R Z4866 u106 106),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1730,(R Z5551 u93 93),Z1730,Z1730⟩,⟨(R Z2688 u20 20),(R (R Z6972 u28 28) u92 92),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5007 u102 102),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1909,Z5682,Z1909,Z1909⟩,⟨Z2907,Z7203,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z424 65),(R Z4474 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5288,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R (R (R Z7529 u28 28) u92 92) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z590 108),(R Z4741 u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1390 u92 92),(R Z5433 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 Z2439 127),Z6792,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3519,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4899,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5592,Z1771,Z1771⟩,⟨(R Z2766 u125 125),Z7009,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4116,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1073 u93 93),Z5031,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u46 Z1939 46),(R (R Z5714 u102 102) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2952 121),(R Z7263 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,(R Z4524 u102 102),Z462,Z462⟩,⟨(R u84 Z1219 84),(R Z5335 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2222 108),Z5854,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3352,(R (R (R Z7595 u28 28) u92 92) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z657,Z4786,Z657,Z657⟩,⟨Z1554,(R Z5465 u106 106),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6828,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z4946,Z897,Z897⟩,⟨Z1814,Z5617,Z1814,Z1814⟩,⟨Z2831,Z7070,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z335 7),(R Z4276 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z5211 u102 102),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5741 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7344,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z499,(R Z4582 u106 106),Z499,Z499⟩,⟨(R u57 Z1250 57),(R Z5364 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2304 46),Z6718,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3390,Z7660,Z3390,Z3390⟩⟩,⟨⟨(R Z700 u110 110),(R Z4820 u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5496,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),(R Z6872 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3966,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R Z4981 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1845,(R Z5655 u102 102),Z1845,Z1845⟩,⟨Z2863,(R (R Z7134 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z367 71),Z4358,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R Z5259 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u112 Z2073 112),(R Z5765 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7447 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4676,Z547,Z547⟩,⟨(R Z1337 u92 92),Z5391,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6754 u28 28) u92 92),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3469,(R (R Z7735 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z764,Z4845,Z764,Z764⟩,⟨(R u65 Z1692 65),(R Z5529 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),(R Z6915 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z782 u48 48),(R Z4853 u102 102),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1701 65),(R (R Z5537 u93 93) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z6925,Z2665,Z2665⟩⟩,⟨⟨(R u84 Z187 84),Z3988,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z952 84),Z4988,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1853 108),(R Z5661 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2869 127),(R Z7150 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z387,(R Z4386 u93 93),Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z5265 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5777 u106 106),Z2083,Z2083⟩,⟨(R u126 Z3208 126),(R Z7472 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4698,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1355,Z5406,Z1355,Z1355⟩,⟨(R Z2423 u48 48),Z6763,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3488,(R (R Z7743 u28 28) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4873,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,(R Z5564 u93 93),Z1736,Z1736⟩,⟨Z2719,(R (R Z6982 u28 28) u92 92),Z2719,Z2719⟩⟩,⟨⟨Z270,Z4060,Z270,Z270⟩,⟨Z1028,(R Z5013 u106 106),Z1028,Z1028⟩,⟨(R Z1921 u102 102),Z5696,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7227,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z436,Z4490,Z436,Z436⟩,⟨Z1191,Z5304,Z1191,Z1191⟩,⟨(R u46 Z2154 46),Z5811,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3323,(R (R Z7568 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z620,Z4748,Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5446,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 Z2489 112),(R (R Z6808 u28 28) u92 92),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3528,(R Z7806 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R Z4927 u106 106),Z873,Z873⟩,⟨Z1789,(R Z5602 u102 102),Z1789,Z1789⟩,⟨(R u126 Z2800 126),(R Z7034 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4211 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,Z5043,Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5721 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7281 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z478,(R Z4554 u106 106),Z478,Z478⟩,⟨(R u84 Z1225 84),Z5344,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2241,Z5866,Z2241,Z2241⟩,⟨Z3372,Z7636,Z3372,Z3372⟩⟩,⟨⟨(R u46 Z670 46),Z4794,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1574,Z5473,Z1574,Z1574⟩,⟨(R u121 Z2551 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z4955 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1819,Z5628,Z1819,Z1819⟩,⟨(R Z2850 u63 63),(R Z7080 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4322,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,(R Z5227 u93 93),Z1118,Z1118⟩,⟨Z2030,(R Z5748 u102 102),Z2030,Z2030⟩,⟨(R u121 Z3047 121),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z515,Z4615,Z515,Z515⟩,⟨(R u121 Z1276 121),(R Z5370 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z6731,Z2339,Z2339⟩,⟨Z3424,(R (R Z7688 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R Z4828 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5506,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2619,Z6892,Z2619,Z2619⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3706,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z796,(R Z4857 u102 102),Z796,Z796⟩,⟨Z1712,(R (R Z5542 u93 93) u106 106),Z1712,Z1712⟩,⟨Z2671,Z6939,Z2671,Z2671⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4006 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),Z4997,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1862 108),(R Z5667 u106 106),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2885,(R Z7161 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z396 1),Z4423,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R Z5271 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5783 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3256 127),(R (R Z7502 u28 28) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z576 108),Z4716,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1365 u28 28),Z5415,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 Z2428 112),Z6770,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3495,(R (R Z7751 u28 28) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4881,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5577 u93 93),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6994 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z4082 u106 106),Z290,Z290⟩,⟨Z1041,(R Z5018 u106 106),Z1041,Z1041⟩,⟨(R u46 Z1926 46),Z5702,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2939 57),(R (R Z7249 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z452,(R (R Z4513 u102 102) u106 106),Z452,Z452⟩,⟨(R Z1205 u20 20),Z5318,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,Z5826,Z2207,Z2207⟩,⟨Z3328,(R (R Z7578 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4771,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1541 126),(R Z5455 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),Z6813,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R Z7821 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z4932,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1797,(R Z5608 u106 106),Z1797,Z1797⟩,⟨(R u126 Z2813 126),(R Z7051 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4239,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5196,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5727 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7297 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4560 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1232,(R Z5353 u106 106),Z1232,Z1232⟩,⟨(R u112 (R u108 Z2285 108) 112),(R (R Z6410 u28 28) u92 92),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3378,(R (R Z7644 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z683,(R Z4802 u102 102),Z683,Z683⟩,⟨(R u127 Z1588 127),Z5479,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2576,(R (R Z6847 u28 28) u92 92),Z2576,Z2576⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z4961,Z909,Z909⟩,⟨Z1825,Z5640,Z1825,Z1825⟩,⟨Z2854,(R (R Z7108 u28 28) u92 92),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z344 7),(R Z4330 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1124,Z5238,Z1124,Z1124⟩,⟨Z2053,(R Z5756 u106 106),Z2053,Z2053⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7413 u28 28) u92 92),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z535,Z4630,Z535,Z535⟩,⟨Z1296,(R Z5376 u106 106),Z1296,Z1296⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6738 u28 28) u92 92),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3437,(R (R Z7692 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),Z4833,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u92 92) u128 128),(R Z5513 u93 93),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨Z2632,Z6896,Z2632,Z2632⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 Z800 112),(R Z4863 u106 106),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1724,(R (R Z5547 u93 93) u106 106),Z1724,Z1724⟩,⟨Z2678,Z6952,Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4014,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5003 u102 102),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1893,Z5672,Z1893,Z1893⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7192 u28 28) u92 92),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4464,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5277,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z5791,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7522 u28 28) u92 92),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z583,Z4738,Z583,Z583⟩,⟨Z1386,(R Z5423 u93 93),Z1386,Z1386⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6786,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3505,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4894,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5584 u93 93),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2757,(R (R (R Z6999 u28 28) u92 92) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R Z297 u102 102),Z4092,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1062,Z5024,Z1062,Z1062⟩,⟨(R u46 Z1933 46),(R (R Z5711 u102 102) u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7254 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z456,(R Z4518 u102 102),Z456,Z456⟩,⟨(R u84 Z1213 84),(R (R Z5329 u93 93) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2217 108),Z5833,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3339,(R (R Z7591 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z653,Z4781,Z653,Z653⟩,⟨(R u126 Z1546 126),(R Z5460 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6820,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),(R Z4941 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,(R Z5613 u106 106),Z1805,Z1805⟩,⟨Z2826,Z7061,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),(R Z4270 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,Z5203,Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z5738 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R (R Z7310 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4577 u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u57 Z1244 57),Z5360,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨Z3385,(R (R Z7651 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z690,(R (R Z4815 u93 93) u102 102),Z690,Z690⟩,⟨Z1614,Z5485,Z1614,Z1614⟩,⟨Z2596,Z6863,Z2596,Z2596⟩,Z3613⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,⟨Z932,(R Z4973 u93 93),Z932,Z932⟩,⟨Z1834,Z5650,Z1834,Z1834⟩,⟨(R u127 Z2859 127),(R (R Z7130 u28 28) u92 92),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4338,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1128,Z5253,Z1128,Z1128⟩,⟨(R u112 Z2061 112),(R Z5762 u106 106),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3071,Z7436,Z3071,Z3071⟩⟩,⟨⟨(R Z544 u79 79),Z4640,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5380 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6746 u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3446,Z7699,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4841,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R (R Z5522 u93 93) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2651,Z6906,Z2651,Z2651⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 Z804 112),Z4868,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1731,(R Z5556 u93 93),Z1731,Z1731⟩,⟨(R Z2689 u20 20),Z6973,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z265,Z4038,Z265,Z265⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5008 u102 102),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1911,Z5684,Z1911,Z1911⟩,⟨Z2908,Z7204,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),(R Z4475 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5289,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5802,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z7532,Z3318,Z3318⟩⟩,⟨⟨(R Z593 u92 92),Z4743,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1391 u92 92),Z5434,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u127 Z2441 127),(R (R Z6796 u28 28) u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3521,(R (R Z7767 u28 28) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4901,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z5593,Z1773,Z1773⟩,⟨(R Z2767 u125 125),Z7015,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4194,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1074 u93 93),Z5032,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1977,(R (R Z5715 u102 102) u106 106),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z7270 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z467,(R Z4535 u102 102),Z467,Z467⟩,⟨(R u84 Z1220 84),(R Z5337 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2223 108),Z5855,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3353,(R (R Z7596 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u46 Z659 46),Z4787,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1558,(R Z5467 u106 106),Z1558,Z1558⟩,⟨(R u121 Z2544 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,Z4947,Z899,Z899⟩,⟨Z1815,Z5619,Z1815,Z1815⟩,⟨Z2832,(R (R Z7072 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z336 7),Z4278,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,(R Z5212 u106 106),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5743 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R (R Z7353 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z500,(R Z4584 u106 106),Z500,Z500⟩,⟨(R u57 Z1251 57),(R Z5365 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,(R (R Z6721 u28 28) u92 92),Z2310,Z2310⟩,⟨Z3413,Z7667,Z3413,Z3413⟩⟩,⟨⟨(R Z701 u110 110),(R Z4821 u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5497,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),(R Z6876 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3974,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z945 84),Z4983,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1846 108),(R Z5657 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2864,(R (R (R Z7135 u28 28) u92 92) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z368 71),Z4362,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R Z5260 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 Z2074 112),(R Z5766 u106 106),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7450 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4682,Z548,Z548⟩,⟨(R Z1338 u92 92),Z5394,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R u46 Z2370 46) u48 48),Z6755,(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,⟨Z3470,(R (R Z7738 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z770,Z4846,Z770,Z770⟩,⟨(R u65 Z1694 65),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6919,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32978 ok32978)
