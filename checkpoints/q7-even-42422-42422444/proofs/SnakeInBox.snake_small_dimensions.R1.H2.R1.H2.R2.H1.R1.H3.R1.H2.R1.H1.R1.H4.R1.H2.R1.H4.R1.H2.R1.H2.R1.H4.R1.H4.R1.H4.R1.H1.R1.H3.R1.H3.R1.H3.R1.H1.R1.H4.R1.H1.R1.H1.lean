import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s28504 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8633886960198017777692) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 1026937269984591936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477229061188665412) (lf 90162369576968) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1974509)) (node (node (lf 81000834017446539126980612) (lf 918828887084367916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 8634103159368411021388) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 8781388846397831544844) (lf 1744981) (lf 1744981)) (lf 991345)) (node (node (lf 99516339626117) (lf 98962489540660) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930775) (lf 138000118136840) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029675162) (lf 6494019616045590200356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522861)) (node (node (lf 4228112411) (lf 981884780768084022) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 1130512368859136032) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 127008828350631) (lf 8781532985775163473976) (lf 127008828350631) (lf 127008828350631)) (lf 3457381))) (node (node (node (lf 1204359) (lf 8633913981795782049820) (lf 1204359) (lf 1204359)) (node (lf 1333096279248764936) (lf 119855223881792) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 981896882577490058) (lf 792724797103849480) (lf 981896882577490058) (lf 981896882577490058)) (lf 2023603)) (node (node (lf 647199) (lf 8412634126500250615852) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 9150611997831264501844) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 7969741118750436147220) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 1269787) (lf 981883683269722164) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 1130500272888872972) (lf 3825655861) (lf 3825655861)) (node (lf 105784551419033653416149022) (lf 8781478931584518651940) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473723)) (node (node (lf 10625756950164884652048) (lf 954865381221597242) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 1130500274633703462) (lf 4765294659) (lf 4765294659)) (lf 1630361895557480490) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1026906483659112476) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 128651317035072) (lf 129205167022243) (lf 129205167022243)) (node (lf 14832738501) (lf 999900278654697480) (lf 14832738501) (lf 14832738501)) (lf 7986798647)) (node (node (lf 3288473609) (lf 94566456492076) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1117012562409160794) (lf 1466419) (lf 1466419)) (node (lf 1108007568621101254) (lf 855775192826560534) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3227925)) (node (node (lf 8043618172539944263818) (lf 7822257256844736544822) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814563866) (lf 137999446966294) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772459235) (lf 7305739406784581795878) (lf 15772459235) (lf 15772459235)) (lf 3457353)) (node (node (lf 12013887651) (lf 8043744288718243676218) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1130534359763107882) (lf 55531042054213) (lf 55531042054213)) (lf 15906676941) (lf 981886982677020730))) (node (node (node (lf 4899020805) (lf 7896017206044386557996) (lf 4899020805) (lf 4899020805)) (node (lf 95119232770189) (lf 119853210615880) (lf 95119232770189) (lf 95119232770189)) (node (lf 1966224) (lf 7010429357724455305228) (lf 1966224) (lf 1966224)) (lf 2056429)) (node (node (lf 12013756563) (lf 837768491032854580) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112869908) (lf 1035953267077333092) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16711885013) (lf 6125057710773940551712) (lf 16711885013) (lf 16711885013)) (lf 3211553)) (node (node (lf 121506572230797) (lf 1053942375476887606) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107381) (lf 1130500273828397082) (lf 12685107381) (lf 12685107381)) (node (lf 15369789605) (lf 7969822198936891752496) (lf 15369789605) (lf 15369789605)) (lf 3539285)) (node (node (lf 810742502000967812) (lf 1116994970625966138) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 1130534361105285182) (lf 1630279) (lf 1630279)) (lf 110621361578709332299202606) (lf 9060728928)))) (node (node (node (node (lf 548871) (lf 819740898383806492) (lf 548871) (lf 548871)) (node (lf 3288653861) (lf 981902372551442496) (lf 3288653861) (lf 3288653861)) (node (lf 58829040083011) (lf 792718200033984520) (lf 58829040083011) (lf 58829040083011)) (lf 811091)) (node (node (lf 112710479093893) (lf 1026915279751872556) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 1053954471447314508) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 7231952416195958210572) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 925761)) (node (node (lf 10256777044238822162438) (lf 954862083492184116) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 138001997414408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853205) (lf 6789194542823244169252) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 6375858207) (lf 1035927976699232310) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 1130494776941264932) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16175128805) (lf 8781541992974418231352) (lf 16175128805) (lf 16175128805)) (lf 3408231))) (node (node (node (lf 1335435) (lf 954848888547180572) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 131948912312384) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173196812426) (lf 891803990382395400) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1859795)) (node (node (lf 1433745) (lf 9150539918246993887276) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 8634058128869695373398) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 7231952420594004721684) (lf 48934106488855) (lf 48934106488855)) (lf 3178765)) (node (node (lf 85231410240267290920763402) (lf 1080962874132398132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023605) (lf 1130525561656688652) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967062742) (lf 8191237164420267802660) (lf 14967062742) (lf 14967062742)) (lf 3244351)) (node (node (lf 88521290514576) (lf 1026922976333267002) (lf 88521290514576) (lf 88521290514576)) (node (lf 13624713411) (lf 1130511269750145062) (lf 13624713411) (lf 13624713411)) (lf 9224444023324234498250) (lf 3506547))) (node (node (node (lf 11074117765) (lf 1116978477548699676) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 112156629106760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906480269) (lf 972881979022753800) (lf 15906480269) (lf 15906480269)) (lf 16712130743)) (node (node (lf 1187981) (lf 1035922480751755308) (lf 1187981) (lf 1187981)) (node (lf 12282405043) (lf 9150639022727563657306) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 855785088431357974) (lf 48934106603593) (lf 48934106603593)) (lf 3277079)) (node (node (lf 18143888236565) (lf 8412553067204515938358) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559963) (lf 138000520839190) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007363) (lf 8781478932684030279718) (lf 15504007363) (lf 15504007363)) (lf 3260747)) (node (node (lf 3557138469) (lf 8634058113476532584506) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289283) (lf 1130512369932877872) (lf 117111747289283) (lf 117111747289283)) (lf 1957999) (lf 6442975243))) (node (node (node (lf 106507) (lf 6863008545114027376684) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 136347495694408) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 7969660049559096819724) (lf 6107619411) (lf 6107619411)) (lf 1941725)) (node (node (lf 46732801187861) (lf 918833285130879028) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 1080990362862747750) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558297154224275530) (lf 7010501426313609642016) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227943)) (node (node (lf 103914386137229) (lf 100062001168438) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 1130512368456482842) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 7969876242132420296752) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 8412526040113556504708) (lf 6443040832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 1130514570432561222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 132507192058031) (lf 131950724497520)))) (node (node (node (node (lf 286739) (lf 8412535038512355262492) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 1080981565829988416) (lf 3288653833) (lf 3288653833)) (node (lf 99739700883462732043010058) (lf 747687700647411720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023669)) (node (node (lf 7527046280383705464964) (lf 94566456229932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 8855401042256591503444) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 8191327223218675843084) (lf 117112149942421) (lf 117112149942421)) (lf 3219847)) (node (node (lf 14563942549) (lf 954862085505450036) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322663) (lf 1103463281961631756) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 7453277329477995986980) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 12819095707) (lf 8634103147273783115830) (lf 12819095707) (lf 12819095707)) (node (lf 105015575691422) (lf 1130504672546062372) (lf 105015575691422) (lf 105015575691422)) (node (lf 16108011748) (lf 8191246185913173721150) (lf 16108011748) (lf 16108011748)) (lf 3441003))) (node (node (node (lf 1597603) (lf 1053928081825726492) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 1053967664244621376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 182524098199564) (lf 882802288551657480) (lf 182524098199564) (lf 182524098199564)) (lf 2040053)) (node (node (lf 1433735) (lf 8855401020266358947884) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 1053959967663194198) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881991) (lf 738675003700232214) (lf 122610110881991) (lf 122610110881991)) (lf 3293453)) (node (node (lf 120407194837147) (lf 1026919679543509044) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 1130491477332590612) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610177982622) (lf 8191327236412815376420) (lf 122610177982622) (lf 122610177982622)) (lf 3547567)) (node (node (lf 2886000675) (lf 1116994970222854202) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1130525563401519142) (lf 14161600707) (lf 14161600707)) (lf 9224444022773874507946) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1035913684658733084) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1053958868151468104) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 666609712141336588) (lf 7449731147) (lf 7449731147)) (lf 16712130777)) (node (node (lf 1204243) (lf 1116987274044571692) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1053967664244621408) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 6493992588950267789338) (lf 66526426882121) (lf 66526426882121)) (lf 3195163)) (node (node (lf 1279039888305635348) (lf 837769594705231926) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276715) (lf 138001997414422) (lf 105015911276715) (lf 105015911276715)) (node (lf 8634112179769926238370) (lf 7969885243834116915238) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457357)) (node (node (lf 55528894341157) (lf 1116994970223116346) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 1130507972423172152) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574823) (lf 8456241163))) (node (node (node (lf 1155211) (lf 8412535047308448284716) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 126452293746760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 6051225687487578062860) (lf 14295916739) (lf 14295916739)) (lf 8523735135)) (node (node (lf 14295408787) (lf 98962489475124) (lf 14295408787) (lf 14295408787)) (node (lf 103915996881045) (lf 1117024657439916144) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439179) (lf 7969885240535582031904) (lf 121510733439179) (lf 121510733439179)) (lf 3457321)) (node (node (lf 8117414155484147122316) (lf 918834387998048310) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356244535) (lf 1130534358689366042) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012120989734) (lf 7231979461982978293816) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3162463)) (node (node (lf 3691372583) (lf 8456306752) (lf 3691372583) (lf 3691372583)) (node (lf 126457193447558) (lf 1130534361910591562) (lf 126457193447558) (lf 126457193447558)) (lf 131957436268718) (lf 8043555121041219354652)))) (node (node (node (node (lf 1138821) (lf 819740902544556060) (lf 1138821) (lf 1138821)) (node (lf 3825508361) (lf 1035947767908483136) (lf 3825508361) (lf 3825508361)) (node (lf 120410282221763) (lf 891802890870751240) (lf 120410282221763) (lf 120410282221763)) (lf 2007219)) (node (node (lf 253969) (lf 1026915279751938092) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1053958868151566420) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 7231862348601457147924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293443)) (node (node (lf 14496825492) (lf 8634040095779488186420) (lf 14496825492) (lf 14496825492)) (node (lf 1107989974287311014) (lf 1130491476795719692) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332690034775) (lf 7305739405685070168100) (lf 53332690034775) (lf 53332690034775)) (lf 3522871)) (node (node (lf 1318945) (lf 9150639002936354357302) (lf 1318945) (lf 1318945)) (node (lf 4362592289) (lf 1130514568150859812) (lf 4362592289) (lf 4362592289)) (node (lf 1925227) (lf 8191327254005001420868) (lf 1925227) (lf 1925227)) (lf 3244399))) (node (node (node (lf 1409359877) (lf 918820094346887196) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 1117019159478976576) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906480331) (lf 882806686598234120) (lf 15906480331) (lf 15906480331)) (lf 8523800679)) (node (node (lf 1140957193) (lf 981879285223211052) (lf 1140957193) (lf 1140957193)) (node (lf 131953275027628) (lf 1026938371241181270) (lf 131953275027628) (lf 131953275027628)) (node (lf 9076798002144061571270) (lf 792723697592205334) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260687)) (node (node (lf 120409073901723) (lf 1080962875072053300) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 1130507970007253012) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 7305703377987562766374) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 15235063971) (lf 102263037689914) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1130511270018580522) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906726061) (lf 94567329153068))) (node (node (node (lf 319495) (lf 1116978477951549468) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 117654187327560) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915729) (lf 6124985642184786214924) (lf 16174915729) (lf 16174915729)) (lf 1121531563521802424)) (node (node (lf 5570224147) (lf 8486322028001467220020) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 126452293746784) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 7231952423892539605018) (lf 66526963769417) (lf 66526963769417)) (lf 3440925)) (node (node (lf 103914654638235) (lf 981884780365217846) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 1130491477735243802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1603336999258325028) (lf 7969822195638356869162) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391829)) (node (node (lf 99517413499013) (lf 8855473085556978401338) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284410613892) (lf 1130512370872401982) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826438324303) (lf 1053962168901124186))) (node (node (node (lf 1155085) (lf 8043618180232095678508) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 954875279644983372) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 6789140486433576091660) (lf 14430134419) (lf 14430134419)) (lf 1040505)) (node (node (lf 14295474325) (lf 1080962874132135988) (lf 14295474325) (lf 14295474325)) (node (lf 9002857884217955877012) (lf 137999044263944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 6789149506826970382372) (lf 122610245066907) (lf 122610245066907)) (lf 3260715)) (node (node (lf 2214846487) (lf 954863185017077814) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 1130500274231050272) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911015) (lf 7305793459875714990136) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 127005338427555) (lf 1117004865827602496) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964805) (lf 666609712007053320) (lf 48933166964805) (lf 48933166964805)) (lf 7584210993) (lf 810733699129049116))))) (node (node (node (node (node (lf 155653) (lf 9150395794262824747036) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 1053958868151468096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460469257547055112) (lf 91262015422472) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16175177905)) (node (node (lf 81000834017453136398098442) (lf 954857684640202796) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 9150611993433217990732) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 6789149493632830849036) (lf 48933972369429) (lf 48933972369429)) (lf 991329)) (node (node (lf 7822230220957683957892) (lf 1116991671688036404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 138000520839176) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 6789167521225479897124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178801)) (node (node (lf 6375596059) (lf 8634058111277509328950) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 1130514567882424352) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143297191) (lf 7453376419664914595896) (lf 131407143297191) (lf 131407143297191)) (lf 3506533))) (node (node (node (lf 1335431) (lf 837755301054070812) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 125351037239360) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 828753594659684360) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2056419)) (node (node (lf 81605370723245044590002182) (lf 8486421102795223040044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 1026937271729553492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587159) (lf 7010555462912068419604) (lf 48934106587159) (lf 48934106587159)) (lf 3227913)) (node (node (lf 50029725442067) (lf 1026919677798645812) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362543159) (lf 1130507969470382092) (lf 4362543159) (lf 4362543159)) (node (lf 105785658228184424395685918) (lf 7231979450987862016036) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506491)) (node (node (lf 10625756967207516225552) (lf 963872580610555962) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 1103483074916057126) (lf 5033730115) (lf 5033730115)) (lf 13355938164155175485482) (lf 3359091))) (node (node (node (lf 4630618117) (lf 1035913683048071196) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1117024657037197376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906480325) (lf 1071957873766367240) (lf 15906480325) (lf 15906480325)) (lf 7986667575)) (node (node (lf 3288604689) (lf 8486529189186280128556) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 119855223930970) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951430) (lf 891809487940616214) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162391)) (node (node (lf 8043618171440365453450) (lf 7896044233139708969014) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414162721943142426) (lf 137999715434518) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 7453313359374526644262) (lf 15369789635) (lf 15369789635)) (lf 3490121)) (node (node (lf 15235113123) (lf 963872583295090746) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 1130504673351368752) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 102263642112058))) (node (node (node (lf 4899086345) (lf 810742497369554988) (lf 4899086345) (lf 4899086345)) (node (lf 130303739125925) (lf 1053962166686400584) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 2056413)) (node (node (lf 14161240211) (lf 837768493180338228) (lf 14161240211) (lf 14161240211)) (node (lf 11363446580124630417428) (lf 1053967665586847844) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 136354006221012) (lf 6272631663363885400096) (lf 136354006221012) (lf 136354006221012)) (lf 3244321)) (node (node (lf 88521223348365) (lf 1080963973643763766) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107373) (lf 1130504671874973722) (lf 12685107373) (lf 12685107373)) (node (lf 15906676901) (lf 8191183127821809025072) (lf 15906676901) (lf 15906676901)) (lf 3359063)) (node (node (lf 1026919682631049378) (lf 112155286896704) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 1130514570298343492) (lf 56630687899719) (lf 56630687899719)) (lf 110621361574202983892762670) (lf 8456503307)))) (node (node (node (node (lf 155659) (lf 7896026204447548293148) (lf 155659) (lf 155659)) (node (lf 3825524773) (lf 117654187327552) (lf 3825524773) (lf 3825524773)) (node (lf 58829979623499) (lf 828746997589819400) (lf 58829979623499) (lf 58829979623499)) (lf 811059)) (node (node (lf 112711552966797) (lf 1053936877918748716) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 1117004866230616140) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 7305739392490930634764) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 794689)) (node (node (lf 10256777044239291965446) (lf 8412670159695316156468) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 138002265882632) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 7010555471708161441828) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 10805829787) (lf 1080963973644025910) (lf 10805829787) (lf 10805829787)) (node (lf 105015844192430) (lf 1130496975964553252) (lf 105015844192430) (lf 105015844192430)) (node (lf 16711999717) (lf 7305793463174249873470) (lf 16711999717) (lf 16711999717)) (lf 3457383))) (node (node (node (lf 1597579) (lf 981870486714056732) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 136347495694400) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 972868784883023880) (lf 1679437) (lf 1679437)) (lf 1859763)) (node (node (lf 1302667) (lf 954857687458938924) (lf 1302667) (lf 1302667)) (node (lf 7583703085) (lf 9150566962934502342742) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 7305739396888977145876) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 1116991671688233012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 1130534357749841932) (lf 8120639541) (lf 8120639541)) (node (lf 122610177982622) (lf 8191246171619522560036) (lf 122610177982622) (lf 122610177982622)) (lf 3277119)) (node (node (lf 1335331) (lf 1035930175722225722) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1130512369261789222) (lf 14161584323) (lf 14161584323)) (lf 9224444023324234498218) (lf 3252619))) (node (node (node (lf 13221601413) (lf 85770363469852) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 112158642372680) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854107422429315212) (lf 999903577189629960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781975)) (node (node (lf 11879587985) (lf 1053936879261270060) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 1053962168028708954) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 882806686598234134) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 18143888236557) (lf 8486340043499488362550) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648939) (lf 138001057775638) (lf 103916399648939) (lf 103916399648939)) (node (lf 15504007331) (lf 7969849215037097885734) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 6778363941) (lf 981886981804605498) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311491) (lf 1130514568956166192) (lf 125907840311491) (lf 125907840311491)) (lf 62129856929895) (lf 125353654517824))) (node (node (node (lf 221195) (lf 819749694476828716) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 8456503368) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 8191020978444014092300) (lf 5839151171) (lf 5839151171)) (lf 1941693)) (node (node (lf 10182836931262867980292) (lf 954862082686713908) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996995733) (lf 1117019159881777254) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558297154224275482) (lf 6789149504627947126816) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260711)) (node (node (lf 121506572181645) (lf 100064014434358) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 1130514567479771162) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 7969885249331675054128) (lf 61029808136231) (lf 61029808136231)) (lf 3440987)) (node (node (lf 1026919682631049348) (lf 125351037042752) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768159698950) (lf 1130525565549002822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411994799) (lf 6641602571436743295004)))) (node (node (node (node (lf 548883) (lf 8486322014807327686684) (lf 548883) (lf 548883)) (node (lf 3825524745) (lf 117656200593472) (lf 3825524745) (lf 3825524745)) (node (lf 99740291179273090748661770) (lf 792723697592205320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056437)) (node (node (lf 7527046286980976582794) (lf 918828887084433452) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 9150548947436481200212) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 6051225691885624573972) (lf 119311307415701) (lf 119311307415701)) (lf 3227907)) (node (node (lf 14564139157) (lf 8043744285419708792884) (lf 14564139157) (lf 14564139157)) (node (lf 855785096552530086) (lf 1130484879725854732) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832738461) (lf 7969786163542802956324) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 14966579355) (lf 1026920779055136822) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 1130507971080994852) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16644882660) (lf 8191327250706466537534) (lf 16644882660) (lf 16644882660)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 1080949679992602652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 1080989262411497536) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495237412451287052) (lf 891809487940616200) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007269)) (node (node (lf 1433759) (lf 963864886713696300) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 1080981565830070358) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415303) (lf 738678302235164694) (lf 135804250415303) (lf 135804250415303)) (lf 3162383)) (node (node (lf 102814874558611) (lf 1035926878798266420) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 1130493676355878932) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 8781623046772594769956) (lf 53332690018337) (lf 53332690018337)) (lf 3178821)) (node (node (lf 11208532131) (lf 102263037624378) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1130534359494672422) (lf 15235342531) (lf 15235342531)) (lf 16175177963) (lf 3416479))) (node (node (node (lf 882795696851353733) (lf 9150638988642703196188) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 24741897609229) (lf 1117009263874179144) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 5682263784414951669772) (lf 6375989319) (lf 6375989319)) (lf 16712130745)) (node (node (lf 1543675923) (lf 819754092523339828) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1080989262411497568) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 6789140494130157486106) (lf 53332287332425) (lf 53332287332425)) (lf 3244315)) (node (node (lf 1279038238836817932) (lf 100060390490166) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 138002265882646) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 8191327237512327004198) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 99517413499043) (lf 102263037886522) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 1130525564609478712) (lf 125907840311429) (lf 125907840311429)) (lf 69826572574799) (lf 9329164352))) (node (node (node (lf 1269899) (lf 8855256905078282829868) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 131949851967560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (lf 8523735103)) (node (node (lf 99516339626131) (lf 1026919677798383668) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 137998104625160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439131) (lf 8191327234213792120864) (lf 121510733439131) (lf 121510733439131)) (lf 3522857)) (node (node (lf 8117414157133615890572) (lf 954863183003811894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356244527) (lf 1130493677161185312) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007367) (lf 7305766438277950718008) (lf 15504007367) (lf 15504007367)) (lf 3244383)) (node (node (lf 6912663591) (lf 954875276826345536) (lf 6912663591) (lf 6912663591)) (node (lf 1035945575395639430) (lf 1130525566756962392) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131957436235950) (lf 8412490002516081475612)))) (node (node (node (node (lf 1204357) (lf 837755296893321244) (lf 1204357) (lf 1204357)) (node (lf 3825606665) (lf 1053962166686400576) (lf 3825606665) (lf 3825606665)) (node (lf 129206375243971) (lf 972867685371379720) (lf 129206375243971) (lf 129206375243971)) (lf 2056439)) (node (node (lf 385041) (lf 1116987273641525292) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 1080980466318442580) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 7969732111551181389844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3318163)) (node (node (lf 118759605141652) (lf 963869284760207412) (lf 118759605141652) (lf 118759605141652)) (node (lf 1107989974220161190) (lf 1130493675819008012) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701915) (lf 7453313358275015016484) (lf 69825498701915) (lf 69825498701915)) (lf 3359035)) (node (node (lf 35736342749213) (lf 1053942376819408950) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953509409) (lf 1130525563267301412) (lf 35737953509409) (lf 35737953509409)) (node (lf 61030076604459) (lf 8191327255104513048646) (lf 61030076604459) (lf 61030076604459)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 954848889352650780) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 126452293746752) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980237) (lf 891813885987192840) (lf 13758980237) (lf 13758980237)) (lf 8523800663)) (node (node (lf 2214731789) (lf 1026915279752134700) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328720) (lf 1035945570495938646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999917878962176198) (lf 855774093314916374) (lf 999917878962176198) (lf 999917878962176198)) (lf 3293455)) (node (node (lf 120409073868947) (lf 1116991672091082804) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 1130525562193559572) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 7969786164642314584102) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 11476983971) (lf 8633995063081749282874) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1130512369530224682) (lf 1613893) (lf 1613893)) (lf 16175177957) (lf 98965375156276))) (node (node (node (lf 581639) (lf 6715425585324827770924) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 1053959967663112264) (lf 103915728511147) (lf 103915728511147)) (node (lf 1966284) (lf 6272559594774731063308) (lf 1966284) (lf 1966284)) (lf 2056427)) (node (node (lf 10403094675) (lf 8855256909476329340980) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 128651317035104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136903762043093) (lf 7305739400187512029210) (lf 136903762043093) (lf 136903762043093)) (lf 3490077)) (node (node (lf 86322065875085) (lf 100062001102902) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 1130493676758532122) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1603336999258325028) (lf 7010591507102250238000) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597)) (node (node (lf 125906229502117) (lf 1035930177333149754) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 1130514569895690302) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826438291535) (lf 119855828156506))) (node (node (node (lf 42334217805837) (lf 8633913990591875072044) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 1026932871938179148) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 7231862344203410636812) (lf 14698569923) (lf 14698569923)) (lf 1040497)) (node (node (lf 12147925125) (lf 1116991671687970868) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 137999446966280) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 7305658340891777351716) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 4228128799) (lf 963870382258569270) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1130504672277626912) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577781959) (lf 7453367412465659838520) (lf 16577781959) (lf 16577781959)) (lf 3375461)) (node (node (lf 127005875298467) (lf 112158642372672) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 792710503452475400) (lf 40136939708425) (lf 40136939708425)) (lf 1974511) (lf 7822230220953321111580))))) (node (node (node (node (node (lf 286725) (lf 810733703289798684) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 1117009263874179136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 96760244649992) (lf 1663051) (lf 1663051)) (lf 16175177905)) (node (node (lf 95118293082253) (lf 963864884029161516) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 1026932873683042380) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 6789167508031340363788) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 991297)) (node (node (lf 10256632915856606773254) (lf 7822338320538517733428) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730989123407855654) (lf 138001057775624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 7010528450110397169700) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309873)) (node (node (lf 4228112407) (lf 981884782781349942) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 1130525562998865952) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805189808295) (lf 7969885253729721565240) (lf 135805189808295) (lf 135805189808295)) (lf 3539301))) (node (node (node (lf 1597575) (lf 85766739329052) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 126450683084864) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173263995018) (lf 855775192826560520) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 2056403)) (node (node (lf 1187979) (lf 918828890439909420) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1035944470984310868) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 7969786154746709934100) (lf 52232775721031) (lf 52232775721031)) (lf 3260681)) (node (node (lf 50031738724379) (lf 1035926877187604532) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639543) (lf 1130512367516958732) (lf 8120639543) (lf 8120639543)) (node (lf 105785658223678075989245982) (lf 7453367401470543560740) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522875)) (node (node (lf 10625756967207516209168) (lf 981886979388473402) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033746499) (lf 1130504672680280102) (lf 5033746499) (lf 5033746499)) (lf 131407411765419) (lf 3391859))) (node (node (node (lf 4630683653) (lf 1053928081825988636) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 131949851967552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931085) (lf 882809985133166600) (lf 13758931085) (lf 13758931085)) (lf 16712130791)) (node (node (lf 10805715085) (lf 9150611975841031946284) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 8634112174264247173210) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 972874282441244694) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 8043618172539877081226) (lf 8043618185729653817398) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559987) (lf 137999849668630) (lf 105016045559987) (lf 105016045559987)) (node (lf 15369789603) (lf 7969822193439333613606) (lf 15369789603) (lf 15369789603)) (lf 3162443)) (node (node (lf 1351717) (lf 981886979791339578) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1130507971886301232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906480301) (lf 102263910547514))) (node (node (node (lf 9740205138888510980100) (lf 9150395803058917769260) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 119855223881800) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 7305577262904345001996) (lf 5839167571) (lf 5839167571)) (lf 2056381)) (node (node (lf 945853788618653843) (lf 837768495193604148) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1387137825643986964) (lf 1080989263351119972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 6493992592248802672672) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 103914654638221) (lf 1116992771199598646) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 1130507970409906202) (lf 12685107357) (lf 12685107357)) (node (lf 15369543845) (lf 8781478938181588418608) (lf 15369543845) (lf 15369543845)) (lf 3408215)) (node (node (lf 1026915284114751620) (lf 116553870278720) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 1130525565414785092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192090855) (lf 126452897923174)))) (node (node (node (node (lf 286731) (lf 8043600157037493141532) (lf 286731) (lf 286731)) (node (lf 2617548809) (lf 1035945568885194816) (lf 2617548809) (lf 2617548809)) (node (lf 58829979639883) (lf 792721498568917000) (lf 58829979639883) (lf 58829979639883)) (lf 679987)) (node (node (lf 6346382602072256233604) (lf 1080958476085624876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 963886874932985940) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 7969822179145682452492) (lf 119311307530437) (lf 119311307530437)) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 8634031088580233429044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 138003608223752) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 7231916400593078714404) (lf 14832853149) (lf 14832853149)) (lf 3473717)) (node (node (lf 12819112095) (lf 1116992771199860790) (lf 12819112095) (lf 12819112095)) (node (lf 105015844192414) (lf 1130500274499485732) (lf 105015844192414) (lf 105015844192414)) (node (lf 16712081639) (lf 7969876249829001691198) (lf 16712081639) (lf 16712081639)) (lf 3539303))) (node (node (node (lf 1335443) (lf 85768349941788) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8456503360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 828755793682972680) (lf 42336231399437) (lf 42336231399437)) (lf 1728691)) (node (node (lf 1433739) (lf 8043744281021662281772) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 981902374967394390) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 7231979442191768993812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 85232590957989897477251082) (lf 98964503003188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 137998641578004) (lf 8120705081) (lf 8120705081)) (node (lf 14967062686) (lf 8781541981979301953572) (lf 14967062686) (lf 14967062686)) (lf 3309887)) (node (node (lf 2617548835) (lf 1053944574500143162) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1130514568285077542) (lf 15235326147) (lf 15235326147)) (lf 9224444023324234301610) (lf 3449251))) (node (node (node (lf 11074183301) (lf 9150611967044938924060) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 963886874261880904) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 891820483057057800) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 1319057) (lf 9150666019036560490540) (lf 1319057) (lf 1319057)) (node (lf 12148170915) (lf 1080983765792981082) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 6051252716781923729434) (lf 53332287348809) (lf 53332287348809)) (lf 3326231)) (node (node (lf 15944730714125) (lf 8633913996089433210934) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 138001460477974) (lf 103916399648923) (lf 103916399648923)) (node (lf 15772442819) (lf 7305793449980110340134) (lf 15772442819) (lf 15772442819)) (lf 3375437)) (node (node (lf 3557072901) (lf 1035930175722487866) (lf 3557072901) (lf 3557072901)) (node (lf 125908377182403) (lf 1130525564072607792) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574827) (lf 128652189450304))) (node (node (node (lf 352267) (lf 7896026213243641315372) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 1053967664244621384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 8781316788803793485836) (lf 14430150867) (lf 14430150867)) (lf 1810621)) (node (node (lf 10537312403) (lf 963869282075672628) (lf 10537312403) (lf 10537312403)) (node (lf 99517816152213) (lf 1080992561886003306) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 7231952427191074488352) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309863)) (node (node (lf 8117414157133615939732) (lf 918834385984782390) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 851282596235411612) (lf 1130522264061280282) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 13208400242012121219110) (lf 8191246178216592326704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755)) (node (node (lf 1368103) (lf 131948912115776) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1130534361642156102) (lf 127008023044291) (lf 127008023044291)) (lf 131957436268774) (lf 774704902110019612)))) (node (node (node (node (lf 548899) (lf 8633895967397272535068) (lf 548899) (lf 548899)) (node (lf 3825606693) (lf 119853210615872) (lf 3825606693) (lf 3825606693)) (node (lf 99740291233317385855918090) (lf 828752495148040200) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007267)) (node (node (lf 7527046286980775231620) (lf 954857684640268332) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 981901273442500692) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 6051252713483388846100) (lf 121510330671253) (lf 121510330671253)) (lf 3252619)) (node (node (lf 14564139169) (lf 963869282746941492) (lf 14564139169) (lf 14564139169)) (node (lf 1107989974287311026) (lf 137998104707084) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 995415378645057692) (lf 7010591500505180471332) (lf 995415378645057692) (lf 995415378645057692)) (lf 3408183)) (node (node (lf 14966841503) (lf 1035927978309894198) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 1130511269615927332) (lf 35738356162593) (lf 35738356162593)) (node (lf 16644964582) (lf 7969885260326791331908) (lf 16644964582) (lf 16644964582)) (lf 3506539))) (node (node (node (lf 1089541) (lf 85770363207708) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 125352782102592) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980293) (lf 972874282441244680) (lf 13758980293) (lf 13758980293)) (lf 2007253)) (node (node (lf 783713206245867654) (lf 8486484153190006341676) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 132503030833297) (lf 1117010363385905238) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 747687700647411734) (lf 122609976631495) (lf 122609976631495)) (lf 3211535)) (node (node (lf 120407060603027) (lf 9150639001836842729524) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 1130494775867523092) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 6789167522324991524902) (lf 6510338081) (lf 6510338081)) (lf 3195205)) (node (node (lf 11476967587) (lf 981886979388538938) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1130500274902138922) (lf 14161633475) (lf 14161633475)) (lf 15906726117) (lf 3383707))) (node (node (node (lf 73735) (lf 1053928083168247836) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 116556688949320) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 5903624713299868942348) (lf 7449731143) (lf 7449731143)) (lf 136905775325369)) (node (node (lf 1812111379) (lf 819754094670823476) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1117018059967332448) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 7010501423015074758682) (lf 66526963769429) (lf 66526963769429)) (lf 3277083)) (node (node (lf 88521223397525) (lf 954863182198341686) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 138003608223766) (lf 102816351084699) (lf 102816351084699)) (node (lf 195719848542276) (lf 8781623047872106397734) (lf 195719848542276) (lf 195719848542276)) (lf 3539277)) (node (node (lf 125905692565667) (lf 1026922978078392378) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1130534360702631992) (lf 125908377182341) (lf 125908377182341)) (lf 69826438324327) (lf 1035945568885194763))) (node (node (node (lf 1400971) (lf 819749698637578284) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 136347898544200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 6051252709085342334988) (lf 14698602707) (lf 14698602707)) (lf 8523604031)) (node (node (lf 10537312389) (lf 1035926877187342388) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 137998641561608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733373595) (lf 6272640672762163413028) (lf 121510733373595) (lf 121510733373595)) (lf 3195179)) (node (node (lf 1302559) (lf 8412670160794827784246) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 1130494776672829472) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007335) (lf 7969849224932702535736) (lf 15504007335) (lf 15504007335)) (lf 3277151)) (node (node (lf 56628540137507) (lf 112156629106752) (lf 56628540137507) (lf 56628540137507)) (node (lf 126458200121478) (lf 1130534362850115672) (lf 126458200121478) (lf 126458200121478)) (lf 131407344877742) (lf 8855211860285916020764)))) (node (node (node (node (lf 1335429) (lf 8043618171436002656284) (lf 1335429) (lf 1335429)) (node (lf 1333096279248781348) (lf 1080983764853276736) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 129207314784459) (lf 999889283538255880) (lf 129207314784459) (lf 129207314784459)) (lf 2023651)) (node (node (lf 647185) (lf 94566456295468) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1117009263874277460) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 8191093040436098662420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567)) (node (node (lf 14497022100) (lf 981883681256456244) (lf 14497022100) (lf 14497022100)) (node (lf 1515577) (lf 1130494775330652172) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 7969822192339821985828) (lf 69825498701911) (lf 69825498701911)) (lf 3391803)) (node (node (lf 53330676293661) (lf 1080963974583681078) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477601) (lf 1130534359360454692) (lf 4362477601) (lf 4362477601)) (lf 1630363545429098570) (lf 3309935))) (node (node (node (lf 4630585349) (lf 954848891365916700) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649251) (lf 1080992560946430016) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713566560397) (lf 909828284765110280) (lf 112713566560397) (lf 112713566560397)) (lf 8523800631)) (node (node (lf 3288473613) (lf 1080958476085887020) (lf 3288473613) (lf 3288473613)) (node (lf 131953275027600) (lf 1080981566769725526) (lf 131953275027600) (lf 131953275027600)) (node (lf 1108007568621101266) (lf 792724797103849494) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 837769590544482358) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629418) (lf 1130534358286712852) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 7010591501604692099110) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 12013854883) (lf 954865382027067450) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1130514568553513002) (lf 46734412161093) (lf 46734412161093)) (lf 16175177933) (lf 100059853537291))) (node (node (node (lf 1368199) (lf 810742495222071340) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1117010363385823304) (lf 97318390292621) (lf 97318390292621)) (node (lf 1671312) (lf 6493920523659648335884) (lf 1671312) (lf 1671312)) (lf 2056411)) (node (node (lf 12013707411) (lf 9150404814656219037748) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 131949851967584) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 8191183115727181119514) (lf 14564384981) (lf 14564384981)) (lf 3522845)) (node (node (lf 103914386186389) (lf 1026920777310011446) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224218816401005428890) (lf 1130494776270176282) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 195719848296484) (lf 7231952435987167510576) (lf 195719848296484) (lf 195719848296484)) (lf 3473749)) (node (node (lf 125905692565637) (lf 1053944575842664506) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 1130522266477199422) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438291503) (lf 119856096591962))) (node (node (node (lf 80999653353768227677749252) (lf 837764097147093036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1053954470105055308) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 7305649320498383061004) (lf 14698569875) (lf 14698569875)) (lf 1040481)) (node (node (lf 14295408773) (lf 98964502741044) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 137999715434504) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7969741127546529169444) (lf 120410684874907) (lf 120410684874907)) (lf 3326251)) (node (node (lf 6375612447) (lf 8634040096878999814198) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 1130507970812559392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577781927) (lf 7969876246530466807864) (lf 16577781927) (lf 16577781927)) (lf 3391845)) (node (node (lf 127005875364007) (lf 981901273039798336) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 828739301008310280) (lf 48933166964745) (lf 48933166964745)) (lf 16175194289) (lf 810733701276532764))))) (node (node (node (node (node (lf 548869) (lf 6863008536317934354460) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 116556688949312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060803) (lf 101158828032008) (lf 50032947060803) (lf 50032947060803)) (lf 1974449)) (node (node (lf 95118293049477) (lf 94564442964012) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 1035940072937799756) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 6789194529629104635916) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 925793)) (node (node (lf 10256777031044682629126) (lf 918833288486420532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104703966975552176150) (lf 138001460477960) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956382669815962) (lf 7969759141945038684196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375413)) (node (node (lf 6375596055) (lf 1026920777310273590) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 1130534359092019232) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870067985174806694) (lf 8191246182614638837816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079))) (node (node (node (lf 1204363) (lf 918820090991345692) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 128649974775872) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058123378647646346) (lf 882796790993436680) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056371)) (node (node (lf 1302673) (lf 954857685445673004) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 1053958869493825620) (lf 4362477615) (lf 4362477615)) (node (lf 52232775720983) (lf 7010591491709087449108) (lf 52232775720983) (lf 52232775720983)) (lf 3326217)) (node (node (lf 50031738707987) (lf 1053941275965521972) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362543157) (lf 1130514566540247052) (lf 4362543157) (lf 4362543157)) (node (lf 122610245099679) (lf 7969876235535350530084) (lf 122610245099679) (lf 122610245099679)) (lf 3162431)) (node (node (lf 10805829789) (lf 102261024358458) (lf 10805829789) (lf 10805829789)) (node (lf 13356277955) (lf 1130507971215212582) (lf 13356277955) (lf 13356277955)) (lf 129207851638955) (lf 3424627))) (node (node (node (lf 10000375941) (lf 1080949679992864796) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 136347898544192) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14832738445) (lf 891817184522125320) (lf 14832738445) (lf 14832738445)) (lf 16712130775)) (node (node (lf 11879456909) (lf 1026915281496997932) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1035947769519194202) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 999895880608120854) (lf 53332287348821) (lf 53332287348821)) (lf 3227927)) (node (node (lf 1286173) (lf 837769592691966006) (lf 1286173) (lf 1286173)) (node (lf 105016045559979) (lf 138000118136854) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772475619) (lf 8191183122324250886182) (lf 15772475619) (lf 15772475619)) (lf 3195211)) (node (node (lf 3557072931) (lf 8486484160886587736122) (lf 3557072931) (lf 3557072931)) (node (lf 97926681079912863791333380) (lf 1130511270421233712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8855504637150434525356) (lf 9060483136))) (node (node (node (lf 1138699) (lf 810742499382820908) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 128649974775880) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (lf 2007229)) (node (node (lf 1220629) (lf 98960878862388) (lf 1220629) (lf 1220629)) (node (lf 1387139475112755220) (lf 1053968765098475622) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232909840411) (lf 6789140497428692369440) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 121506840682637) (lf 100064014368822) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685058221) (lf 1130511268944838682) (lf 12685058221) (lf 12685058221)) (node (lf 9003074083391570215076) (lf 7305793455477668479024) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490135)) (node (node (lf 1026919682161262724) (lf 117653516124224) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 1130534361507938372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192090799) (lf 126452293746699)))) (node (node (node (node (lf 548875) (lf 819740900531290140) (lf 548875) (lf 548875)) (node (lf 3825606695) (lf 1053959967663112256) (lf 3825606695) (lf 3825606695)) (node (lf 58829979607107) (lf 828750296124751880) (lf 58829979607107) (lf 58829979607107)) (lf 1666396739890462770)) (node (node (lf 7526974222789667537028) (lf 1116987273641459756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 8634040113371674230868) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785941) (lf 8191237151226128269324) (lf 121510330785941) (lf 121510330785941)) (lf 3195139)) (node (node (lf 12416458901) (lf 9150539922645040398388) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 138004682096648) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 7305703376888051138596) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 14966595743) (lf 100064014630966) (lf 14966595743) (lf 14966595743)) (node (lf 105015844126878) (lf 1103483074781839396) (lf 105015844126878) (lf 105015844126878)) (node (lf 16712081637) (lf 7969885257028256448574) (lf 16712081637) (lf 16712081637)) (lf 3359083))) (node (node (node (lf 1597587) (lf 1026906483658850332) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1035953265466703936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182524098199620) (lf 828759092217905160) (lf 182524098199620) (lf 182524098199620)) (lf 9224480056518695862450)) (node (node (lf 1302663) (lf 8412679162496524402732) (lf 1302663) (lf 1302663)) (node (lf 7583834161) (lf 1026938369496318038) (lf 7583834161) (lf 7583834161)) (node (lf 119311441748167) (lf 8191237155624174780436) (lf 119311441748167) (lf 119311441748167)) (lf 3260685)) (node (node (lf 85232590957989897410068490) (lf 9150611980239078457396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 1130488178797658132) (lf 12416639157) (lf 12416639157)) (node (lf 14967029918) (lf 8191264186018032074788) (lf 14967029918) (lf 14967029918)) (lf 3350935)) (node (node (lf 2885984291) (lf 1080966172667019322) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1130522264866586662) (lf 13624729795) (lf 13624729795)) (lf 9224435015574619766954) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1026906485403975708) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 116554675683400) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 999917870841004040) (lf 6375989323) (lf 6375989323)) (lf 16577650871)) (node (node (lf 1450129) (lf 1080958477025542188) (lf 1450129) (lf 1450129)) (node (lf 12148170899) (lf 1035953265466703968) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 6125057707475405668378) (lf 66526963769431) (lf 66526963769431)) (lf 3162395)) (node (node (lf 18143888187405) (lf 8855274924974350483510) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399583387) (lf 138001863180310) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772442787) (lf 7969876236634862157862) (lf 15772442787) (lf 15772442787)) (lf 3440973)) (node (node (lf 6778429477) (lf 1053944574500405306) (lf 6778429477) (lf 6778429477)) (node (lf 125908377247941) (lf 1130534360165761072) (lf 125908377247941) (lf 125908377247941)) (lf 62129856929871) (lf 9060728896))) (node (node (node (lf 614411) (lf 819749696624312364) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 125352782102600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 738667307118805004) (lf 14698586323) (lf 14698586323)) (lf 1126034063100707004)) (node (node (lf 12147925139) (lf 981883680853590068) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 1117021358905032810) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 7305739403486046912544) (lf 122610379350171) (lf 122610379350171)) (lf 3408169)) (node (node (lf 8117414157133615939724) (lf 8633995060882726027318) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 1130525562596212762) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 8191327243009885143088) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539291)) (node (node (lf 3691307043) (lf 136347495497792) (lf 3691307043) (lf 3691307043)) (node (lf 117661100425350) (lf 1130525565817438282) (lf 117661100425350) (lf 117661100425350)) (lf 1080995317913796782) (lf 7895981168451274506268)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150404801462079504412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 1026940568519524416) (lf 3288637449) (lf 3288637449)) (node (lf 99740291233317385788735498) (lf 882795691481792520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007251)) (node (node (lf 139275) (lf 94564443029548) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1035944469373648980) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 7010501419716539875348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3285391)) (node (node (lf 12349341844) (lf 8412679166894570913844) (lf 12349341844) (lf 12349341844)) (node (lf 1107986675685277862) (lf 1130488178260787212) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826911) (lf 7231952429390097743908) (lf 1826911) (lf 1826911)) (lf 3473719)) (node (node (lf 999903581619609754) (lf 8855491097756464660534) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4362592305) (lf 1130512369127571492) (lf 4362592305) (lf 4362592305)) (node (lf 16644964580) (lf 8781541999571487998020) (lf 16644964580) (lf 16644964580)) (lf 3539307))) (node (node (node (lf 872488965) (lf 918820090991411228) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 1080990361923141696) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832738507) (lf 855785088431357960) (lf 14832738507) (lf 14832738507)) (lf 2007221)) (node (node (lf 1187857) (lf 8634058105779951190060) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 117656200675414) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804653068487) (lf 765702099425329174) (lf 135804653068487) (lf 135804653068487)) (lf 3244303)) (node (node (lf 120409073885339) (lf 1053941277307781172) (lf 120409073885339) (lf 120409073885339)) (node (lf 136351858475188) (lf 1130500273425743892) (lf 136351858475188) (lf 136351858475188)) (node (lf 1859683) (lf 6789194543922755797030) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 12013838499) (lf 1053944574500208698) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1130507971483648042) (lf 15235375299) (lf 15235375299)) (lf 15906726093) (lf 981879286095626284))) (node (node (node (lf 188423) (lf 1080949680932519964) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 981902372551442504) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 6051198665889813790732) (lf 7449862223) (lf 7449862223)) (lf 16711884985)) (node (node (lf 1812127763) (lf 8412535051706494795828) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 125352782102624) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 6789149501329412243482) (lf 66526426865737) (lf 66526426865737)) (lf 3293467)) (node (node (lf 88521223397517) (lf 963870381587300406) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029098) (lf 138004682096662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 195719848542244) (lf 6789194546121779052586) (lf 195719848542244) (lf 195719848542244)) (lf 3375445)) (node (node (lf 125906229436579) (lf 8634112156672061128762) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839618) (lf 1130511271360757822) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 61030076833871) (lf 1035947770123173978))) (node (node (node (lf 1663115) (lf 837764092986343468) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 9150539935839179931724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 6493992581253686394892) (lf 14430134467) (lf 14430134467)) (lf 69826438225983)) (node (node (lf 12147990677) (lf 1053941275965259828) (lf 12147990677) (lf 12147990677)) (node (lf 9002839869819446395028) (lf 16844505096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066955) (lf 6494001601647080685604) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)) (node (node (lf 2214846491) (lf 8634031089679745056822) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 1130496975696117792) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040911047) (lf 8191210153817619808312) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 1026932871938015296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 1130534363252768862) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1974385) (lf 774704906270769180)))) (node (node (node (node (lf 1597573) (lf 837755299040804892) (lf 1597573) (lf 1597573)) (node (lf 1333096278577676296) (lf 1117012562409111616) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 129207314768067) (lf 1071946878649925640) (lf 129207314768067) (lf 129207314768067)) (lf 2023635)) (node (node (lf 253963) (lf 918828888426643500) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 116556689047636) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 6789149498030877360148) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178761)) (node (node (lf 14497022112) (lf 8634058110177997701172) (lf 14497022112) (lf 14497022112)) (node (lf 35737953558581) (lf 1130496974353940492) (lf 35737953558581) (lf 35737953558581)) (node (lf 69825364451415) (lf 8191183121224739258404) (lf 69825364451415) (lf 69825364451415)) (lf 3440955)) (node (node (lf 10625612834976808796176) (lf 102259413745722) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 1130496976098770982) (lf 1597507) (lf 1597507)) (lf 1630363545428901930) (lf 3342703))) (node (node (node (lf 1409392645) (lf 981870487116922908) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 1117021358502264896) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 972878680487821320) (lf 121509793849485) (lf 121509793849485)) (lf 7986798679)) (node (node (lf 2214731785) (lf 1116987273641721900) (lf 2214731785) (lf 2214731785)) (node (lf 131953275011216) (lf 1035947767908532314) (lf 131953275011216) (lf 131953275011216)) (node (lf 1108004270019068102) (lf 828753594659684374) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195157)) (node (node (lf 8043492070650799079562) (lf 837769591081353270) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629402) (lf 137999044263958) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023779) (lf 7231952430489609371686) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 15235080355) (lf 954865384040333370) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1130525563669954602) (lf 55530505183301) (lf 55530505183301)) (lf 16175177901) (lf 100064014286859))) (node (node (node (lf 1630343) (lf 7822230229749414133804) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 117656200593480) (lf 103915460059301) (lf 103915460059301)) (node (lf 16107798672) (lf 6789068428839538032652) (lf 16107798672) (lf 16107798672)) (lf 2056379)) (node (node (lf 14161191059) (lf 819754096684089396) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112869924) (lf 136347898544224) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711885015) (lf 8191327230915257237530) (lf 16711885015) (lf 16711885015)) (lf 3178785)) (node (node (lf 121506572230805) (lf 1035927976698970166) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 1130496975293464602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789637) (lf 7305739412282139934768) (lf 15369789637) (lf 15369789637)) (lf 3490133)) (node (node (lf 125906229436549) (lf 1080966173606936634) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 1130525565012131902) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 110621361578709332567638062) (lf 136348502524000))) (node (node (node (lf 81000833945388945089052676) (lf 94562832351276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 112158642536524) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 7969732107153134878732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040449)) (node (node (lf 14295670933) (lf 954862082686779444) (lf 14295670933) (lf 14295670933)) (node (lf 34638441930791) (lf 137999849668616) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675210) (lf 8191102056431446442020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457325)) (node (node (lf 2080595991) (lf 963870384271835190) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608856825886) (lf 1130511269347491872) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15503777959) (lf 8191237175415384080440) (lf 15503777959) (lf 15503777959)) (lf 3424613)) (node (node (lf 819750800901554310) (lf 116554675683392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 828743699054886920) (lf 48933166948361) (lf 48933166948361)) (lf 16175194289) (lf 8412526031313100505116))))))
set_option maxRecDepth 524288 in
private def p28504 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2a708c1ff0e930bf4082422b8c4e186c18b838c813f08ac04f8265179e2c3c1c68211043638445d9468d82fe04120abc1571c8108ae11580ab1c9908ae595809f044a38745c380bb052601a433286631c922f043a48e4d015e06540c88bf716ae2dc40b7814b01ae015c7108e2d0cb638d40518283176607fc17e81050d861b1434686910dbe1b440d0812b0252146c11588549c9b027c38c82248e93027c11282931c4e2cac04f82251c3a2e1c01688ad16e2052c7248bc10cca198413a81b317660a0c02c8031017638b4034865d0cb606542148bf716ae2fc471080d709ce1d22725c7b10da13926595809f044a38745c380bb1c5a0a4c034824d0cbe197432d825904962e740168031008222b45b8814b00fa1aa434686cf071e06542148bf716ae2fc406b84e70255089633286610cbe196c139827700ea0a640b141eb84ee058e0da824a813f1b045e0809f044a38745e78251165603143608bc1044a38745e7809f04a22cac038824f173a0124046815716e2051c04f86c11782089470e8bcf04a22cac038824f173a012404680910cba058c21d8bf109ce07aa723c7af0e6d058e5e782511656058c21d8bf08e9304ac05186d10f621ad20b1cbcf04a22cac0b18b3d01aa01b4723400982561b4436a86910d2e1ad43a480a300121042723c42b0cba36dc2228bf717ce38840c18e469c3b063438cc65f05260e3a112c09f0d822f045c38e2d0e32029c0ca819117ee2d5c5b88e211c3a089405f8b0e9c8f0e8c0958411044f1b543cd8748844b035c02b806d0cbe197432d8e350146089411389dd02522724367851b0d1a391636f81a09c6b035c02b8e349c5301b413d839b0186067c0518e290dbd1c6638c838d0cbe189c30d83171c870a741c74e418cbe1974712c07302813876712814b00e22caa38cc65f0e3238fc70e8bcf071e029c15b4e3f8cbe38ee0c6838e9c3b1b045e0809f049e2e741288b2b009201c438c8b87161e38ec0a3808d1c3a0c3471ec211176538ee02a80c31c5a09ec0368e27032a06445fb8b5716e2388471cc0d7014638d635986b50d6e1a3434886950dbe1b4436381a1025614640834e278cbe0e3a456c19117e91c661498bcf053a1c645d947ef8d921e6c375471984222c3a35fc7b10d7d0aee30382ba813f027c32f838b0e320e3a04fc09f0fde38d238cc719053a0a4c5d98bcf041e08245ea8b9d0f6f0cbc0f1409f8cba1edc04f865b0c4a186c0538195032206345fb8b5716e2035c7138bf11bb62fb426184ab115938de3da87a29c6b197432d86250c3606540c88bf716ae2dc42738bf11bb62fb426184ab11651b0632f865b00ea1b02719c43b084938c603b84289c5f1a6c37647ef8cca198c32e865b0c4a186c05380ab032a06440c68bf716e22e1c28f84e71c4a2fc46ed842509861fbc21d816e9c57376c26146c18532091a0f5cdb717ed027e04f8e2b16e1078e0f1801d03d5027e7168b8702ea027c04c87191be6197c32e8073028205140aa814702ae006c01680d1167a2cac01f807d0d5a1a5436081e5173a073c0754e2d82f22d5a715c17f16ad38a63d786b29c4f2dc45c38e251c4201ac33286630cba139c3f8812b02de05b436a804701221a5c215874908220e8c2228be69c4b051c0a4814b167a2cac711c0470119388632e865b08a6113c5f68ddb17e1387e70b8b9c9c3b197c05380a90725386e02e829d1c2f06cc0ff47198cbe0e2c5878e170e32195c2c58bd5042608645d98b9d1c33017414e81b30401385e7098dfa9c2b029c054838e9c2719e434288909c230c345ea47198e32186c30983330cb1383e00f803103c11c6638c8dfb91a219fc4474bf58cbe197445cc07302891ee66dc84be8e3319e444e865d1172197c43e87b917ea198c312861309a2135c45988ab093237ec07881430fee04945b8438d8cbe0e2e1c680b307151a7634e87189bf337e438d4e0d8c6a136c32c4e0b837a06fc3174e09824a0542384c7b30e11380e31b8e029c0f03340d44e058c7e0f8c2564e0385920bd2700c1950a5d37fe0dc80329bfb0d9407b8dfc8e271ed43894dfd8c620b2c19a82f49bf718d423684dd0a2203e424c4df98f6a1c1a6fbc467090d37d616181f306091e9e3d3860e8eb71eb43ad4df3918e19fc4444df1809a07926f7c7570ed31ed43b44ded81960ada3b1c7b50ec537ae32f835906b60b5c12246d98db21c2e3d6870a9bd300b401785509bcf0a5c1224de58c7a0de41824de38992378623284849bbf006c01783d8836f06dc0da8dd89bbb0ebc2104ddb80ee0ebc214435d8cbe0d8c1ae4dd98cbe0d726ebc0a70a591c9e3d787269bab017c1f8864b07dd374e39e8dd18f361b226e7c05f07e215ce2b9857b0c5d37361b082cb05e506e60db81b90c5d372e02f83f09b93017c1f74dc780ee196c2144dc5831e14aa3b8c7af0ee1370e4488363136526c644783631361370605981a89b7f196c32f89dc9b7b032c15e44c1852a17ca210c077084112ee260861f097536ee58584e7161936d603b83a91b6936e602f83a707e136de0c7852c9b6b10d42104db383be075c0194db18b8a189430b8daf8a2636b61b5866e9b57144c3374da98376090a3bec7b30ef9369e316861f03220c526d2c0e3027d368e2388473006536860dd8297040d367e28c846909d136760f983230439) (q (ReplayFast.packedGroup 6 0x26b276ecb5d16ca189c30d865b0cbe2cfc18d8303129a3b6e32d8edb06e20dec5204edb8cb6266c1ba89609db319fc4cd4ed78d122bb276ac37912993b4e16282de9da32c945ed4ecf80e6196c32f8249048e00b40598bf49d9b062c0ab4ecb8cf228fa764ca410d0a2bba0adc0730cba197c0ad4ec780e6197432f803700722c8c59c815b81b6056c0a14e5796be166c5b54dbb9b762be2382c057177e2eec38281871cad3a66229844f1d313b1610b8b889d87036c4564ec18cb63afe2bc85f49c47029c0558e229d7b3af475f8b1302922c5a75fc14f02962cba75ecb3116b2053458c4ebb8cbe0ccc1c54eb985423ade32d8eb58bf617c2759c2ef03c13ac61628e8e9d0f3a1c59f817716813a8608280d701a62cba2edc0590d721bac05185db03ed38b632f8e2c9d0b3a847428b1e9d5f197432d8bbd1bb62eea756c65d0cb61094592842b1d5700dc03f4ea9836215ac0fb4ea78f561ba2752c0c1017a2bca751c20904222bf2750c25504a22e2a74bc20916e53a4e3d586a29c73197432d8b0b1bb62c223a4c00900ce3a4c32e8b450e9205e40c38e9716e9019e32f865b00ce01ac0368b5d173e064471c474980122d147458057013e3a6c140865f0e913a7e2cd8bac9d3b051c0cf4e9b8cba196c22884551d332eb46ed8baa9d2f36dc5d84e9580ae028c714810c9d27030457f4e8b81a2035c7454e918cba1284255853117613a3e16f8df9067d3a363da871a9d1722b45ae4b258cba196c03b8ddb084a10ec5924e898186030457d4e8782f205fc5ac4e85849e2c6a741cbad0ad62fa2740c7b10d5539fe7198b1c9cfb197432d8b5d16d615ac6ed8b68959319e45644e7b8aae38de3078e370ef539e63388aca9cef032473ac049011939ce0bb814b014601fc738c6b30f5e1aa2737c45108aa2fa234ac6951cdb1adc0514e6b8f561cea719c0710cba196c7194e69874a399625583ea9c732fd414c8bd3805a092a5bdc15716f11b0632e865b08a21154348cbcb1bb62f22113cddb17d5002600482250d820a7404f865f044e2c7c71d86908d2f015c34b470581a2035c4568b5e8d232ed405e806905020a7432f8b77071e05d40ca8191168e2efc71c8b5e844f027c0048227044a0a7433286630cbe01b414387051cca0e2c1c782fd02ea06540c8816f1cd209445e9845716f602f4128869116822cfc1cd8e6a97a72e145b78bd31cd7052c3f6469180ae0a1c03680a30d6e1a5436381050d22035c5b7469180ae197432d81050216004406b84ab0d222da46ed8b6a9cd32c6458a8b29162e030c02b8e6788ae3982732c29d1c7d1a6e34d80a28e0b027c004829d0cbe2c8471d87049cc719746db4e6181ae1a5a72ac6c70209393602b81048fe301dc05a4705850e01b414e865f16f20e3c05d8175032a06445a48bcd1c722d82113c2250d820a7402e86650cc6197c32e865b061a38fc1c981ff015605d40ca8191006206ac0d9816f0852089c3828b7916c22c845c68bb5179a2f2c0a584e704a61fc2382c0571ca61c147268691049e094458d4e4d85022e0c5938b6b17de030c71cc14b08ae38e2382c6650cc605bc32e8b1f17162d7c5bb8bbd177e09540a584e70fe1089e05586c11c9a2d1a004c29d00ba00240d9822700120a7404f865f1caa05d40ca8191031a0e2c17e87049cbb38a405146978d2e028a728c7ab0d8d2f4e5c2839b17a52dee1408b4b16f62d8c02b80d7018604147288e298d8e1eac35b470580e239240d9805d04021c142bf86250c36130c729865f0cba397402b8e6115f62be45848b0516022c341cd84550956268c50481251c51398602b82810182086c5b18e5101ae1a5e34b86b88e0b394c5bc8b61176a2d245e6828700ae035c22b81050d8e1a5435b80a3017e2c0a34dc6bb05621a6c3824e5f96c6086c57c4e5d9696086c57b4e5b9cb22dbc0c38b3e9cb305fc0c18b549ca701ac0368b5e80130a7432f8009071d2e5e3d786c2801300243328661053a01c4724826f00ba027c0538175032a06440c68b9700da0a1c72c81ff061a394a72ccb8d16862d6c5b98b9b0186115c71c8b3380e2051c0a4808d008e2cca71cc0571c71395e255810c9ca32d2c5e9805708ae028a5cbc18d032206540ba865f176a2d7c5a38bbf16ee0a0403580d700ae115c061874981461adc34a86c70e920e2a45bc29d00ba089e18681fe80131994330829d00e23924137809f0cba196c00e802d006222b472a80a702ea06540c68091011a10a42158147172e00b445681ab0cca198414e8e4904de01b41438e5100ae002445b8b61179a2f2c06b845709ce166c20a822702551b563cd86d4916f085c1278b0b0d230a1c036865d0cb611442cd88b7045e1bd434886b50146030c5ac84e7170900265c68b5b16e62e6c5cc80d70186002272ac29d1c4d394e7298b0304322f0a729c217042a2c12728c6650cc20a74724826f0cbe39341c9830d16962d2410a8b429c9b00b445680310cba196c0ca842916922d0c59f8b5316aa093c2cd84e7116d2e5e7268b46972b2e5457e83fb172d39365bb8bb516be2efc5de80c3050201ac06b800988ae139c0044e498cbe196c0dd824a97ab15a41f5409f813e39247268bd5173a08645874e4f839e2aba726c65f061a0e2a724c09f173a2ecc1068b0e9c6b0a641c746978d2e1b240824e2d85fa) (ReplayFast.packedGroup 6 0x2ed403a81629de7196c0d88ef306fa0e0419d86771d862dc2779c65b0e521cb43d587770dd21aec0fb80a30ad2115c71082950be93bbe7778b70965f06d45974ef188522e62777c33b17813bb60da82728e7f1cbc39f4ee384f2031c12e8b9f050e2ecc766c5fd05790976038865b0cbe09741234ec98cb63a6c5d98ec3852a2bba738ce7101453ac635a80a29d0f02fc05c8b751d9a2c725c8c0d316892db65da833b17892d8e03a8a0e965f196c32f807504b2092245bc1b3116d24d602a80b9126924de05f80b916f22dcc73a8b18926b01f4032891f9d261ab2465c0d702091bc619d822c866301b411642258662232c38d81ad044a24d437880730cca189c30d86610cb6062c5fa815700423b8c18d8a0f04e6032c14882bd0402163433c8b2e91970cc40d680731196062c5fa8157005a397a465c2250de319e448f4331844a19e4198414180e61994331865d0cbe0a4415b80a7018e0504309cbf501b605ca198c33116da1c6c313861b123e184c18a8b911c3a086c5c64613844a2d8c38d4331844a06b4039871b0cca184c32e86270cb6197c378893503c2232c48f818b0282055417a8331165d24d6313861b005a06cc456831a919719e411246f180e61994331865d0cbe006c0268049028605140c58172844b06b4039871b0cca184c32e86270cb6197c49a818b02820554112893705ea0cc47644225835a24d40c58bf5005a055c32d865f13ba2db4039871b0c4e186c16e8e871196397c378822506291bc616286650c4e186c330831d1d620b7c1b7870d06361e840f68a0f0de209cc152821c9d0f062c5fa801b005a055c313861b049a3b3c0f08e85171a3874065831b05220ada5b6c1ad00e61994309865d0c4e196c32f81c516da24d40c5814117ea055c0aa802d05f2397c49b81c911952db633c81c5035a01cc33286130cba189c32d865f123e062c0a08bf502ae055401682f916da072472f888b919619fc4454e5f8cca198432d865f04ee09d46dfc28f04952db632d899b933624da48fc9350e3606b448f8b638666196c597c67f147d283e32d865f1dd924d638d81ad123e0ccc32d8ec8923f189c30d81171d860c5238ec7b30e39200602a80bf02f2067c0828e510dc506b648f8b61035a2cbc400810f1cbd200657c871b035a2cbc48f880116b22d8432d821b04222d8c5ae8113061a2cfc5b28935072a283a400cb6105fa128459f8e8700ae042c36187af0d3e2be410d821704222d8c5ad8b5d02260cbc02681b316da079c4008565007a2d9a48fc91f0cbe36fc149838f1dbb029c4104dbf835a2cbc38d86270c36044c18a491f923e2db430d865b0cbe189470e829316b20e3c0ca8b3f16de12f46df491f819e247c76e46b18df61ddc3584ebd96b63a860638e4984ca0ada49ac05d16da12842548b69123315fc1fa42b1820a004411741ad8e360bf40738919035a045459f8af916da015c01c82b116ca3b740c28ea10d861ebc34f880116c2032c48fc2911043181c15e4801818201941fe83ff16d22d9c381c57f1b710ac61868e1d1dd506b674382b116c2199433180e702da246438d83330e063af473a8b5b018e01c417e81ad16ca3b741488b3f1c920adc02b8ea116be394c12686c9050a06bc3cd8800835b0ac45b086650cc6039c0b689190e360ccc3818ebd1cea2d6c06382fd061a0a4c5ae8b3f056e01640d68ea1049a09743648b5f1ca61e6c14188018df208ba381c65b10621a1442942b18cca198c073816d16b21c6c48c832f063a196c32f82b1100220c441083951d622d94104830d16b90ac60738ebd16b2030c38d8919065e0bf432d8b3f1d0e2be402b8ea1042e08443618b5b16ba1ebc024830d03661c0c5b281e104fe0e5412682b10cf6290248cc0e70e361994331865b16c62464193832b123e24d40b68a3f106213840748a029ceb01c406382651ce924d65b186270c362be418a821b1c3a2d8248fc6130c36196c32c8a3e9233039c31386650c260bd432d8919126a19e449b49198cba196c48f89370c26186c32c84df123214a428f8b6e9ddb06ec14b824a9dd72d741088b608d331bec00b87770d313b9e14881fe9daf39440834ecb8e1a3a3e3d086f09b7f129c2998ab08e371c6c76a8ede97a32d5c577c5ff0be1260e1488e1691ef085c5ad47cd8cca198c05980a703163bac15b471b8cb6197c38d8dbf0cfe26b238dc65b0e36258438d865b0cbe0b1c4c18ed7038a0e2c3e6831d15de3a3c47b4aef8f9a196c19a8eca8f9b2d9432d87cd0cca184c32e86270cbe2f445778ee705e908960c68e1d0cca184c3138ec3115a055c17a802d003608940f04eeb84ca05ca774c74917413b5e38d86650c26189c76b82f90cba196c32f838b0f9a2d94773c0ef01ee050a76bc9830e36196c32f8aef071623dc5e88b93066e073c518858f0cf628f2577c65b0642266e33e892693071c6c32d8a408e37196c32f838b13062f444cd82c7067e1c6c3da87070d0a2bbc19a867f126e0b7c0e78ae30b1e3b5a577c65b0cfe2bba76cc68b15b5266e32d8ed89307197c1c586130cba186c32d831d065a0c8c4cc899b1306196426f897d0a52147c5ef4ee58d76028a771ce1d04491d663d987589dc30b141704edb858a0cfa76ac65b0cbe3b6c76a8dbe9dbf196c32f8ede90f7196c32f887b11960dd44454edf9db6))) (q (q (ReplayFast.packedGroup 6 0x2fc74480b91cca2de278ac18b1e3a3c540c88f1d1e42051c59d83770f9a0484112818b02ea015405186b30d6e1ae459887af0f561e6c78c86df0d8e1cac128822902162de45e281a10a3a0e0a790c28504f62f1278ec147032205d405980550cb63c747328b3101460a141438aef17c12cc61bb87cd031605d402a86b30d6e1ebc3d586df0d8e04140698b3103e23c7e34581a096632c640ad8b309ccb0484112818b0166196c05f8b191c6639945c14f1d828e062c78c824d02813c6605c8b3b06ee1f340c88175015e015403e86ad0d561eac3d886c70d6a042c05184a109560a141438bd917c2160c1fa4b3b96c60ddc3e6818b032606440ba80a7016602ac02a865d0cbe2f7c5c28bbf017e01b41428f1901461acc35b87af0f561aa436f86c703e204141ca80d10006034c5e6814316760adc0a3815b049a01f45944f1996c6064c5df806d016602ac32e865b0cbe3c645f78ddb08522fac01783a908aa050c5f28bf7028e00f41fd8e330be22ca42ff893504a22f3278cc0b30cb611342288beb17ee1cde2c185f486ef0ddc0c982fd03de2ec45b18bbf0242089405980af0156197432d81ff006210242148bf70b362fba1bbc1ef031606440ba80b30156015432e865b0cbe1cdc7438ba716ea3a647898f01173e3b3c125824d005a00c40da814308522e240a38bad00de0ddc3d886ab00fa2c7412e821717410dde35a86e101460ddc0cf4f0183de3a643e68191174e3a1c090822502ea02cc02a865b00da0a1405186b70f561cec7808bad0b362ecc2fa85691cd215dc5d54f13806e00e458e815b16693c060f78e990f9a02ac02a865d0cb6376c2148bab073e0ea425583e507f62ea274cc65d0cb63a6239bc73717a3115c2048e208e6f2d8c3e6819117a21cdc39d873d0f5e1eac3cd86a90d6e1b247898bb71e020a1c2048be09e272f4439d87ab0d6e2d8c0c5817500aa3c645bb80bf1e2601bc20480a31e370a345e04f1997a21cec3d586b7024208940c581750166015432d806d050a028c05f8e8916f23c4c732c59b1cc93c5e5b18e1717152f465e88f1297ab02cc05780ab0cba196c5ed8ddb08522f64018839f09562f541034f1396c60bf43e6818b032606440ba80b3015e02ac02a865d0c36196c32f862503fe08140168031028610a40a38b8317b62ef405f806d050a028c35987af0dbe15fc0cf8be909860de41b884ab13852f465b182fd0f9a048411280b3015e01545e8859b040a15a42bf8e691775385e05980af1c2d2f4617e8bd10f99387e17e80b3015e387a5e8c0b3015e015410285691cd210242bf8bec8f9b07bc09082250316064c0c8817500aa2d145a08b4d16aa2d8c05f8f05168e01b414280a30d6e1eac39d87cd05fa3c4c5a9859b17a13c4e05980af0156015432e865b1bb610a45a88031073e0ea41038b4f0ad23c1e1fd83e69d8315a410047cd83262d547828191169a07bc5a28b63168e0a140c58b41017e05d402a806d01461ae43cd872b0f9a2d241ca83810cee2f462048b568f9b064c5aa8f0503222d340f78b4516c62d1c142818b168202fc0ba805500da028c35d87770f3a02cc057865b0f9a2d0c0d982010ad22f4405380b30cee17842fb82bc8f9b07bc5a28b63168e048411280a7016602ac332865d0cc2196c32f81c508122d5c2cd8b53084a10a415b802f04ea022c0a1440981663b020f7c121044a062c0c9819102ea02cc05580550cba189c30d865b0cbe07b418d81ef1e262d045a68b55017e0a247828f171e0e1f340518b150d661ad435b80370f5e1ec43d586a90d1e1ba41068b43165e2d1c0d8840903ee050c2b481470bea01f45ab82290cee254278bcf1304222d22789c18b1e123c4c78ac0bf1d122de2789cf0903de0644313861b03da0c6c09082250316064c0ba80b300aa08441068bc5179a2de40b18efb0f361b243728f0b128a07c2788c4571c413c3e2fe8b86928b197432f898506ea2512786cb831bb62e02785c6e50d9205d405580550cba197c082810b01a214640a1814703413c0e5bb8b2f16e5392605380b3017e02e45b98e49163139965778b8683e305d405580550cba197c082819f01a23c0a0f7c121044a062c0c9819102ea02cc05580550cba196c0f7830316fa2f7c108820d03e207cc05f8bc517262cbc5db806d0c0e17c45f084570b36028c5ed86b71bb610a43d58bd9073e1cec7324f09814e02cc41041ef832207bc1088efe83df1f3458a803703262d547828191169a0a240c58b41017e05d402a80b31e0e028c35a87b10d1e1acc3d786a90242089405380ab0cba197c0f784090286051c03e824d056d10260c58b410156197432d802f01a2036c2148017165a2d4c204814f00fd1f360ad820d16861f3473a4f0780da01a45a3825d16293c1632e865b089e114c5a98ddb16a13c0e0a381429e0306440c58b7d017e064c5ef817500aa197432d8f011672034c08384ab17b2376c5ed806f089e028a780c19103162df405f819317be05d405580550cba197c0ad80db1646050c03481470146113c2298ead17b53bfe5e2830316911f363e68b429df70a0c0d8806d0cb61ae437580a303ee15a42eb85f51df53bf605b80b9162e099430382be9df738845fb4ef981ae05fc036833b06063bde09488cb1deb39443694b8d9daa26b237dc7770df5058e32d865f171a) (ReplayFast.packedGroup 6 0x2cc02a865b11962004364814b0f362c7435c825d01462e7c1438aef17651a8e11581f106022e8475c8748860338b40ca80bf03de05d4059805504221f34112820d16c22d6c5978b5f1df61e6c37286c3033d08ae18086a3042207c411587cd03de02cc05382bb16c108ae3518301041a08440f8819903de199433187cd16c22d6c132816f04551f3606b88010d87051c11546a3860206640f7819703e205d4059805516ba2e9c06b88cb0d8620043638b1d028e05243d58b350e52388c3e68b9f050a0dde19d837c860306640f781970c4e186c18d81f1017e05d4059805506ee2d745d3806b01ae0c045d286c3163a2cc40a38149166a388c12687cd173e0a1419d8b391cea2e24089803b035e2ebc11686f70dea1eac3d886a30d8e1b840328107099a068a59cc1ef16ba2e9c5cf833b050a093459a8ba500d605d402a86650cc2197c5d0826f1dbe26cc177833716722ecc74d85cd0d352ce6059865b0bea16342f847cd84ba09843e64b318d862c740f78b5d02ea02cc05580550cb6197c153833b173e092c12e81b50f9b3b145d046c383de2d7403581f1017e05d405980ab00aa196c32f814b033e0a9c372833b0f362e7c3578247049a00dc03e42a781ae01ac598812883e3197c0f882fd07160a9c1bbc30306ee175c0f78b6501ae06640cb80bf02ea015432e8b3900ca1a7c3d786c30f992ce605380ab006a00dc01e8b2317222f5a2ebc19903de065c32e85d717ae0fec1ff8bd917ba12c429445d783de2d9406b806b0332065c05f8175014e01542eb81070d861ebc3548b3908ba10ac2228eab16452ce605380ab0292052c59c8b23008e2e46222808e8baf19742eb43778cca198c0cc81ef02de197c17e838b06062d9406b819702ea029c02a865d0a52128408386c30f5e1a7c1bb8b9517ba12c45ec83fb17212e5605383ff172311742228bd686ef1994331819903de05bc0a3865f05fa0e2c1818b65032e145c05f805500ca00ec10883771dfd2cc632e86d30f561b1c3e6c1070baf128429442a78cbe07c417e838b017e06640f7817500aa19943318b5d174e01ac06b830106e20de45d282a7028e05b409480f902261b4c36889bf175e1eac3d886c70dc2041c26381a0854f07bc5ae80a70156197c411814902962cd458e80470226023c5d7844517520ffc4dc41f1817e07bc0ba80a7016601540f8822b16ba01ac46586c30d921ebc3cd86a90d72175c05182a7171200ec10b8ba1056e3b8c1268b9116390a9e0f78b5d00d602fc05380b3054e2e8473a82b7163a093401b8b908baf3a645d88195174e0e547648ba0845707bc05380b3042208ac4108b60845705d410880bf00aa01ac46586c90f361ae437585d7041a08aa2ebc05502ea232c364879b0d861ebc35487cd1662175a59dc5690be9175e05f80a70166015410682b7057a09345ca85d7051617f459d4b9580d602cc055865b0cbe06ac002824b163e2e460a5807c8baf1ae4035817501461bac059865d0cb6197c0fb85690bea2cec2eb85db15962774092885496772f045978b9c966301540ba88cb0d921e6c37c86eb0d7201ac05f80a70166196c0d88283014607dc2b482b70bea0934117822d1df6175c19d819517c11f3605f8175014e02cc02a837300d6232c364879b0d721bac37c8211041a08ac12e82b7057a3a841268b8b03620a0c2fe822f014607dc2eb8b9c845705d4059865b02c606c414180a303ee1b042b485f5179d07c60cc81ef0cca198c0b781f106e601ac3328663033207bc0b7805502ea0dcc465820d04221b1c3d586d301ae051c059822b025604a4273837702c62f34111819516d90dde059825d1d422e6c5c581951df22e4a1b9c1ef016608441068376845707bc0ba80550cba196c115879b0d92232c0858b6b0942376c2948b6909562dba115c6650cc606640f7816f028e02fc0ba80b300aa1a941b98211041a0ddc11580d71ded0dde75e8b6086e71994331819903de05bc719803b01662e6410883728457199433181ef02de05b4059805500ca0844106822b17320dce7508bca8457011c05980ab0cba196c32f8ddb084a10a421e8b95011600c475082471d6608ac5b641f18cca198c0cc81ef02de051c05f817500aa2d7403580d711961b24363879b0f561ae43698129025607c47198bac83e301ac0ba86270c36139c5d8819506362e9c76a8373081a028a0f7c175016602ac32e86270c36196c32f81910326062c0f787cd06ee07c418d8e87174e2ec45ba8f131e022e7c767824b049a00b401881430852051c5d6806f16620e544a28ba11e1609743cd8b1d0d5e01f2598cf131d0e067c40086e517221e6c59a86af02b601f458e41f196c62cec5988bd103e12cc6036806900de2c7c2c1ce33177907c65b183770f9a062c0c8817500aa160c5db8b77017e2cc405186b703e21eac0018e5496632d8c059865b051a09fc5e08aef176907c63e6818b16c62ddc05f8191176e0ddc0ba80a7016602ac02a865d0cbe1acc35b87af0f561aa436f86c7020a07c4068839502862ed40a382b71662093403e45839cca0ddc3e6819102ea01542c180031d8e04141428e5c8b07399459d83770f9a06440ba80b3015e02ac02a865d0cb6197c78a8143005a00bc0688429020a1b243cd86b90e7a028c142828704022f6c5f085690b0639a45ec4e658316)) (q (ReplayFast.packedGroup 6 0x2e041cf83a907ce0fec5bf47498156015432e865b17de376c2148beb073e0ea44ec47298cba196c3d9845708aa063c11345d396c6394c32e865b16622d945f08bb717be2d3406b85cf0b36139c33f8aca8b9f05d459c80a30d6e1eac39d865d0cb62f6c5ea8ddb05fa2f642558e94832f1edc157819700ce196c05985f1001219943db82ab16c62d3c0f786610cbe174c2e78b7117822d4413781b300ce2d8c0f78eef16e205d405980af00aa07fc17e837d16ae1efc39445cf80ce02cc05780ab0cba196c10b85cf03fe3c5c76f80310366166c77845cf83de019c5b18e5302ea01542e780a30d721e6c39586b30f5e1b7c32e865b05fa0e041be85cd035a286c092819e8ba707bc0338b631ca605d402a8b6517c21d242e7c65b0b9e174c52047b780ce196c05981970be200245b181ef0cba197c3db82a9148a28744d78a3d04522d7c5db8127024a0dec4008b468f6f019c5b1865b0166065c2f88009169e19940cc81ef02ea0154331866110f60e543db8b6500f2052c0b782730fe921ee729865b0cbe1a6c52289af147a17647778be08f6f0e545f087b708a2115476847b7872a07bc5b2806716c6394c0ba80550e93028c10b86b717261eac70b8b4d0d8e0bf4465419783de019c5b18e5302ea02cc05780550cca19842fb8b6b00122d3c0cb824d04de09cc0d98e33040207fc2bf82fd0bae028c34d86b7072a1eac5b287491699175e7378bed089a2fc20cbc5f7033207bc0338b631ca605d402a86650cc6085c0cb87b700f200dc0b78b1b04a221ec5b28b4d0bae052c49a487b8cbe0e545a8887b0d3622442ec8b7096371994331819903de01e40b7806716c605d402a8b5f176e2d1c0a5839501ae0a9c400837b10691ede0cc806716c607bc0ba80a700aa065c3db8b4317262d6c58d8b3317160cec15347b780ce02cc05786270c3606cc10081ff0b121edc18a4b958d66028a5c8ce3317b52dae204806696a30e5419d8876969f3c8413f8bb6969703042ff8b78967715dc5e44b398cba196c227845317b6376c5ec4b35966a0a2c1468ba6966b2ecc1448be0965b38cc5954227844e2fba4eccf0717c9275e2738bca92b3181c23047cd80d62ea458e803d029601fa3dec56b1e0d08ae33b833b07320dfa0f8c59b1391019e03380b30156196c32f8b4503e22d1c12581b5041a2d0a0f8c067168a08ac0f88b5686e703042ff8b4883e308440f88b488457019c5a2828306e62d5478281ef167e197432d822b16a61be627385db8b3639e2115c22b03de2cfc03581750156015432e865b1bb610a45a8839f075215ac5a7803d07f60f9c39c873b0f621eac34786b7002e028c06a80bf04262cb45a0810f16950dce03381ef0c4e186c32d865f032a0c6c5a68b3f168a08441068b4916862cbc5a3833b03e22d5c1b981f312a217544a6437380ce2d141088b4903e207bc59f8195169a08345a18b2f168e0cec115806b0512063c5a080bf02ea015432f86f906e6176c4ed46f996ae1974311861b0cb6197c11889d70dea161c3d88ddb0d6a2d4c22880a28bb7019c5a28211169207c45ab81ef167e06545a6820d16862cbc5a3833b0cbe0dcc2e6860713b10dce32e86230c36196c5ab85870b36376c5a9422b816602ac32d865f035606c41258b4680cf189c30d806704560dcc37c836f0636176a3d9c65d0cb6114422a8f0c8dd3093412345db86060a240f7817500aa084410685db0d862d845ad8b2f1dfa1ef47798b5e8bb708341088303051205d405980550cb6197c03587b316f2392478181b1067625441be87290e561eac3cd86e90bb607dc59d8b868f670c0c0c787cd0602259c28d895a8df308ac37c82110f6525162cd8bb68df302cc0338b310df208ac71f81ef16b201ac0ba80a701660154108820d16f23c0c4a2838c86e7019c0f780b306e62cc44ac8b651c7e2d62598c18f032a2df24acc06b06e608ac0338175014e02cc02a865f0df2084410687b31c7e0e2c5bc8f03128b0bf415e8e490506399c78747b39e122f123d2c7b30f4a183a37ccbdf1c7e2e121b9c22b00ce07bc313861b06de0c6c1b986c30df21f3605380b3042220845e646f980d60c0c1448175014e02cc02a818f11961b243cd86f9042208345bc8f03056e06c419d824d04591efe3d587498d8e232a361cb6f031e2d621b9ced506062514144865f0e920dcc1ba86c286e70dcc28c898e86e71efc28b81ef02ea0154331865d0c36198432d862512fe130c6ed8b6b089e102c4b887cd01463a5435b80110f561ba40fb83730ad236e422547cd8cb619746ed81ef014e02cc06080b916c22c5c12e8e5708c217fc5b8474986de07bc28b8197128a1d241ba8125034e20623a4c65f12a21b0e28d89468457019c0f780b301561974313861b0cb6197c3128b5d16ea38fc0c7831b174e2ec411586a309ce2eb46ed84291756130c01884ab04962e7c19d894306f2270a351c65d0cbe25141b88379139508ae0338b75031e2ec40598e3f174e189c30d831b03de2d74055865d0cb6197c1158b9f049600c42148bad09ce0c0632e865f12b228841bd89a48457019c5ba818f176202cc71f8ba703de2d7432e861b0cb6197c312833b13662694273851f175a38ac4d14067845638b403341f18166196c57740678d4607c41158301032a2ec474c8e8b00ce07bc5ae80bf02ea) (ReplayFast.packedGroup 6 0x1ecc2738bf11e22060c035806700aa08ac5de828703e22f6c2ff80a30d721e6c39581968bff02fc06085ff170507c65de865f067619dc3e287c3016a033c0f8422b89ce2ab20cbc0670cbe065c14381830cbe0cec33b822b0f8a1f0c1bf8b83016a032c1cb8bca955b196c32f807515592bbe1818b1a955b283c1258bad036a08345cc416d80ee197432d8429004a05b42f847b38f663adc14a829f179a08445d847b39d6e0a7c14a8279015a139c0c1806b0cba196c3d98ddb084a38cc21a8429073e275c2fd865b0bda15a45318aa9975608445e44a6380aa114c34a89c093af030405c8b209383015439d83e707f62ea41088bc693072ed449ac211173d1ece14f82950ee72f2c369c21117590e0632e865b070117fe70e8bca870301dc214802502d9027632d865f00ea092c011809c83e32f2c5de86650cc2197c06680c917062c9c13981ef84a22d420b6c65d0cb601dc0b68424813b1994330865b0cbe01d4123824b016a06d404e41af804a02d20cbc38f17b505b622c80b4813b032413b409b8cb60a6c75a40678cb602cc0f78197018202e40338b61162e38cc57787b280cf065c05c80c100ce02cc32e865b0cbe05b40c6818f01362c940d782a7013a0e045ef8bef17ee0cec0f84381813a06bc0cb80b901362c940b6818d0cba196c32f83811392272c2ff8677126917fe0d7865f0cba0e044e585ff138214744e245ff82ea07bc0338b631ca606bc0b6818d013a02cc0cb80c101360a9c59c86d30f561b1c5ab80d700aa1284083438182da0634033819701822d8c7848b6c813b019c04d8b63015e2eec48c80b300ce065c060809b054e2d8c5e0816d031a2edc0c78bbf0cee2d1c06b81af013a05d402a84a10a4a3b5c3b942a78cb617c42e785ff179106be04d8197018202e459281af1e122f2a0d7c16d09ce065c0c780c11e122f3204dc16d031e06340cb80b900ce2d8c32e861b0cb6197c31283e109860a9c04d858313060cec4e489c1139626ec2cd8677035e0e045aa49bb97ee12ac5ab49838c4a186c1f084c30cba196c5ef8b4d17c22c8c2558e33126a2aa22c1c6250c360f84261865d176e2d1c5df8bc1095619dc556409b854e18940b6818f0c360f84261818d032e02e4060806716c60dcc2c1893706760e040d784e701362f321c0cb2d07021ede7198b288703197c1c041af97e22fbc33b87b68137019c5b18197017205b40c78373031a24dc19d858301ae0a9c04d81ef1ca602cc1d284e717ee2ca42cd81af1d422e6a49bcbdf1646139c5c84583963638cc58a4373977e2c7c2738582854f18940b6818f0c360f84261818d032e03040338b630166197432d865f0be20dcc15385ff16da2f3434cc4ab13810a9e0cb80c10cb602cc2f8816d031e02e42ff8b21179a38cc4eb416d832e02e405f806716c6197432d8b77163238cc5c18b4b170e166c0b6836f054e139c132c06314c505b60cb80bf01722c647198b8300ce2d8c5bb8b4b170e166c32e865b0cbe2df40b6833b074627245bf8407088a26ea0b6c197017e02e458c8e331706019c5b18b7716962e1c2cd80c116f2026c0f78e53015e199433186270c362df419d8b4101ae06bc49b8b7302da06cc132804913063acc18a41af80aa00ec0d7869904612d2e0cb80bf0166196c5a585f08bb7176c5ed4b3996ae2ce45f04b598d16288259cc0d7067604ba599c00700c92cc65a68b53081f103c20b46bd8d7a028a2e9c33b0cb6197c2e94b1b96aa139c5a94a1b8cba196c5ec8bdf1bb6139c5ed49d99d5e139c5df49358b362f6a47bc4ab020d21ee21584248feb015408341979e12065a3dfc0a701660ada3dbc6250a2e186c1f084c30cba197c4e589c309ce12ac5a947b380ce2d8c0f78749844a1cde72b8b70882f166c20b4729850a3c6a37cc6b70f561cec1cf803100aa0fec76083e68d871284204c0d7020d0a9e5988bdf031a2e120cbc067032e0a9c5e2840900110a9e0338197054e1b042048bce854f019c5b18197176a07bc5b0833b0166197432d865f054e2f246ed8bcb0b9e2f3c2e9c59b0ce627722e7c65b0e6d103e142833b00260054097840f04610a9e0f7806716c6394c0cb8bb5050a05d402a80a30d721e6c39586b70f561b1c0f7819716c2019c5b18bb5067605d405980af01560154332866108122f3c2e78b790ba62f345a480d7020a0a9c17e81470292052c59b8b211c2e09bc71145d396c62ed4142833b0cba196c32f867713960e0c27382fd179610a401881fe8b9f0f8430d865f0c4a063c5a484c3179a0e0625586771385065e0338409032e07bc0338b631ca6015432e865b00122d3c1c08b3116ca2f845db8bdf169a035c37c85ce8703174c0338b6300122d3c0cb81ef1ca605d402a865b0cbe1ecc36180a307021adc5ac8b770f560cec4d989ad0e76166c3a446c388a21ca21c0c18f032e019c0048b63169e174c3d981ef1ca605d402a80a30d721e6c39583810cee1b0c5df833b06fa0bf470b821717350e060f7806716c6394c0048b4f02ea015405186b90f361cac2e9838105fa0dfc3db82171e2d1ede0f780670676385c47b47b383de019c5b18e5302ea01545c38eef031e2fdc71080a30d721e6c395837d042e387a2e9c05503de019c0cb800916c62d3c1cb85d28e931ca405580550cba196c33b85d50e92063c5c18ddb0852)))) (q (q (ReplayFast.packedGroup 6 0xe4e25085308077049c01d438389423a5204dc44d01350ab613f8289174108c614d809c824f1974033852c8137026c5de41238cb63b0a01dc65d0cb61ecc01d81231bb62fac09382ad04ba2f7c72c8bf7050e1154035806700aa197c05186b70f561b1c1188bb1053a0e4c17e88cb16a90976156806b03020972156c0b90f6d09765fb82870cb619746ed8beb08aa01dc02a80a30d661ebc354825d179a38cc1b78b2884bb196c32e8ddb07062fdc5f58455050e015405186b30f5e1a7c35b87ab0e760ab45fb8beb08aa01545d8856b16660f9a093c03b02462efc03b8a0f1762097409343838cb619746ed8beb07f636d45f2425d80ce0a3c0d741238f6600ec5fb8bef024602fc06080b9170a2f345948e1d17be065c5df859b067609721bfc6071b79097632d865f00c626da0cbc28f04b9048e3d9803b17ee2fbc228806b0242019c02a865f02462f7c0cb8bbf050e0dfc5d8829d07260bf472d8e6116350dfe01d8231824e08ae0338718832f019c32f8e3482471ecc01d8bf702462d8c2e98bbe82471ecc01d8bf708a201ac0c08055051a028c35a87b10dea2ec40918bbf0b360cec0d88230824700ec5d887b317ee1144035818100aa0a340518123024f08445e6412380ea1ad43d8868f0d661ebc354803b00d6015432d865f051e0974123824b165209340d5803703ea01f42038123002d00ee3d98067024e00ec0cb822b06fe02e449b829d035e00221bfc03b0f66049c0cb822b03e20a1c03b8f11030601ac02a865d0cb6028c35987af0d520dfc0048bc506de24da1bfc127032e0ab60338291035d08ae0c1806b067608ac14886f900ee197432d822b08520ea41cf803105220a141118ddb1e22015433286610cbe028c1e386b70d721aec33b87ab0f361ddc39d872b0f3a0e0c1bf8e3304e621f434a85e1084e0ab45e4469585fa01742b48202884f01542f083e7055a0fec5e3422b80ba01dc033822b070302dc05a422b850a088c32d865d1bb63c4403380550cca198432f80a30d721e6c395822b078e19dc1bf8e331b6a0e0413989df10fa0ab45e389b907f62f221e3cf11050a015405186b30f5e1aa45e780770cba196c596836f84a221ec0fa41978076049c3d983c7032e0dbc05c893705261be21b7c7b3024e00ec1e3819703e201dc32e865b08520ea41cf82791bb63c440c1806b00aa028c35b87ab0e760dbc1498aa914c615ac774436f8f6607c402a8a1b174e1ef45eb419780ee197432d842907520e7c13c861b1bb6188c2c382231e22060c03580550cbe0dbc19d82a3032e028c05c8b25165a19dc4ed856b1cfd065e13c861b0c46161c0c1865b0cbe065c33b89db13ba172c30389de832f1ae43cd872b0d6e1eac39d861b0c46161c788805517662fb45f3819707f6147c1f243c7824e019c1e381af0df10f1e01d87b3078e07c4143865b0cba049c6ed80771e22060c035806700aa028c35986b70f5e1eac3548427155238cc6da8425085210ac012839f016a2704066856b0f9a2dd2213c22b024d06be03b865d0cb606ba1e3c7b30c36196c32e81271bb6188c2c3803b00ce197c19d83c70cee276c4ee85cb0702277a1e3c4270457196c32e807700ce06be06781af0851065e32f89db03e60e0a01dc0670cbe00ec0cb8b631c862eda0cbc03b032e08ac14c828f174e0e5e1088bc48457065c09380770cba196c32f822a83e3027c5f041978076196c32e81271bb61ecc788818300d601545e08b9f176e0a2c0f883970d2a065a0f8c03b176e0a4c4c141978d8e019c32f839305fa1c145a3403b824e01dc3d98f11030601ac02a86650cba198432d803b04f21094214842b0062007c1cf83a9032e2d8c14889d917722ed401e83fb01820dcc05180790d6609cc3d786a90e6602041e38e850aa607920cbc12700ee197432d803b085200c413c865f032e0a3c12481f10df338cc4eb41f1849a1ecc30d865b0cba049c6ed8f110306197c31284270cee38cc0f889d30a32130c4e141f180d6015405186b30f5e1aa432d80770cba1094215812501063ab458e8b210ad607c2213cbb304222f3a0cbc7b31782065c05c83728077049c03b87b31e22060c03580550cba196c1cb803b00ba2d8c4ec8729014636d45dc86f908510e5e03b80670cb6197c05b80b906e6092c01180b480771ecc1b78b350cb6197409380771e22060c03580550cbe028c35987af0d5200ec0cb822b849600c421441f5806e02020cbc6770f663c44035818306de2cd402a80a30d661ebc354861b0cb619740938ddb0c46161c03b865f13b22e7c2b589db024a0dcc01b887b00fd00ee03b806b0cba196c32f8bc1048e092c1268031036a109c5ce842b087600ec0408b2a824f139c0cb812717b60a741498772824f139c0938bbd032e09e43d98bf11e22060c0358055067619dc0fa82911796030405186b90f361cac1cb837e83eb1ecc2738bf10cee049c5de833b175a2bbc1b786270c36197c18d8950824f065c13c80ad0f66139c5f88f11030601ac02a8299141e0a3c5ed8bad179619dc06080a30d721e6c395812715de0e0a093c7b31e2201ac0c1819704f20154273828f1796030405186b50f621a3c0568a0f175a2fc414c8bdb0cee02c409381f10ad23a0c6dc8be3007a0fd41f884a1073e005c0fa8e95163507c605186bb0eee1e742fc85e0832f) (q (ReplayFast.packedGroup 6 0x56033865d0cb600ec00a80bf0182024c04d89d716f238cc2ff816d013e22d45da859b04c905b61508e3e813708ac049c015018202fc01d809302da026c3e68b7f1799026e01d80930136019c118829100ba2daa04dc09b02d908c60b6803b002a02e404980bf0cba196c1188a1b164607c45ef8e330bb505b600a80c1012602fc0b687cd178a2f3c12e8bcc82db019c01d80150172024c05f87c5155a05b402e8b6305221f745df416d802a02e457780bf0f8a024c3e18067007605b43ed805f16a2097633b8015007619740318a6482db1974311861b07c215ac2c387d7158e19dc5a84093802a0304033812301262f1404dc33b002a00ec32e865f00c626d200acb4b002a026c0b6809f001202741088e9a82db2aa404d41279796113c5e6409b802a2d2c01d865d0cb6197c04d816d1e220274093833b1392272c2ec8bf71b6e2e1c1ca89a4824f00540b68f11024e2f7a0b6c71902da08c44a2416d802a2d2c033825d053e0a9c0b6844d179509765a58bc5046300ec116c6270c36089e18d8524813700545a5809b1e22027406a845508a2049c0964163872a0c02096c65d0cb6089a06acbc100ea283c71e409d8d822f3a04dc0151696019c1188bb701363abc2278127177d026e229809b0e0a2efa049c231176900565a58163002a024c0048b9281272aa400ac163169600ec03580550cba196c34a809d16c62d3c05186b50f621b4437a8747081e0e0c12e80d503e22f646ed8bdb0fb2166c20b841500260054215812b045e051c12682511646032404940d5969e1a54035865d0cbe0cec3e0812f025a004406a80d7028e08b41268251049e2c94598840884bb0e0c207869500d601540b18b4b013a2d8c5a780a30d6a1ec43a386b30f5e1aa401d865d0cb609740f88b5f17b601dc719836f164509761c1840f0d2a01ac02a8163169602745b18b4f01461adc3d5873b0d6a1ec43a386f50da200ec033865d0cb6197c19d89c913961f04097812d0026004406a8147045a0934128824f08122df42ea83c704b9102659e8b2b173a013456243838d2a01ac02a8163169602745b18b4f01461adc3d586c707062eec204858380ba24621c1c09d16c62edc207869502c62d2c5a7803b00ce0e0c292c6a306010e0e5b1806b0cba0bf42c18b470a62035c1c1440f8e32027634a816300d601542078b3501461ad43d886d10dea271c04e894500762cd434a806b0cba196c32f833b139204bc008822d04a22c941088e9f176502760b18945138e1a540358055081e2cd405186bb0eee1e7435c879b0eea1adc3d586c7169600ec033893517662eac5cf86c300be2ec404e85250cee02a42508b8a958b032404649c782c6251401d840f0c36188c1f085870d2a01ac02a8b3501461ae43cd87750cba24d45d9812716722ec249ac21102c5103e34a8163169624d4790840e928b08445d3493582c62d2c5c889348d2b06040bb8a1b1289103e01d806b00aa197432f80a30d6a1ec436886f504222e9c19d87c1025e04b40088147045a0934128824f163a39dc5c44163969600ec033865d0cb6103c34a8bcf00122e840b18691116a2ed42cd8acb04262f0c75d8ac8916b0a6404e416380122e845e786650cba188c30d86610cb6197c1f0856b0b0e2b144e3820d02c6088c2cd8229179622d4719827282c72ed414c81628d2b2aa4207cb4b007601ac02a8bc503022cb45e7828d01461ad435b86b90d761ec43d5879b0eee1b4437a87470d8e1dd43ce8b7317921a4434a8b63081e2ed234ac05f178a2f3c14681810076019c5d08695179a2dfc2928677176a128404e80a9171711842fb85e10ad20fd25b9cb4b178a06040358055165a2f3c14680a30d6a1ec43a3803b00ce19745c58b63176a2dfc5b94b8b824e2e2a596c65b0f662d2c5e28181007601ac03380550cba197c1568ba101461adc3d586c704621a545b68b2d17991a4632e865b0d212e4e1088ee88d2b019c32e853109421a525c8c06704612e2e1f0861b0c46161c32e8bc517422f3c5e686770ad62b1a5c0cbcd09562d225bfcbc516fa2f3a5b5c1f1019e06bc5b580b48fbb19745e08bb70cee033c3ee80b496fb197432f833b0cee272a5b9c52d04b92dae3ec8bda8813128402a8409168d097601d806b17ee2efc12e8bef16bf0e9420b49458302060c5ef47d98cba196c03a89450fb12d465df8acd819e2b325a5c0cf12b12ce633b8525158e0f8c5324b3386762cb633a89ca964f1ec43a34acd80ea0a3c05a442580ee10923edc65d0c46186c32d865f17d62fb42c38677158e272c56587db0b960cec5668bbb051e196c32f8075048e2c5615a80b48a4b19dc2924aef973e065c58e4aad9646065c5db4aa98542019c7134a63814638a4083400781461acc35b87af0f561a7c39d8065000e0f9250dc65d13bb36dc5be49d9819e21ea4e0c65d1b8d26de18189378b36253243dc05d052202d23e6c65d1b6e2de23e2c65d1b6e2ddc0cb8b188f872f040cb8b2a8f7b0a7c0b645cf853e173a3dbc39513591ece14f8ebe8e67084459d4719853e3ada382c0770cba196c21483a900ce101409086650cc63abc5dc845507f62f04719816d1b6e2c7c0b7829516ee052c5da839510491be632e852c8d87019c02a865d168a1b0c298469580aa3bfc0858b48884f0a3c1258023080f033c05a43c787d6) (ReplayFast.packedGroup 6 0x8a404f89830b361b4a096c65f00ce0e3c01d40d5835e024e115803b802a019c32e865b0cbe00ec5b28073028a00bc0b6801500762d345b2865d0cbe01cc033814501a2008401680930812089403780d5174e2d8c5db81090b3607c414f812d024e061c0bc89dd17bd049e02a8127014504b622685cf17b1049e02a86b70f561b1c70840d581260e5c01dc09300ce00ec06a8b6302121ef42ed865b0cba376c03b801500ce197c096865b0cba01dc033865f013a005403380550cba2d8459f8e5316e2030422a80a30d6e1eac39d89c1073e0ea45b383fb07ca1284255853116dd0356049803b0cb6197403b80670cbe06bc04ec145005e10a201dc015044a00ec04e8b63070600ec04e8b63082a197432f807300ce051406d80d1005e024c2048729024e015406a8be916a62ef4036826501463c441538bee84cb017402a86b70f561b1c13240d5807602745b184150cba197c0398067028a036c068802f01261024394812700aa01bc06a80a30bae113c2288bf7054f14c46db84b10231035600a822516c60dbc02e80550d6e1eac36380d50b362eec132c10709420fba06ac6b70f561b1c02e805517da041c250857f07e50276033865d082e024c093809d0da61a4204ec03b166a024c09381af04ca088c153809d08a20352153cecf049a01bc32e865f00e6019c0a280d11c82051c204805501461acc35b87af0f561aa436382a704223c4c03e8b1d04c23b12153c05516920c045d042658cba197c0398067028a03440178021054e099212ec185167d049e01d8093002a08940938b63082a10241c1865d00ce1ca429684150cba197c0398067028a03441f085d7002a089402a825d00de028c35b87ab0d8e0dbc1e3859b1376041a1e3c05511ee2efa1b7c36f16ad097602a8bbd16a62fbc03684ab14c508a65e58bb50b362f3a093c5db0cba019c296803b166a024c0d780730812197432f8067028a03441f085d700aa08a405186b70f561b1c1e3803b01262cd40d7865d0cbe01cc033814501a210241f085d70422049a114c6250c360f8426186230b0e01bc5f88b5317de3a0c25587d4824f2f2c77f8b49170201bc74a403b802a019c32e865f045200ec02e829f0b9e2da40398e41028a02d406d825c80771974093818502f600ec6db8b40824f024c0d7807300ce3904204865d0cbe051401080db0bfe0a6c06882ad00aa049c29884a107e22e7c5a28bad00da041c364879b0d721aec05143f18cba019c0498229035e01cc32f8145004200bc351821107e22f22351c22904221a8a35dc6270c360c6c00a8225081a1492351c0931675049e0498229035e01cc033865d0cbe0514010802f024e2eac2bb83f0824f024c11481af00e6019c204865d0cbe051401080d1005e0ab4108809317962f2477f8b49024e01bc74a873309420fda2ffc067016a097633286630bfd08a603386650cc6197432f822900e639040a2802101b6097414f80b50bff0334064817284bb08a42ed809308123adc14d825d0ee5176e033865d082f14b401d440980ce02fc0608b7b13ad09761d2844d00de0ab432e865f00e6019c0a280d100aa028c35a86b70f621eac34786c7130609741e3cb451d22041a12ec65d0cbe01cc033814501b6034402a81b1002e00e41088b368453196c3d98093035f005477541099e422d3c5da4093802a0894033865d0cb6197c091810916ca07c40398145005e024c2cd816d88522f6a049c10901260a3c5db41098246019c0848b63052205b40d74109802a019c32e865b0cbe097408480771bb604b62148b69005e0512084c25d02462cd400a822500ce015432e86270c36197c2048073028a05b418d8021005e0344147812d0a62128413283c70b362eb45f48b5303620c0c1148108878f2ef45a38185054d099602a8b5717822ecc5f68185060606c41e382298d921e6c37581f70ad20fc2096c28f0cba197c0398067028a034400a822500aa00ec13282a71d5e04b45d68b53036219dc1818951020a08a436488750f360acc375899d0b9607da153c65d0cbe01cc033814501a20054112805500de11442cd8b9f168e0c0c08286c90f361ae405180bf01722ddc0ab8b1e84cb00ec32e865f00e6019c0a280d100aa2f045fb83c700da3c44364879b0d720a9c051425d8cba019c296861b0246188c1f08587166a005403380550cba196c01d825d080a01dc214802f073e0ea45fa8b6716e22dbc73e83fb08aa19dc1f387e70e761eac35b80a3017238cc58b425d8c36048c31183e10b0e2cd400a822500ce189c31285d7082e05b418d84c3051e097403685db0b363a0c5f78b530cee09922edc65d0cbe01cc033814501a200ec5ab89bb17660c0c74a82a7817e02e415344178c36188c1f08587002a019c5b88b5d16de105406786770ad601d414787e5016905b633286630cba197c0b64415802a1d22207c06d1d2906be00a822500ce2dc40d78e5684cb12ac55d425d8c36188c1f08587177e099412e4409802a08945b88b5d1cae2cbc1068b5a878f01545ab830117650e0e0c28b5716a60dbe2cd8b4686030c0c08242a7970e055c5954265978215ac5cf425d97822e7c5a3867706062652118c289173d05b60398e41028a008406d80b5018e032c0b9409b9c8e1a7a049c01500ce197432d865f16ca2edc0398bd3028900ee0c2818916a9))) (q (q (ReplayFast.packedGroup 6 0x12721bbc65b0b590dce32d85b086df196c2d442f58c6e0bd217dc63705f50bce31b82f286bf18c432c435b8cbe0d7a1abc65f06b50c0632f8356856301cc6d2413f80e604fa09ec0730279050e0398142855b197428342a780be0fd2134c0091c71099631b8dcc84bb0ebc6e4423180ba3682116c009161908ae0048b048453002457e422784d219ba112c54d006507c62db866e83471e8437f41978b8219ba0adc5c504dd055e37b87ab0d8e060402c83031195050602f83f6824714b429784750a090426066845e820b1ddc39640a3871a005204ec72f0e95024e3d786ce807701a405e8255008201f200ac03b002a00240498b0b160e01bc0c58e4102aa051c0ab80090cba2c0c57b8ea515e62bd413f8057030a00fc04e807d0d561ec435a80a3089e36dc586409d801209341288ecf1601024e0048b0700122c2c01d809316c6042400a806f00122c0c7448af715f6015c0c28395013a2bd4069812303262c3422780a30d661adc3d787ab0dbe1b1c0d18105020e0bf428c85248247002457b805700de19747208147033e1b8c37287ab0f361b1c35c8107014612842278531161902760048b0116061994330815b01b62bcc1398bf504a2064c44886751619024e0048b0700122c2c00a86270c360c6c01d852502421c6c206806f055a024c03980090cba197c57f8b031d122bdc57d8303030a0e5405186b30d6e1ebc3d586df0d8e027457a80db1d3a050a04ec0d3020900ee01d829106fe002458380150242048c38d803b16c60272091c2fd00760a445b1805d002a00245858afb15ee2c04037817b00ae0a140918b0f08a2166c0678145161a19dc0a082bd049a17dc2ef87990f3e1eac39786c70dfa0ac20a2c0730326101a01dc01500e6197432f803b0316051401681970cb6197c6df4197802a189c30d831b02421c6c04ec00916162c042cd8123161d00ee0d680150c4e186c18d803a8127015c02c8b448077048438d80730012197432d865f15fe2c2c57d8af700b20a24037817b0606048c58784510b362c047678b2f032e0a3c125824d15fa2bcc01680bb0082019c5fa840b0326261433b8b0c802b024c0d681f10676027400a8b63044a002432e8b0f1b6e00ea112c0090b9e2c2432e861b0cbe18947318af71b762c34261869883e3002400a8b6316010276004809d160d027e561867f142902760048b0b002a027404f416d8366079204fcb630012196c58187b3013d02760048b0700122c2c091801516c6002458785d31601005604981ad0cba00546db809c82c726bc522837b12c502760048b0b00120274586403b80122c046dd8b7d1619005601d8015055a060403586270c36196c32f8163015602cc0b68bad17962fc45c18059072a030c18d8b531dbe0c0c49e8967067617642e68bbd0dd21a6a0b6c163016602ac00a803b0cb6197c0b6824703d609840f88b751d2e2de20f8c24d0c4e186c18d8525055a060403581f1072a030c76f840d044a089c5a280570bf21a6a113cedf00b21a6c2e6820912ce0c0c5a14225976608245ce41f18c4e186c18d8ba1179e3bfc1cc822482db189c30d831b055a196c32f81f1044e2dd45bb8b8716820c0c0b642278a4a0604035839501863b7c206836f00ae028c35c879b0e5608a42cd8227173d08a60c08bb317820c0c1bb41f18cb6197c1148b6d1719058e00a81630df207c2113c303044b19cc4b341f18076002432e8b0f15f636ec58683950cee28820f5c0750cca198432d865f03d6091a0f7c67d1069027e004865b0cbe2c3c5808afb0b360cec3db403b802a00ec32d80750536197c12581b502c600247518afe807700ec32d80b31d690276273822c80770024585809f013a19746db800900762c320b1c0091605027e00a865d0cbe027c5cf8ba116ea0cec1ca89a509ce14b45d8409f8df2027a096c6b90145027e02c8015055a0604035865b0cbe027c0b1833b03de08b42738b85072a030c4d6840d01461ae43cd872b025a0dda0f7c6270c362f34273822682c701e4313861b176a2ddc1b9831b02c5027e33286630cc2197c139816f013e0cec0f8822509ce2e140f78b28844b197432f89a510f20e541288b1883e3197432f8b7916422f340a584e71039027e32e8bb5163e2ddc5df814b072a139c4154015802a024e0048af8802b002458380091616048c59a80150cca198c313861b0636024c0c7809f165e065c0b7806b0012197432d8aff15ee2c3c57d8afd15e6016418184510082052c05d88151ce6102c406409f8c4e186c18d8123013d06be02c8ef88127189c30d831b0246002432e8aff15ee2c3c6dd8b0d0606024a0d6c009160d05b619d8936813f002404f8b00802b197c00a865b00ea109a033ce710101005600a869504ba2d9200ac0090246019c04e8b070c4e186c18d80150cba196c32f833b02da2eb45a98bf100b206c406b830312a2253433b85d517de07dc29886ed09421ddc365810c82db189c30d831b013f0cec04f412d89ce2c6c1818bb081ab201c1bc881a813f002432d865f15fe2bdc4db8b0e813b002458040938cee2612033c737035900ee27380090cba197c5998b06802b00541428283174d00561188bb6801300ec0338015013a024c3de8008813b005403b80670cba196c32f809d01a9005601d80670cbe390c00a8225012600ec09682990542) (ReplayFast.packedGroup 6 0x1082198c281017a39b2094c4f91171001670581fe80070cec12880050252000c0088330800b1b5c36a86fb0d5e1a4c002807c965f0d946d54b2d89ce04ba198c27b06612cae0bf80d702192ca61db862e964b0a0c0fb4b23830a043235ac17f01ae052435a4b2180ba080401480b4963f193c3174b1d878214ec2aa42bf865e0afa58dc47507de1ef42614b19877e1552465c18d11952c5e20e844a962b10bc587c5d30f052c362a6859c96170dac2e2808b04e52c260258094960f360462183fb1b112c166118d3f07f635023dac53b0aae1ed43c24b0380e201d42e181db04e92c06270835e95ff072c63d44ff8bae13fa554caa90e1d2bf62ab8afb8ace1c3257cc2c305c12bde64a814b18ad2bd6055807700e6298c579c52f07e52bc66828cb7060633d2564c07700e614245644aef890e0b84565c5ff0ec12b2623783f0958f333c1818cb0958b072c3f24aad8e3a1c52554c5d7090d298e03b8073143711d41f84a0f8c8e0d7a4eecc790296334a4ebc64709be0d7a0e1c297037608020e0c1c1038618ba4e5c62f038637624e4c06d04f63b924e3c1b3040126ee06b8820936f01bc2278658936b03ec17d49ad832226161a9813c93070a3c12c8243836a090a340c681130619ec33f8a4293072bc43448a468d031a0433c86851489251623b84b7076618ba49bc4750f2524d629d855a923f01443764919919602d40398dd88e831d041f2437386e616dc21046b189ce1042198c25100fa1ac419848f78daa1abc03f48cb80ea0a6405a48b581a6035c629487985260e4224ec49d0d41208602b8a62903b014401948158a921934317480d89620a9a403c1791cba042a15fc2c906d20bd215cc2bf01520ae23fac513011605ca3f3c33505e91f9629c85568fbb119426384868fb714943bd47d98a7239ea3ebc33501ee0bd23eac47507ed1f3606d813c8f8b0a641c847c388de0e0a3e0c5b30cdd1ef61d78dca87bf16fc2c843d787ae007c1ef47b7819202423dac5ff05bd1ece31583c6886316ac21847b1859637623d7c46f06fd1eb632784c28f5711b41c647a988da10223d3c2c905ed1e8e1e783c68f43193c18a45cd84760d722cfc5cd0b3d1e7e3ad871e8f3b15041b7479b8a1610741f747998a1a1e4e09b83f68a8715142a180328f1f0acc58a478b86c619ba3c3c0f90811054e07481528f0308ec20a477f858a0d0a3bcc1b504891dde29d85a089db119c276477580e2031405a47738a160fc23b3c3a71b910bbe177804d03cd1d7e0c78753819a02d23a8cb970d511d2e0a7807c86fb09fc1ca837c8e93151c1b7474784fe0e54772810506f91d1605e842d0086019a3a1c03d07f60f9c3a0c09b00c91cee2e2844a8e6f13e415846e98b6a1ba239ac037029601fa112c54f04491cce288866e8e630ecc1d8862e888f0da41794167888e059c047472f8ed613a2396c46709d11cae28c81a08e5310bc2e9870e8e4b0b24179471b819e208238cc14b033d1c4614982b68e0b0194380c91f00fd1bfe2db83f48df30e3c1c883650df11b46067860708bd1816302866e84cf099c36846fd87221be61688dd88de30a4c37846eb832a1baa37ac5f30be2151c1fa46f387420f92378c195080d1b8674086e08ddb09ac1ee46eb854202d2374c54107e91b962d983f48dc70b1419e46dd8d16067a36dcf1f033d0ba617481e68da7041c3f781f68da31b3c06284608d9f180433746c9819205ac223808e8d8f00c41ed46c383720792360c6310cdd1aee255810c8d73196472246b7854217ca35ac1071dea04aa359c50f0cdd09c624f870684db09c4335826c8bb3176427f46ab8aca078a351c0c901191a6e1d383dc82cb05940b3866e84d70eb41d5862e844f09ac11346998e261c1a18cc0cd08b90c4e18986210631049e02e812680cf01a40334695875e373a349c06d0de11a460378b5e8d1f016c754405f80be101a346c1790fe907d603481f48ce70134759406580aa0192094c06b025102060348080845f01b4117412b80d604aa097c06b025d0f9e02d83e680fb01a403e441380de104a1f2c05b07c90fae02d83ea87d3016c1f441f780b207da086c0570219041e02b81068217015c085441180de104203fc06900fd020e03480828cc71eb43d346618f5a1dfa00bc7ab002d19663d78b948c4f1ebc3a2460f8e621c922ffc7310e2117e639887008bbf1cc437945db8e621b722ecc7790ecd175e3bc875e8ba71de43a945cf8ef21d0a2d8c7790db516be3d087928b5b1e843c545ab8f421d422d4c7a10e81159e3d08780893f1ed424f454d8f6a1e3a292c7b50f0d141e3bb879c8a0b1e6c3ba45038f361b9224ec7b1093914063d8873489ff1ea4307449f8f46183a00bc693002d1276347801689370cec0c0828506f9126606b80570d19125e02e8ee68853191c706442780ea379a211c0cd08c102560388094812301c404842f78c6e0bda17cc63705f107fe02e81fe882f01dc21144158cb616aa103c05d040d080e02e820284030174100420580ba0812125c0750495090e03a8242848b01d4122424780ea091a206c0751b51092603a824886b3197c1ac44098c6a12621fbc65d0a010fd632d85ae87e7197428143f18cba14121f7c65d09fd023e038808e811b01c404643c78c66159a1cbc635093d0e3631a849a870718d424b437f8c6a)) (q (ReplayFast.packedGroup 6 0x277c55e8ae5058a211429d8ae90b4218fc18d4adb95b619ec4d78a1114660b1431d853b0cc61e442d04adb946a370c509853b058a16844228791147618fc331434395b61a24345834295b72b6c33e867b14512b6e52286871459249e20c807715b60e6c3ef81b5124d2b6e32e850b17c61064126866f086a37242fd858715ba1a2c33f8ab715ae2b644e98adb14d52b765688add0cfa288c51289e90baa0f8c1e08d9695bb28d44f88dc314762b6e29d8b1d058a18fc71b4ad1942619f45054a9b97b224b433f88f08f3f26bc4f686e30f3e378a513c3c11bc524a6344868b1251273e478868711f121166e4858689fb211427e4927886a0f1a422c67f1db11f7e12580b1816200ca27ec4fd144d1e5e262835e8e47142c38fc3f70c2e19743c54611863e2be22cfc4d3098e296a27ec67d14810e6e1e9834183ba0f1a18dc6630f21096e0c580b482371844090850b0cba01dc20287df17ba2f7c5e68bdb023618cc337825b04be2f5c18d839b0b1e10d41e3861d0a7e2c6c1a0439b844613f432a877f0e3e1c84391870b0b5e16c41cd859f179d0e6e162884715362b7451480e906ea0b840a8839b194519564e9867f134d13f656d867f144d0d0627181188637238c478831b0d0a24aa18dc92704461014496837506821c842d7859f0b1e24a208dcbdf17b601dc5ee8bcd080a046c21a822302422f8c18d8bdf17b613f432a8ad70cf22b5232ac53b0b421e5c307877f13a619e44e844fd9532211456d8ad1139e299c51380e907820dd4656411b97ba2f7c5eb865d09fa106403b8bd117ca1954329811a97a30d0c33d8bcf8d1228b21a1cadd0cfe28a218dc8e31246249c29d85a10f2e183c1a182c1058e235418d864917a11f7e285865d06c619bc31986310c2201dc3ef8bce900f015c40347df8c621f7a5e9c19d02a11846308867d0d16281a547c4cd151d18465e98be317ba2f7c21a8bdb0876142c20c865d17aa1844337825b04be2f5c5ec8be70d1619f43418a4697cf191c32a868b17ce07bc0748ca1194a082464d46558caa045a5f3c4d3098e279a5ecc68b0cfa23f25eacbdd08c22f8c5ef8bdb00ee2f3432e8bd50c6619bc12f8bd7078e18ac29f858f06362c6c5ec4bd597ba11845f18bdf17b601dc5e684fd0cba2f5c5f28bd50cce070412580b1006603846e7831b09862f625eac60717a92f96318858d0382092c2a880b10c5e03840194be383760a5c1254be18d0e19f43458a4497bf007400d824b016604f25eec0a9014e092c016813c97b3138c5ec4bdb81b6040a52ec4d309aa131c52e4bd9866e046a5ebc18b03512f5613b81b503cd2f4e285865d00ee0d8c33786310c661f1c5e7cbcf08b2165a5e8c92b0cf224b25e7c235027202d25e6c299135a064401080b497970a6c2f84bbb89a613544814bb791f619e447e400384fe000a198c06906612e6606581a896e716e45cc4b3980822dca596c2131671060e0c18b2c962f142c58b474b831e14ba15dc0cf057500fe01f874a8d270a143494691889a1a42347c2870d1d06f60de8bb68fff064c3ff4b79807e2de23ebc3690fad24de28689369607063c7034167818a059a0fac0b903e91e761658bba8f2716d43ce4129832604a239bc36716050afe07b82be8d93064c39b440d808e1b2204ac297081902462df85b30b7a02442128417178e007c04a409197820242124c425082e00c41da8793049102460488bc9803e105a5e3c66b0cd22f1609b8bc387ee18b46ec4bc1815209140188416977f12c43b34bbd836607fa5ddc36106012ee614882048fcb072c10f87e50e831df43774007805a006c0f34001800e00040078740976f0c2c1014bb58366080a1b9c37308292ece3168316964b06c45924bb1809a040a5d7c3c312692eb6327864d028104a60718128975706d40f24ba983261f325d3c62f04d62e862a58032973f15dc6e544278376109a5b2c56500a2079412f82630cde110422d4b45968a08445b247ff89f614b23d9c3670f651fae3ff87eb039e1fca3ffc1c903961ffa5cec2b70b7e0af25cdc95712b6131c4aa4b99847609ba5cac29104012e4e77a812e9723012c0464b8d8a1e0dfa5c5c46709092e26272852a970f05e40618820970b07841e34b83850219625c0c4e508212dfe0c384ab020d2df61e084c91b292dee314841496f3053c05d807e96ef18a41bf4b758c96130a5b9c25501012dc61088d5c96df084462e4b6d8332045a5b5c44108b92da65b48c3b07fe35e25b4c3fd07f230e25b3cafb0ab92d961068d0e8fc3082461947df8fbe19e43f04b638e7a39ac6e88e6d0016041a5b0c70d1d1e087a5afc5970b2a14fc1e34b27964e1b9a5aec17918a12d6e20e836e85130c0c144880696af12842974b55891a138a5a9c3a5082126ee0bf89ba96a3073c7694b4f83a2157224ec49d00c9176629e85d8969b14e42aa4b4b8b8619ba5a4c33306bd2d1e2548cb48e870e843a14b4599f6085c69c4b438412083461a4b418586073c29c87e50c8238da3e7c58d08c11f1e3e387e10d161f3a3e3c67d0cfe1f1a3fac36b0fe92cfe1b0866e967b096415b4b3b8a1a19ba59cc211041a34223d9c5c303b61ecc1794b378422357a2ecc63f0bb238121bec17b06f92cd6125824505a22cce1b1835896630e841fc83e48df714441c146d78afe271a27cc43d0752) (ReplayFast.packedGroup 6 0x19fc3fb48318cbe0d9409b8a88846b13f411a81e91536142c3b68a0310721c8c41e81d101d2220417282c312ce19f44ad47238cfe1a2c46081d10d1619fc07488310e4520e629d80e9107220f40e885a30c92227c440c70d0ace24d41e0888113f319f44f4489f85ce0b9418e860d06be131424387df0aad22063868567126a21561e089f0907b197c19c8dfb0d82370c33e8886907319fc34588c103a20c9c17388318e1a159c49a83c114d520a62c688fa904f18b41ad46758cea219a3cac79511f919d656289328ab70b0c18f82de89eb10cc587855a89e30f0c03d874e858320f433f882883d3176459a84f1058207a421fc8550cfe20c20f4c235087e08d459a84f1058213d40f486748a9b07441e18b15175d07a62028729104e19fc417853b03a20f0c5d784170ef600c400f83a90a9a07a469486710b39209e41a87f78d16212a394c8390cfe209a33ac7f70cfe1fb227ac8050cfe1fe2278c50d06ca2f12160c2c109f910c61da8b28858308d421f8b1b01d22cd411a8405179e1ca4218867d0cea19b427a8dd905820b44440807b09e22b544c3832105c21c342d78bcd0b1a2b3a440c67d14f6227c0e8870d0ace24d41e08a488ceb08d458d84310cfe1ca42028bcf01d2051c33a807b09e21d3c1de89ea8ceb19fc4fb81d115ba08d432f89f90d82105c018801f076a040c0f483f7193a0d2433a8c9688631ca42028235166a2c6c07488810cda13d46ec82c105a2292c03d84f113260c8417084310e19292e5428bc903a21c342b3886f126922063948405046a2c6c074814715ba220403d84f10e9e0ef45374881950a074420b8031003e0ea408181e9193221be1e08a4a8e53101411a8b35163603a44408bd10cda13d46ec82c105a21ca433e88bb10de0c84170870d0ace2f560e78bae8e53231c43a83c306421ca25e8c235163610145e7888101d2051c5e8867f11120f0c5ea47298e520b825eac67f15ba08d432f888f0d82105c00f83b50752040c1fb8caf069219d46564bd1846a1d56448868b11811d3e07484330e9e1d543ad85db0912054c231812107ed2206452867f11012f3e34286791c2627ec03d8a3509e307441e184f0963708d421f8b1a876f00c400f83b6979b14f42ea859c963708d42028b850a76241c1e18bc100f610cc58d874e9783219c33f885c920f241c33f88e895130fdc53ec6170cdd25b653e867d1511227e5e4867d12da2f0444f4bc9914a25c45e0c1d105860b9253dca7b0cfa2a125c2c9310cfa248a59ac2351782117221fcbc9082e00c41dbc3b707522e12159c049011d08d61b1865f179e10fc11a85a30d8213d41ab8dd905ae0b4459a82b307212cd60538417003e023c13a858f03cd1a66182869915f12a2e3c187850bfe175c38582e4856702a4159841704e6007c04747958baa23d2385c60d0911174e064808e89e32ebc5878432846b17645e7843f06c6197c2d186c109e213d42c784fd0446101454d8a030eee1e542e98a8b046a212c33f882c846b163407484050446280c3bb87910e1608dc5e682350e46256c1908af88e4719fc308898e846b08dc11a82d1166a0e1c3914bcd876e1542545c68b0cfa27ec1e1842e93f327e433f8a8a963719842aa4add88fa04ec1fb471f875e105a21fc50d026e1c7a08dc11b0c6610dc3c5411b82362f3c58d836315ba10fc13982750566001c5e64add86c62b7258dc363060218643c5843f0b4609d42c78b1a979f0d8c32f850b15b52f3637e81911c6206dc54f46fd827e1bf258dc30105ae2c6c0f34bcb85a20e1c18047d18d1619f43e84bb78a1e10d41c1847108de38c23c5c65f0f152c6e00f8e308b430ea40f5c4e10705046e08d85a10686168c2c781ea95bb197c56dc66f127318c42d145a18bb216841a147d58cfa1a1c49c45a184462a6c6ed84fd0b42168e2d1876d8d061a1433c8a2c8b47168c33f868b15bd168e523867d145516862028adb0b4619fc3458ac3156e212c23380e90b1a2b6429e85a10f221d6c24384c914d5168e56884650faa28b450a851f09d21db42d7858d0b4628923eac67d106a288407487d495b7137c25d4aa7853208ce0c8838e83d7022c1b5851300ee1b040f582331c62397c54fc01f03cd07ae045860703d529ce23b8032949b191c25c49e19bf21b8a3efc5d70f051f566cf8def0fb91e7e06782bc8e4718c432f862f166619241c844cf899e1364526472180660b64340c4790c5d04c623384ed1bde121208dc65d0a16046c1b581310cde18c434041318262142c391413180ee10643cf808b06d6142c32e8223080a048409a81310faa092c3ef828f04ee07746d6863109fa249c4f0877f0e4216bc2d0853b1407280c33f868b15ad280e51a867d144527864f6867f0d0a27824f6c9b30cfa269a493cbb717b219fc49647d5804606d43c782768f3f142c09b87239b620fda08dc11b0bb313fc33f868b153d13fe4ff867d140d0c6e553867f1405046e08d872317c6142c1fb847d0c52187c30b84630faa106432e822300ee101427e8a9b124e2f2c18d839b0fbe06d41e383bb1b92161c126866f09fe19fc33d89ed135e28443cf8a3709920b1433a85d889ff2114539868913e228ec27f8dc294e7277c5398ae909ff0b146f1853d0c7e13fa422ca130d122af22d1c53d0baa168a18dc223049a19bc56d86890cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x73c12485110851092647f834309fa17641eb84670786102c49a877b0ed213a428b80910786102c0f18d24826337f429085050c62240c1b2865f0262144433785c7049213f447f809f0a522a6c205809103c614ec33f88c10dfa09c229dca0b145a073c28f8d2e84e30aa43018d10826337f4290850506ca092427e85d911fe027c233840b04e20b443248131098a2d22138c53b1536027c138867f1416256c28f855a84e309c451645058c62240c1b2865f0cfa1a2c33185110cde14142e38249144227ec27e8891081637f447e81d10e5e10a6214831d0ce11cbe33e868b112223f40e88a2115a214a428c809103c634ba282c6630a220d9432f85048cc71a2c33e85210bb22294124852186ca197c28985058f320d0a124c089049104b609685050a41156e331872e84e32b0c460853b131e2adc49681d1058611a432182710ab5022649b87c7026e1434293865f02460d943188475026e191c486850d14c6137c044871f097d0226286813706ca106404482d88cc70b0c3218662907b073c433467189b620a43d483bb01ce19c207cc0f909c21022402c51b10791e662de86c0849304dc1b287990c3e18b46ec8427049220143e28333062d243632f89cb05310926286813704920fca3ccc13706ca1e64402852e81eb17e43c2408981ea02240b845af878216ba485c53d0c82172c0f9856c8eb700c423f45af8eb6228a278c1d1149504c620583c3171604c43ae81210b5e13c46ec49078e620502482c7df0ab9240e46885a291ff27d433f8a7e91a3163c1a148c38586119c57748a589fa0b044fd88a513e11dae23b862e8eb71dac3ad8b8a887f0b0c0e4843e8f8b37643e2835891570aac157888690ab06d442a48a588ce102c26983bd090a10bc2d5875c9147119c27548a187960f1a44cc89913fd227e44f89031256134c487489f913e2eec26c88fe913f240426b8908913313644f2486f864221ba402c0ab1009133e05284608237046c52e84cf1131134616c83008237134408d889e89a32a3454e84d1149d227e53484c91569226654984cd14a5224e44989210a32246a449c51d0a36244a445c32d11f9220e1ac835700ea0b62440c07300ea0d5a16cc2d705b200ca437c32712c9217e718844a90ab0a3c122484f8d12256a424c3a9082d10962888424907b1474504483983920b7a414c46d09b60e0a402c0b3032a37aa3fdc6330b8210ca212c4e108491fce32f803305ae2e9a2d0c0470119109607c839683d716fc3c540918b4602440f585a108491e564c7851912fd16862878e31076a16820f5c09108de14242d181eb0b42105a0f5c0910b4610d4284846f03d51e46326854b0c5d1dde02380c701191d5628f851b15690a666ec8359053209123a7c51f155d1d3631583008e830ea4394c04f07b51c8e34588488dfb072446046758c9618ba338c83d126916ee168838506011676028804d06fd15363a0821c812302442ec44f58c62197c16886490c5d132e168835a82371a142658a0a8123046c04885bd08490b065ac8ac28237168c318811b058210cc0f7443f86420b7a219c65f165d0ede53a867d14d1046e27e811b012210cc1db8e308867046c54d80e9086619fc33e8a030b46221c29d81d111020b9444f82c30c92256a219c2c102361db454d843714061d5441c81d10e4621543c8411b828e024408d8424818b0314046431b8c8e18ba160c091084907a609f86fd06ad024621f831b03d216fc2de8675087e0b0404881e9087e1014219853b0a9a07442ce807b09ea0efc2dd466198ca12ac63545bb94aa19fc4f2459d8b7a29e433f89f28a9b16fc455867f110510ce2dd8aa30cfe2802048c1e90b7e16f433a843f0b760244202885f120a24343fd8911121601ec29d83d711fe0efc2198c8f0e9a19c458644f184461dda21fc1e90b7a16fc20286750a9a10fc2de86691336167433084f112d919862de85bb0cd22a0403d874f077a29b22cec5bf11151536202859d0cc21ca42a681e90b7e16f433a85bb0f2a213c33f882e8f2b1ca42ce866103d216ec334840500f61d3c1de87950cfe27aa3cac1e90cd216743308729080a01ec3a783bd0b7629ba394c1e90b7e16f433a87290b3a19840f485bd0b761e543f981d10f220f0433f85bd13c51fce33f89f68f2b16f42dd8a8503a221bc3c8c0e9151624d2330c1e90b7e16f433a859d0cc21e4433c867f0b7e1634447479183d216742df85bd0cea198444885bf0d0a163446846618b7a1c7c20287950cc20f0c2028b1517a919862de85bf114622945e687910cc22c7444947958b7a16ec2df88a1118e1fcc46180e9179a1e443ad8679118a22641de8de30916122445784c508c629322cec59d0f2a07a42df85bd0cea024453d8907100a23f433c8828900b0f0c2de85bb0b7e19fc402807b03c60f5c57f49078b7a241a53dc5bb170916762ce879583d216fc5e046758cd209245e3459d83d210142ce85bb11e623f447a8a7b179916762ce867f1265167620281e90f2a16ec2df853d0b3a1e443308b850cfe19d23cac7950b7a16ec2df8b85120e0f0c1eb81e303960aa43018d0c95131194554449f8586190424f4a7b8f22198456241e983d21762525c2c305bd20f657d82e69063193418b41e983d21fde2c785a2846b2aa457c41e983d2142c11a883103df1fdc0f7882c8fef) (q (ReplayFast.packedGroup 6 0x9ec1428d0a97df19f41954bcd80da2f32395c04702051b560278102820f05fc6e886d50a06041c395812a97db208452e8beb80260f921aec35d03220c025f4c19309de38924afc39512bd2f9e1ba8379128d2f962968af501692f7e070813c92570de449549bf92f226fc1b88a069387270c4bf8371142527e64fc89f10d1629aa4fcc67f13f12f7626f8528931b00744c64bd5865e1e9a372c07700ea1b92256c51d09592f462e0850f079e246a5e7c0190052079a5e6c2850d2d2f2e2e28dae8deb1bd41bb4af795ee324a5e4cc75199a053464a41a1829606825b0c49307b91ec603a807306c21ec2171cb6105c52dde2df86c08f47143c1e78b770f452c76017847b0ee62c741f743d580ea01dc37443418b860f541a04bc784760d8c5348bc584ea031c04745458a8a07543d1435586aa18ba5d7c2650f8601345d74bc381a6061c083492389f63712431c9230396218a45dc1cf039222ea305c60b05bd2f0605f8064977701440f3898d80620f7204dc09b154525964c6868b12c92ebe11d824103c92e9e765821c97430b0c32081f3064220e42b68b8b8a4a1c1a399c63506d61cca5b9c1cf06420b0c3da4b67876a13dc7184b63846e0d72363c01d0d8d2d6616682f29693143c1e7838288e711cc019435983260d62182c1f3058e0c1259cc6690cd605ba011c0310052008c00e836509a129e6334866d04e526ae0278382867b0dec163833c8bcb151c2f2492f947626ac1bd895e90e319040f98a7890b707240e5892e8dc31b8446b81c910e11b860e781cb10b5069605d814f16f21b840d24b35806e01f2598c0d7020d2cbe06b812a965b15e41004b2989ca04fa58fc03700c92c5e00d8b16867f0b1c19f4b1d832604f258dc06d00d631ca58bc02f07b50b6e018802f05b609aa58ac14b008201fa587c323064223c2586c80f03e6210a0ddc1bb052e07fa549c3af028111ae2da8a92802f394400b846b12d92bfe20e877295e70a7c1024aef81d22be2510c8bf006603bc17a493b865e0b24510893a941318dc5044add80a2270249dc32f12752b5656a8321064e259a56ac8fd0646237a3a9c18b00e61d4a561c18b02792ad67058202955706f40a0890700620c3c1014aa988a62cc2551c44d074a0f92382c3ff085a1c1235dc1870d752a4e2a084148fbb2be456587dc951b151c3c04a8b86e23b6a3c3c5110f0d2a162d28416950311942564a7b984615ac61d47db8fb615ba53cc2c706e20c1253ac78104761d323c0c5b90f0129be0f381e514db0d9c164832f05e917962d985e490df022c437491186d22442338c50d0ce103e628880f8873717141cd47a38b821e8a534c36316e5298e05e8b3893c316dc58b403f817600fa3e1c36113c10a2628487c280b30164144474782f61d1a52ec05716c529560bc896c937701ac4dd4a538efa1572527c0e91dc129361b3866e923701c403b844a921b01cc03b83f09153372c25f447391522432001c0bd000502c605680b082e3387400a413588de11cc45c40ed826a03b40b847558eaa246c560476b9a7a083461b4133806604cc44141df8c9e1daa079c1df01e528860d9891294130b2440a41cd839a3b4a502c3cd08e20dfa2f2c5e508291a06325868084ab355c68182551909270603b89c086b306541ac486986f20dd44344a0194362bca4fbc37111bd27ce23a8b1e8c2719bc309816e93df0a3c14a841493d7347464682551ac1279670a871093c30b2c17a49df815211724e5c0a708b927061d4803292db034c0834961817e067a456c031005a22b44aac9c10029250e1da8420927f029c29840f386d203ca49dc9130f4224de14e820081e736cc45f80f2926b1934454862e81e703cc17a492b86ea24fa445c03900c9156e445855a843b072410e49219ac234741278d58921b193c3404895912e135444a48bf859a0b3c01948a985a6248244dc89b117e134c454488b91162432490c2d50065246e28e8aaa82c325842ea895e826f058409b49199a8e358c1088c409117085c1048c228657222c1958327148d05ce0b98171034e22e2489c64f062d244607b82fa8f5b1eb4271490f86ea0de44a14899913227bc50284d31455226644c84d709aa27a2486cd37165a30ba000c05b000123764d0837b12a9230606e80df0c5d22960b7811102e1222e445893a90df144c39d47fb9da60dd44f0472f858a0b0c4a346f983e637921abc99d06e2277a0b0c327065628aa09bc92b065a23c2042c8d306f62382012c36b0a8216e411d8415004a04dc2868bc306ae0a840ca86f8804b1fec2a085b9047610541fa807706d618cc6ee84210eda00941d483b5078e076c39783430b1e16242fe833710de2ed43c582730a2202140b0835d06ae188437584c309c6046c44ecd61187e08446a2486f90de237419188fa8e5f009411d836b0b72196c1688bcb102a0c041c286b7123217f40428272887310e433746fd8dfa19fc33d888c8dfb233c34488908ceb2d9c16f4671826e0fc2331c0a9014e0e42301cd031a42166c68d45c7874e05022adcc1519f20844684453b8cfe227207ac0f504ad14862a48ba08a0b1e4401944fd80620792044c0890b4513a623b85490ce910a63b488a28817189c35442718b7a10ca124c63d0c862ada098cacb091102264818a03120614142908dfd0262022427e809f1536) (ReplayFast.packedGroup 6 0x2974632810b0942025c146838118ba1bc414a828f0a5631b462d856b164a2c9c007409798a212840068c6b012e05e43a58c54812f000462c809d18c2025c071c293192a317204bc09705fa027449f8c60812f128404b409d98a212840008c590606025e0068c6b01ca314c085809700de319c27d8530812f0dcc628400180020034635829718b60a7c636806d159a0a4462e828d18a2015c14e8c61030a1af404e800f01a2042c1c98820801f03946298a5d18ca139427d869118cd00060068c6b070203946298c51159a03440108027005a042c3af8c5502f22fe400084a10a5613ec633806f024d00060068c6b01ca314c52e8c6518a22b340688821000201bc1fd8c6718c613ec6da400d805a003462c8097053a178c0068c59012e0a74628818714ba319425580e518a6038c0708acd01a200b45898b110d761b3439f83811d2a01b4037800f18b6319c1f583530ad22f8c10385a7062218ba04bcc6114ba31940688c51012e1aec366873f1ca2003462c81870956015c566812f1d2a32743a1412f851a31741488380812f003462c8c8518ba0a3417e8c51030e297463284ab0a2e039462980e3005a080c0ff8b7503ed003664a8c5d14ba319409d8c6d0ad60cec6288187095603946298acd021604bc0368097001a316c00882fd18c20d4c1c4412f992a317452e8c65027631b42b5812f067729746328c5101a20a3c1498c5b18c20c0c3f786ba825f0e04097413b992a3174628818714ba31942558acd01a20a541c0882101ca314c017802d00da01bc62d8c670b4a092c09d8e30825f3144566818714ba319425580d110410396072812f18da0084013810b052a101a072cc5d01ca060e64a8c58825f039462c8c51030604bc62e828d0d2e2fe41818b6f18c104be0c18a5d18ca039462c856b18a205fc068810b051e0a4c62d8c61036232bc19d8303165612843478c6b0dce392c5c4812e83070e0462880e518b21a5c1818c61030624fe08583908d2f29746498c6483072974632845518a205fc0358acd01a20bf41c0869681cb00b40c180e5051a2e5462e40e58242060c072802d16662c8a072ca5d18ca0084013802d021611542298c6d18d60a7c10380b505aa039423e8479127d060e0908a5d18ca0084013802d0216060c14e838103fe0bf416a80e508fa11e45918453016a24fc635418383060a34283c50718b9060e2b48c610aea15e40c18a5d18ca31b4649c45516473144035817f06e703445668696830729746328c6d08aa31440bf806b00ae2b34068802f02160bf46428c5d051a06ec75886bd18b6392c39f833b025e13941b98e3118ce0e940c183eb072631aa52ecc5114ba2c8c62c830318c22fe417e810b07222dbe1498b6e964715fc59146f198a20084013810b0de12c8e0178dca8de31bc40678c6110f60c0c62c4a5d97f22c8c62e802f1b96084452e4b2398a203440178c9305220a4c1478c5918c2316c6e48dcb094215a459187ef8fde2c92649c0270216017a642c291005a178a599c2fd04050e06010802702160e02596c24b166609122c2c5810b0a18ba566c02700422b34636828118ba09e40858406959b2b3413c802d16592b360108c5902162b32595c28b095615ac5954b9d88aa11446328c6700ee017a555c18518a10aee14782ba94bb15fc62c49d99c5e2c924e4c45313923192085c10b17f1272622b844f18da319c369c3af173d042e0858c590166084436942bb84b20aea1f4c1c104950ade21a89ca851b03045fc428788aa31b2085c0b317f2042c4e389c8821731442bc8c6d0afe319422a8bf9051a042c6358195031e0a1a146cbf9014e02cc0ff81bb0366315c10b821918ba317c15e82b7173a163413a8367066d0a1e1468c54821731942558c6d0ad205d417e810b0d9a1cfc1f483eb00c6003c009869705020a1c62e8c9718b50fa625583e8851b2fe4059828d05fa2ef44e4cc57042e1b4e38d8c5c851b2fe405f8c6101662c4c58886d318ae085c10c8c5d18be2764636828d139231942bf820103862aac62d84a1190a01b46358457100d276605380b31d9927260ba828d08aa27242558c6b0326314c45a806b0d2d272652e880700da1d0e0078c5b07d615a40e146d397f202fc05981b3177a1b5c4e38c650ad215e463684550e86318c028856514dd178e17e81fe8bc309fc4ec8c5c8a0f0a4438d41f78ad20a5c62d829118ba0a7c636805704f202a44e48c9d0a0e39ac0fb85e10bc617dc2cd8c670afe31941f583a11926117a0fbc0b30cee14bc6354011830a015c181800d1cda3a54753801103ed0036005800d0da532be13c82910526316463081b106062cae0fb87ef165532b61ca86590dbe3b9408282fd06fa126c628833918a61a5c4b080d1194132960678c5c99470ce4650c147027905ee0bd827f0cb1327603682851cd92b3613e828318ba2b3462d4c9b8e62372240ec26b1039326605485f2992f0a5c76e4c9584222fe2424c4351091324e21a8c6293b7085c62b478788121e1c3e6492f925e276c1b8899493ab264c51a837113a9323e4a4895d06f626a24a4c37906ea25224a5c92f06f20dd44a5487d896612bc317486990d221ac43b837b112121a6434887506e221f2642c4b5096e382a63dc95b06f6269a639c15d0cdd0d761b1835c97ef023c1364bf197e2340413f8d0497e3))) (q (q (ReplayFast.packedGroup 6 0x19fc3458a7f09de209618e89d689df03a41a18ee10e1a163c2c68567140613bc56c481d93ea0ef44f44807904a134c416475f8c8e136c3af849a900327b433f868b13a51ed61b1836b0f691fbe31585048f6b137c3da87c18b1a0d0a3dac66d0e4e191c23a88a88f530c7450747918c8e12fa3afc4750c8e20a426d83cd0b1622a23a3cc8f13a91d0e1ba8eda8e6703840a145e381e203f401941a182ee0682207c40f0bc51c9e20c8b1c8e070c8c438418181762c52001c18100051bfe2268b528c17185430546f181722c7a373c4a51551062e0aa818a8daf01a458d46cb836a2d92099c36502651af616a83168d7719744f942d385a61e42358ca5714ca1474530469783c6079c0da8a78825f13ec0974693809a37fa0d0c0bb03411a460bf8b308d1f094459a443d80960ea421e83da8023064c06d815f002119d627d8e308cc3187c5d9460b8c3a18ac31189068bfb0a741024381870209da2f2c5bf0e65178e2e980888bc3190c1f1853903e615ba2e9c5c508650c1632083048347068c12b45a7814e14ba2d2c36b16ed155e2e2878a891703a4245415181d20542172c55715f60b922c1c50b0b8210641e5844a8afb192c25f4579865e288407d8e028a77281c074883485370fd41b7829b0be514c628783828a0f013c5b042e5858a0b92282c315062e0a7402f44f98a7621fa277c53904f9126e23687a90706013c1ed83a7097d103e2db8432804316d40104407858e1e921f0c3e1097d07460e8877d0e12182c2ab43e7801618a457f43938666275a1c0c1e303ce16fc776437d858a19d21b9c5410016170401089e10092098613086a2867715e45794339827a050c0c983ee861f01e41288254808300dc0208043182d0c3602786ec86170dc41bd89f08363113c35841578362055c34940df81be29ca174c2c91412141209fc0db027d0a8602385d28317036c0c5813e853f011c0474297921e255a14ac3f509f209d2147c5b716b50a360e781f905cd04ae02180bb029623dc09540f581ea155a145c5b904760d8c13a42878cb61f02142c5e701690a0e1b388bf05f109f61e18554840f0b2419780fb05ed07e657d855883ef00cc0778a6e830b0b2419789128307073c3da414584ca3852097c1930a55045630f862d0629042e3198b4a820b16fc2e2845e81c713743d4405d8c6e293201ac5b904760fd2005c41d0dfd00060008bf90016316413e828b0506083462e8c6d18b6315c2fe800d84b20ae2005c001001a0294085800b0bc23182005c03517f1000602e8c5d17f2084462c805d18ba00045fc89db0366003405482010dae15e41438c6480032fe4000800b18b200d601a830d18be086c2834035801a2fe470d8c57042e3292005c00d01c62fe2000c00d194a00045fc82170422002c62b81b318b1002e00680a917f208440ff8c58800331840068ca5022a01ac629800b05fa31440c2800d17f2000408580cd18aa0e5472688010d96051c0828034822b0bf46288185001a02dc5fc80550cb239b436f8e5118a2061400680b717f20154000810b019a033c62a8c5d09320e543a38c5319462582071c21119490176067800d825e00340c1401189de04fa006c12f17f22c4c588800d18ca15fc2c18dcb076600445da81df037a086c62f401193b62fe2006cbf900ba04bc0068bb513b500365fc805d00220a7c636829718b60a74630812f001a315410b821b18ae317c08a80e280bb004414f8c6d052e316c036829d18c209e4056805d025e15f40fc81f718ce081c63183a10289081e09385e5109107de6368c5b00da0e940a2c56908aa0a345fc805500022c4c58882170436315c62f813b18c60fec1f38e6b155639b209dc0510aca0ba440e401180ba04bc1468bf900aa042c5898b110fe2319c037813b18ca11341d282170436004462b8c5f18da271c45b8bbd06160c3c14085690aea3184628862f030a39b473583e707d60ff41fd84a118d2318c32b8b548277017408580b5005615fc6e5412f92b23172093c43508bd043614782bc81cb0a3c59e405f9c16080201ac1270279003601a8c5d05220a140368b5d017e0bf402e810b18a200344038bcd116a01cc0a2805f0cc10036067829102162e7443d800d18d900d6142806d16ba02fc17e805d00aa0004085821718ae32b40d980e5006a01940868c6300a204ba01ac05d000200d401e8c63025f27043818c67089a3192072c3950d3e0394393812786720df2086c3fb07fe27246328c6918d615fc40640e58002042c34f86a50e4e140c24d89611942314a071c45505020a340718c5b00da060c63483fd116e318462884a9030a2fb2071c1c3030502763de8dcb0f260ecc2c8860106dd00862a083c6802300845fc801118ba17ec04e40218022317408580210305027604e821118b1027605485790be5025e1d38b9e80430a7c2bc8b2080230a5438d400f82fa26da006c02b00ee319c2268b9f18c9000652e8c6501ca314c0008453089a31ac3ff8c6680030034635800f01ca314c0108001028a3172000c0010305003e007800118b229746328c51159a027404b8c6d0ad600440718c60813b003c0008c59001a31ac52e8c6518a2034404c828d18ba1bc414a828f021a31b462d86cb0ad6276204bc00f000231646288acd01a20a8414d8c6118b60614181840e801f000462c800d18d6) (ReplayFast.packedGroup 6 0x218e0548dc0908f0af4136475586d61d52063c0c7057903d603d80f48f8f2bec29145df83962b1415487850bbe36721bfc7c706fd096e3e3825a8ee31f1c3b847238f8e1c8a0efc7c703bd1a4e3e386928bc71f1c2f145798f8e15e2141c7c7050507de3e381f681bf1f1c06f45218f8e1482174c7c705d10a163e382848fe31f1c3f8413b8f8e04ea420c7c715b920fe3e389348a871f1c2a147218f8e1c82268c7c709a11d4e3e38752907b1f1c51041338f8e04ca079c7c701e520ae3e388be85b31f1c16c47f38f8e220a3cdc7c70fe51e3e3e388ca8eeb1f1c3c7475b8f8e1dd2342c7c71b6502d63e380b480671f1c01946838f8e368a1dbc3b70d0a1a0c4f447558b8a022c13a4373805a1d6a11fc633047e187c1b9423f8f8e2bfc09c879b083a142c2d984590eaa0a1411f83768dd71f1c57f879b083a16cc1a9837708b21baa3a6c23b0e9a00d2393c72706a62bfa393c5b7083a002c1bb85470d6d0dce3e385b510760f542a0882b0e4e0dca41dc36516751c9e00583d304820d2c39342258f8e0892415c50b03e1127601e80bf093904361e485308197032c0864825984e15ac626482387420f1240fcd31189e08346a94287850e022240ec5b908291ebe28487ae9037083465e470b8e160b82407c36b0116171413b48078956331204cc09900c91fe63fc8d18900b083c60947fd8b2e1644322835e8ff315ac690405d8b7e01723d4c21718551e461208dd88eab11645f245db9a12195c68944ef8a72176a195c8bb10c505260a48af686530cac3aa84ef0652201212dc07304b505265e4814f029231c2001c14b000513be44984ef1239093e1278c7889ef13dc4a1477180e6369c393813e8edf02ac3d8838e8ec3233c1548a448e9f0d8c180474985520abc466437f9b460dfa239c37b135d077e0ef84728e8712a42538d6c8e671934397c2c9065e0c52393c65d0c5e1c8e23e847b00651c0e1da8a088df306340d446b38952208224dc58d09350a6e3a4829a8c1f2ec436a83c68bb7159c2d485ad0ab2100c106856e8b5f0ccc3248b008a9f16e42a782390829117e054845e8a6b25a44c483e312f5122e053846081ab035424588228a4714e40e7855889df24b428f891489d71d3c56b44d78a36146452f44d58c6a1aca233c4d709aa225a214c1cb10790e663e18e03071502be5ef8733015e142c39388be867f374c348406d80da09ec73642e5819e118213ececb044103d615481cb01e904a60948ba917d210220cdc08b0b8a217a0a9c539163105461938b5081c70dac3b682e502a21c8c3b6827d02a20b9419f836706c6054c4e881370cda066c1cc80e701c50e6656081251dc21c1c3878e8d0b623b6c1cc8e0883372b0409280e9149e1c1c3878e8d0b62255a0a9c68b05c90546172868b04fa0dac33286670cda0d8c1b389590b5e0b9419f824d02a22afc4e2883f152a0c9c52787070e261c0c1c9898082a31994333866d0b5e054440f89bd139a03a41c9872f128e209417087070e261be44e9415182a220ec4218467058a0e4c40786410e061c543d285391082163c4234151824a054454b839312e6183c5454151824a128423380e9104a0544527819b0e0e1c3c3b48e8d0b62175c27684eb0e86054c244844f085a010c27785230ee21aa2172c33f12b21db413e836b06ce0d8c33686670cca19ac17289a7142a20b451581250b5e27fc2148825149d10a607484670e0e1c3c3b485b10bae13b40a98489080a01e41dd844b10390b9613e836b067e25643b6836706c619b433386650852287c4158a19134a16bc4fe80e90a6a285c29c81cf05c914d6214827d0eda287c2c7893c8853168c21486650cce19b41b1836712b216bc2ec4429867e1db41b5836706c6093421481ef0cda03a46fb87570ec21da42ed85350ede26c229ac1251c1214d44514429867e0dac1b184c509a61e44507831d100e267c0928151149e14cc21487068f23120444c476f8726137c3d4881b11ca21c45658df6867f0d9c19f89cf06ce0cfc49445af89be0e4c323846d10521e4416d8dca867f09f41b3836b06c60cfc2d7876f0d161ff23b7c36706d60d8c13e833f0b5e1dbc34588e28edf0d9c1b5836304fa0cfc2d78125124d126e2c7849a8b5f23bc3fc812511c10cfe47b895904fa0d9c1b185af067e1dbc49f88ee8edf1a2c19fc8f111c624941c988d5067e183e55687028b5f23dc13e836712b20d8c336858f09362e142d788f111c6183c48e45af8d1623bc47388eb09a616ba24dc64708da136c414879109360f246e5460f9212119c275876f0c1e0cfc1c988d492b31f042d149578e862f4c56f40e381c62a7249fc51b11f924f63438a1c924f1a2c48e490793de1e7a423c689108d23fe49589b891ef0d9c49348e581ce206c47080e901c6268245bc28100cd22d63448856915308040e1829104d921fe017801f02051b6651a867b146505460928a4f0db205423a4c5eb0e9121ee0e7837c90e324f457788e09093045414e86608f6b01442b2869a81ab0354245c48b106a0dec404427d84fa168a3afc9f711c913be05d8080867f0dc419f448b86ea0dc440c427d8cda0d8c1b3836b0f6a1d7c2ec8343153607bc40080e913f213bc4eb831d1dc21c3438785670bae2124245848909a618242c788ff04fa280a424c9f9077a207433e89fa89df)) (q (ReplayFast.packedGroup 6 0x18a41a086828b43193c35e45458a8224b210ac2150b45148e0288032842b234410a8a028727144c2e08612832f144c0cb42158b46085418e839306ce268c1a185058c92163427cc2c913721cba277c32714590e4e324831d0b5e0d0c2c6835f0726131427c84ef0a0a240419389e88a0b0f042828915124a086651383e30c7e0862282c3c1064e289450585230fbe289a27cc9f90a0a2a6c1c9832709f22702282c5af0bb113e60e7854489df242419389fe842b08542d78393138626f44fc85d90a8a0dce33f8ab68467289c10cc4ef0eb9085618e88cd0b5e0afc16486490c62154c0e2872504ca1e9c332830d06be0e4c088872f062e05144f2829d0b4208cc1a1858d0a0a24dc1b984e50396085410c84f917f630346188c0518120efc095c0d70255233646685af072626fc4e1c9f90d1617642a289c18cfa284a4dfc9bd064e240448a8545121126f64f489ff0a8a282a466c5530e9a2016345832a89af192431888cd0625082e10584d7100a3042105c21504160864610441b883621ba024c0490d4524d63518934850b16cc14245478cb6151a391c65d0e4501c603a807104e5008e11b80229373386418b489b8032246a2fac0b30be91d5611c8754907f106c01946718b6e144c32d836514fa19c23edc6eb0d2519c620e86708dd700c454f45e78266090408040d98bce238a01ac41d006a036431486ea8bd708ec54685eb0601151e2a3883e8eb71e3c3ad423f87aa08fa3b8c5390fb50c6e318831a8e4f0c8444d4471863e226a057c2cb015d0a0e1b38282821b11c4086449d8c5a1dc2194c329026d015e02a849c802f015c00b423f8cb608fa375c6eb0e4d02be03980ae825705dc09549b795f62d3a4d8cc1507f634621e1c3c30ab926ae0df84148f5f178c3d7453b8a7623f23f7cb450fc23062311c6290c461fba307c8c10c1d04c6074813115dd068e0d1870c89a3347461f82171ac10a561b1823b05290c2e14b830b07c62472145c66d04ed012e268804b0515269e0ce89e2934b192c3824969846e25a24d1c32f0e491dae3b58d148e471c8c174484780ea01c405280ad108d223e15884bc8fc32d143f08c288e931d245218749111d268607780fb00651f6e32081f30fb62b12447c2ab111d1ba611184050dd1267e3b689649163080c5da8b5886ff22c41bf419b8a26066a36cc6d90d121a2c5694999819a2f5a142c2850829246e01583dd1235243637286291219243e4878be718f504fe6ec8191027d26061ba8379129d255e1ac80110f891de63bc830186020e440c8c301032237624a5ca3f06f22662453c957114e252a4abcd8b188a0ff46c648a787fe0fe462343d387a6229a23bcc0f12ae33b218dc47706350ee630f861d0771243e4e98a2d06e2263a14bc9c3052e0dec48789a292e728e433f8aea92d32f14137494192d225cc55048dd937e23741ba8379128125ce1de83c1150525a61df83c114ed258633d896283e3196c0f8495787f633ba4a5cc4907f6363a1f4c26d04ee16e41f4494788361ba24a1c5650b25161e32585210b0d24fe1488004927b00bc1ee433b83760cec23549358a1e112a497cc2907f2309a496c5f30829227612e85770f251ea63d48b431836084468947a99a761ea467e457b809e0f7227ec43708b9086e153857b1b91084e2b284fc841f227410d820f042630d210dcc2b043634ea42ac8551855220e6af8d5d07f630ba27ec4fd07b921566a783fb1aa11ac622083d684b3096442a457b8af61cc226bc21b0432084c67b403991061ac426b8a6a800300e401b800090bf0f3c22d46ef8dde35f23d1c5250ead167e2328abc898f167c52d8a51098e299a2cfc7a30b3e132455847a3951e2a62377cc3f07f636122a2c3c1120a289a110c6ef04410dfe3d18bd1079e143c2e08a0510be01241bf85450d45205640a8521107d24ae1b382830e6e076c3d982f301f6229a494c4e31a89228603a8071014a02b415e827285f31824244428383b6171417c82830c562282141c1db0e6e0be4141862b07350f465e8854507a22d22458c3cf0f5d229e1e5882a9137073c525489590560bca442c2a91161203e15588848197203c06587549103277c102483b83e623d23c3c2111ab51d360e781cb10b905060a083b10705136605c84d88e43197c41d468f81721a3a06cc3630e99005e06c801683ef07dc0f347058cbe1c82174c63705d1041e06b810689b3010c382430f854a0c3a0bdc0c302f504d609a878689a316e45e3446788ce226a080c88109a103ce079810088cf225423384d9114d1dbe056876e850f197c143492782720fc23bac77504b20d7248ec94b125d04061b4844705f60404415432d865a0c944b344ad88ca12b2159c2b304dd23fe38387131bc9042e1b5810a91ef02cc3bc48f19922337c0a58cf291df272c70342b3856609ca472c51915b1238e22c80b483cb00c400f81e4919b045402f48cb913200ca1c2c385070e02d245fc50f07a210241c183c90bc50f4628784710d06178c1e883969147152c45148bb8a5e064c1f848a38c5215242f18408913326ac2044897832a02d2449c36314e9220e358851b0a3e29620b7c08b0a2605ba185c88312a6220c185899e910723fc1b8892b12d518d613981b90092079a2f2c7311b9d0a1e2f286350a220d94143475b8eb609b2438c0ff17a9) (ReplayFast.packedGroup 6 0x2dc054869f0d423a4c3138e81001e05cc03e8d45025a327c0688d470076025c69f85fb0aee2e7c3de85ef073e350c2cc842d089e104a01dcc2300aa00dc0348b050d7a124c027817b00da34f469a808119f2298c01d842b028e052c6ef89ad19ad02062a3856508562eac126808081a3308c01b80d1160a013c2fd845b0856298c0408cf9049a09442b28bab1a69034603e8d45096202f203ec3ff07fa34fc04b8d40801f003c066811e801f0334675817300fa05c46a1800f01a105c60668ceb007e35240b986d300f9003e0668ceb02e602dc0678d370192320c611812d193e1a94281869f00aa029c007827f04f634f469a8171033e051c0a58cd701b626120b8c0cf1a6e03341ce8cea825b1a94281814f0db501f66a086a50a061a7c5cb803f1a92308c02a80cd19d6032464180cf1a6e02dc03e844d0d7a350c09684a1197e1a443ff8cd6825b38040978d3d19ae0e5438c407d8d3e391c749806902f601b469e8d3500fa12847008d470fc232fa03ec3e50de62a8c1cf8d3f1a8610d4542403f984603246418037016e04b403e8b0500ca01f46a08455007e351c0678d370502308c02a80c9190601a40668ceb016e1a7c0b8865902ee335a03ec07d1a8a00fc068cd470962169a01fc0cf1a6e0a0461180550192320c03480cd19d602dc22b817d1d62196474086df01a2327c0a7803f0552067a068c0cd19d605f40648c8300d2308c22b80cf1a6e0a0403e8d45025a34fc02a83311d26065c582820b014a2e8c5d2804d197e069c25084af09662e1c0dc80d100660ebc0cd8730834f2e8c5d28dc9054e09741d885730337350c1768745049a383a0cbc6f1184501f60968d3f019e34dc1408c2300aa0324641803700d2033467580b707fe2f0434f807d1a8e115c0be865880fb02dc06780c919060334675812d1a7e308c01b83ff1782082c35285030d423a0474980551a6e02a45d18ba502e2335c0a5817709b21a3c03f807d033e0cc46a18d35085609341ca845509ee090c69e8d4106a21a520b8c69f019e34dc1408c2300aa03246418069019a33ac05b819708a2350c27d8dd6825b033c69b8281184601540648c83006e01a40668ceb016e04b46a0845502e235141fe8bc10d3e065e0b9865882e304b46a08455019e34dc1408c2300aa03246418069019a33ac05b8171032e3ac4740820b02df014401b856502de07941268081007e10ac64f84930a8d065e0668ceb02fa169c6a34171819a33ac0b8817382f232fa0b8c12d1a8211540678d370502172461180550192320c03480b71d623a040648c83019a33ac06780a504161594028816f005e161c26f859282df0f6c283842b16f2327a096c0cf1a6e0a040648c8300d2033467580a517462e941d387671baa12840968bbf095e351c65f8457170e082c06881b90a4504b63b384a1074e37546dc80cf1a6e0a040648c8300d203346758ba3174a04b465f816f08a2350c21a8db50842139466b845b0d6a16243948c9e82df12841d380a5170e082c06884b70a4504b661180cd19d6351425080cf1a6e0a0402a80c9190601a405b80a71a8e14cc22b817d0d7204b40a3814b09ca223c66b40ed8a9a2b12065c6571ad5022e338808880e318cc1b5808b00e21fd40b780db0196174c5e58393115a02cc125868280e3144c1b5863303e201c2065c0cb0a820e6c1ea88410eaa00ca065c3cb083501c603880f7050501c603881730b4603b42c780ca80e3144c1b585c30c6601dc03884cf02e21812076c08b0a260dac2b2884101da066a0b9c08b0a260dac319802f0796160c4378ddb076a065c0d3865f0c362fd40b98db709862294087822d04560d7c1944021804a0082276ca4f0e0e1da474684ed0dd21dfa159c9ef0565068e155843f0392068a17cc5d705f1173621a845a8a8f15941eb448d85960c02149c2cb0525082610487a8884313ec21042b1806e02e4158440b874610b4158c1b1081601fa14ac48d07b9012e2728528806b00d442d81cf10c900d642d88c4804315041cd863306c600d411d8781128e040416c86b70b9a0d742f582b10a8d002e2e18541004a08ec01082950016012a4dec1f3063e10fc1548ba693730aac0f98ba7087d26c652f867f13cd201640284ba93472674344896683d30d8c11d81e8927b34f43c3c787186d21060ee81d50065000600080648e9b0b641ad455b8e8635aa070c62f0372038442044bb8e9a23cc0e4888888eb12fc25d84751bad082e105855a848f02241234925987a31042738c0a896b12d46e7490b944a1f1e33e8a3a82a31f1c0a8488592162e2c57c481b8a7215ba25bc4b7096a06e205ec577054d01b605e806c8f9b2f6c13287bf0f991f865cb8e470956114c5f58b7e88731d0c6b74437886e10e23a1c743198e129466142099036221449282090fc212a46014925983212a46004885968a085c1088b46901f02cc407481b910a12a465c881b1809203e05382bc8ddf1bbc4078a1084d306ec180829d0f39005632f838b002a10140d6830b04d10a4e18082930f3924560dd8bb904d9242600d893c910b1f8468746ef855e221208acb690ddd02d605a818d022924066458bfd07f6322202dc05500b630ea466c45708aa361a3efccab17fe0fec65447259362345a35ecd4108a6351a341c71b161504de5f781368c270e0c1e685e28683)))) (q (q (q (ReplayFast.packedGroup 6 0x34c0008d431a8211340328ceb00da34fa03cc0650e9633aa036cb0501ba351c0c78b57008a1bcc39e873f1ba21a9c04c896c80d710ac0364069889204143db403f8c0e17ec01f40658332004c08b405789421d9a01ec8bb0a5100de2c684e280030004675805700d900060008c8308760c62000c03d094201e403480af0026327c0078c23017200dc0a68cd700020ebc258825b1a8e32fc13c80d3030e208422b8b9f1a91000661184a100ca34fc0098c9f1a822c14000869f1c8e2e5c37980a100d500de61180b90026327c0328d3f008a01fc582816f006d01fe01e8013193e019469f8045015e0c64258842b1a8e01fc3a88080807b019401e825d160900f60098065193e00f466b814d184634fc022803708560c6201ec0690026327c65f80d31246351c0c3875304f209746a086bd095600f441040dd96fe12ac366873f0de502be009811c812710d436340818026327c2508bc3197d0196007843508b9015e0098c9f0876019464186ad0d5e3944281809319ae015c040825c812702ec0098c9f029e05dc36e81a080af004c64f8057032613ec29580818942295465f40579a82004c64f8d4702fa015a035c96d197d01960098c9f085610ec5bc8c8280af32fc255896c809f052c205403f9a920a0469b403d8172308a01bc6f101721c02009c04f007e013c06e803702ba00f40098b0501e6163426f82a6807b00dc69f800f08560a7c0b78c828027013c0ae8cbf01ba137c4d880131492269c41b4013806e34fc250801307420202009c013009e128407d8c23006e34fc01e80bf00ca1a84280869f0c4e057426280e7078a119424387570ec6015c6a0825d1a8601ac66b80af012600e42278b80812735045d18ba51a8e2034364857280d7189c5cb84990362190c5404057809e308c01b8d3f007a02fc032869f0c4e004c06e87e11a8e2f74272850b0dfe2bd46a1812f0832335c4d0806b01ae06ac02b401382ba003c0278c23017e00dc69f803d01ba004c43f84df197e05e46e48d41160a01944d8869f0956024c3138d4708ba10ac2978bdd0326139466b8b2f0dfe052c6a1843b190505760cc8c23017e05740b4816b17462e940b8415d82ba00dc69f8c23007a051c06e800f19062ce40b7807f0d5a3a4c3788b0501e6163422e87bd0a26112a0aecba3174a057c0ae81718d9e03ca0b7c00f085610b44e589df0fe2350a06ec3b701e6013c009811119d632fc61180bf09c6128401b800f17462e9458284b10bf6181c22e803b1a8e352469b80dd08ae0a044dd8cd702e205bc07d80ae82e3144c0ae86ce82df2ec410540f3801e118205bc2c311fe1842027c0371a7e351461183ff076e013c5078154809f351c5078d45006e34fc6118cbf07fe129c4d84037816e350401b804f1a8a05bc6a384a501e505be027803702ab1d2c08f404f809e004c01b800f09c602f62c78460809f02dc6a08155086a350c1d284451906110c220842b002600dc61184e3017a013c5d18ba50af605bc6a386510cde09ac1758103028e05741588cd682df004c2bd83ab02aa10d401b84e317ba14bc0c9877282ab004c01b84e3025b0f5c083c58f08b500de007845d020e128405b8d410026137c01b803f822233aa01bc445190610d46a1844d074a00dc1f585690b2a164c303803e806f308c05c80370856013c39c8e8103ea01fc12681470296084c66b87cd0415041e25080b71a823514611806d088a10d4641807d1a8502f605b8d410026036c6ef8cbf19ae041c25086911ba204b46a28c230d4a0ff437880bc825b32fc06d8cd7020e128434886c51d02004c6ef842b022233ac61180bf088a1cd464141078026242465f80b71a822e8c5d281071a8a138c328855f1181041e25480f393620ff461140b7809e004c5d18ba50d3602dc07980dd1b7214fc34088c10c8a046c49440f3809e1a6c1d383d90daa1db44958dcb0b1616243a482b91a6d02de009804f074e1a6c05b84cf0b12372a05bc013009e1a6c1d383d9016e01c43da83a701e633e46a28db90b16119c0e4889e816f004c02783a707b2051c05b8cd7177e04446a38c23197e33ac05f81070f6a1abc2158cf9030202f62228c82816f004c027869b074e0f642e08ba3174a036c05b8d45025a02f4081412d80e6150c1d3882b10fa1d9a05bc00f016e0346262811e817b144c63940b782aa2f5a040cd41074609746a14013802601b6007845c8027003c5d18ba5002604340368d410102013c2488443079e1d9c6ea846109aa038c361809b8c0e082a040cba3174a14c430f862d08da326a03ec3fd00f901b60368013023d01b60098d4500da111421a8c831a86308c65f83fd095201f604d86f080db351469f8531051211b46e2818b1a8e335c65f84a7067e1b9a009c42b092634fc6118481001e03fc08884dd19d6004c5828dc9054e11842c486070dd6082a009c0bf007a019434f86a1172e140441183c51a820e7c0098dc909421a3465f4055979e1f6a01fc565041500ee25984af0bc9003e05b8ba3174a033c06480cd1a6e320c6758c2300d200dc02a803f1a92003c10b806519f205cc03e820f0bf600ec6a08b0502de1b2c7408d350b9a09ec6a1844d1d6100ee01f8d49019e308c0648c83001e17ec01b80b700ca01f410780bd0aee137c2ca400f807e352461180cd19d6032464180cf1a6e) (ReplayFast.packedGroup 6 0x6ae0548460835326dc27841a7846206f42fe874e82b711b43dc87aa811f023404780e302b506862b183df03c5013e2b2891e806f013c01b8916809f073c027419f8c82149424f856f08c60f820b9c32102e5067668f8d63042e31020cdc781129d0666221845a804f009c58b419790aa24bc1ff83fd1a99065655d8995154a29c423284c9064208d20c9c85101d22a92063c0c71085063e46b80e91021043633f8a0c80df04341bf83cf0b8203f4144806e809f072445740438086013a0c5c983175e09620c3c36703b60bca0c0c2af055222f20bdc1f301d905e62a0881d0a8a32641594027805a009c45f890882e70b0c34c41718a721c9c0e78afc81db0aa40e580ec82df22c4007416b81d205a60e782e7051a0be43874167839e294a0b2c50f093500060008416816f0c7c05b406586d601920afc321137105761d5829482b32ed448a412b8c3a04aa0abc6e50509055610a8ad48293085419641378c2e1272097c66d12ad04ae30a862282470144109411d8cfe254a089c95b0cfe263a079c215161e256c19388d481bb1b241aa40d9839209f441c40c781d21762062c3351221030632b8c2e8173073c15481d1044102be19a8b0080030004718409993de031a04bc2c90f41022e32f80ae810f30b46ab82171a0502066b28d21042e310a01ac2050386132a001c12509d9000604385bd0a16197405780030116078c11f8001012200d2000c003010e197428585bd015e022c0f18001006b159401a40018a16197400180870b7a02bc0f18633047e383c03b86750ac216242c7800105a21aec2d3852f11ee0202000c1370eda2ed419b8973133e07cc0004081870a132a01ac0490895004e10687f880071fdc32e850b0b7a02bc043809701b2022404080350832024433a80030182004c0488b6701322c0c21d80b88133026406286210c8a17f41ad40c58b1a2ad2001c0870006197428585bd015e2012060c50b0b7a197405780871009014e21488c7039224c2001c5bd0a16197404b80d9006a02bc04884190cea02040018013899611641c240038026000c2de850b0cba025c06c8035015e024420c8675013219bc5b38087011202044718b030bf6181c15183450a5e031431780b90b1a126c2a88de9003a040c02940b98eda04dc19b80b913ba339a05cc80310a621345b9881680a705240f74013887600d2001c09701b2197401a850b0b7a02bc04884190cea02640ca84cb16ce02cc1ad8621000a0b5c043808901021d343df8527031e05d4272842b087610d412e87af04160cdc029858d0bea02e407986d717e2004c06180030182335465d812b1a45004e6688013029631da001c6d701860e5406080031a0e2bc45cd40c198e2320463e8c6f18fe035c22a86b280070e540018251158e21aa05cc805199a33846748cb319ca338c63a825102ad014e0898052806b025c040850b006a116405981390172225c1f940818b7a142c0604035812e03642de80870112142c22c88e301ba04740d485e9011219740578a01069200d40fe8607054500d62f4858d0eda04dc19b803519ce3454301894b0101047604b865d0a1616f405780870f3219bc2dd8137066e1db401a8b8e81bb197428585bd14020374082c619069a19ba06ec50b0b7a021c04b80d90cba238c06e8a01011217ec30385930c621e641a482a3020a080c55a801d08de1a8c376844a820b142c500865d0f320d24199831481e71fac195819d0975037630f83ef018a14ba06cc5bd0a16107448683e706ee04e406c40c180322b2448d40b98272209c49340a1821a232a04cc6670c32376204bc0c10cce025c20e850b0b7a028404c8b67010e109c32e80af017202cc29387bf048a070432e80f30b260b4c06e40f38ca2194c0aa40b98cba142c2de80c10696199c04b841d014202645b38419017208f429780c50c5e1544072c58d0b45037619b820a818b192c32385928183197428585bd012e107404380a10cde186414c823d01320d6405cc07511c502be31b8b3e8133197404c83f6814319741a784fb0cde18dc04840998122185c59f40978b7a142c32e89390cde0d2c1a3834f0ee611bc23d80990896025c1ee40998a16021c2de89390e421974337834f068e0d2c22c808d012f00742fd87730c52142c1f9865d051e2cb40598122810f142c1b1865d0f32168a02fc31100bd02065238adf033a216203fc21512c901e610a867d12cd01be718893480db0c7408e406b8d122672034c36101ca0a4a032c08704e5015e2648232807f310c1088d64807329ec621403783962182009ccd119ee340468581af1971003e61180011a8601bc0098c9f001e00dc25080391a8e113c65f846101a6061c01f86071042030469b4039806e01b400984b1023900de0328ceb006e00e43a58d46806f01b46e483b1054e015c69f8c2300ca33ac009800f07fe351418c8461171a00da01cc06d1b92007c0098c9f18460194675800f17462e9401c888b0de203046418d3702ce01a40b28267018900e60008d43089e01ac02b8d3f07461a7c313841109ca00e202bc06d00ae32fc03680011a86025c6a4845100fe308a036c07900da308c65f80011a863504226807f80ca33ac0078ba3174a1174211844508821b3c01f8c83017226ec66b815917ad01e665f8d41094212ac03c8d4680db004c64f8c23197e)) (q (ReplayFast.packedGroup 6 0xd4c553425b88de027a12cc2a912c504260848118813316e4137809904e909562ce81e684a72f3c423425187de027a127c67f15c107de375816d03ed092e1de89f8848b13244fc4233892215ea0bdc86711be23f40bd8932845b35fc6bd84e719b1089e334828a807724e401d404f9272013a0e8c93903a1037649c80dc80bf24e402f40e19272038210cc9390969084e49c843680ab24e402a4207927210c20fec93907d107ee49c893e83d724e434941e99272155a0efc939193504ee49c813a83b324e416d41d392722f2a0e0c939156906e649c86ec834724e44604195927207aa0c9c9390f35063e49c8432831324e47054005927200120c2c939038105f649c894482ef24e4113417592721b3a0b6c9390371053e49c862e80df0f44037414d913a0a9a0a5c50b013d0516143845a827f24e42074137877e27e2093c93904e1046e1fe89f8822b0ffc4fc410d8a720a3207fc18f12e9037e066878e80cf062403340bd878227e203ac67700a5009603a8363004a008203dc07b034502d616b879081630954119824f190d01262b08048815702ac2974097812e24ca056c10d1575025e0c98194812b0d942f3408380ae37d202cc83b11a50126319860e802f05f400b404182fa0162015c76105560abc448401f93f20cbc10a802b003e010415f8083012e29b43ef8049120205340a78095133211da04bc083057e00ac10a801f022a08ac02082c905e2013407f80ef022202b423b80b1016a1dbc05e84e30c920c5c27c81b302920ba43918137027e02540a582611201020e15f802b042a007c08a822b00820b2404b82f1009a03fc077811108ee02b405880b50ede0e1c05e84e30a5e1924282831709f21e7c22d81b302920ba4441842b0e4604dc061817708c2032448080830b1605b2041c17d00b609340f480830be21aa458388cd170502f61648637030a24ec0d9814909d22692056c0ef01fe01341648637015a02a44248461102a141449d84e2816b03fc02680b10ede385444b838f091614143d684e30cc206cc06f40b186261ccc4e34097857e00ac10a801f022a1f0c5b6847710c638ec18987330169025666d8cd907f6302a020c02b05920bcc3358041012e2d7c1e3858902550106015801f042a0b241798367088e081c351890100821e9c08a811108ee02ec02d82650c92137c39783171c0238543888095053a118422e888304660e3c2fd842b02ea2c1c46688b6812f00ac00f821505920bcc1b38447040e1a8c3d388710e4a19b4332866b0b26165c30387331062220c3b781fb0aea084c22582170eda250461c408981620802017cc990bda17cc093829a80570b24197802b0c921934044802f012e3854015864d0c92193c15f836713ca2e44197821512861db44388dfb09c6046c4f5409780561934324864f057e0cbc10a83130386025c1b389430eda2f544388dfb09c6046c68e8d591242094c3bb8c8c816b0afc0888bd510c6271a04bc32f0056193432482c90113250c179402f80561924326832f12860992015c32f059218dc39783170ede00ac32f836104ca09ac0d9857880571cbc19782c9062e0a7431b82151c2a38ec08b822b01fe0c3405e85a2803f02241d983b1003e00bc0158031059218dc10a832f0456077c40a82a681130cbc5d682c90c6e08546e48dcb0456022404b876f016a38540a287c30d260134314870503660c5a05ac1d31b96372410a822b012e1dbc31b82c90b0207f42c2887d016a047a0e9cdc90592244a0c5c3410c2610220a4c62b0a92268417a412390c6045a03cc07906ce22540e9883c80f30d9c0ec89b480db11cc52240578686015c2d140698716198c034405780f20524310831d00da0bcc10a858d1162194432389f90fae186c0578057045a0a9c10c818b00ba048a116c215063a0e2c331822d023e218c24642198316065e22085468317065c17f88a680db05243288079042a188418e806d0fae1634178809b040a054e431811e82931fdc501858d00ae0c8c485831d06be137c02b832315a2015c03c80af064613fc02b89f90bc21e8c513407980ae01e43fb83250646085418e88f311f6239c47e86310b1a275c31e88f511da07cc29c83e30bc21dc43c4878d10ba1df43ac869d0b7e054c4748a2711d61384287878b054e0e2c47082c706f6101c18484a31b1d047633f899c80af015c10a811d12d501fe132818b0f39015e10a807900ae237c02b807f048a08544ce858f042a01fc02b898f015e25e4269831d048a26742c689951326275c1e0821912fd015e03f8245042a0c740a480af0cfa262c2ec858d131218e42c7898713ae0f044bd853500ad052603c8bd901e501fe03f8679029201fa057c4e1015e03fc30f8621081219b43f34245842a1a1c4274079848a0c841938078848b0b74079424388d21f6211fc67d132508f63ca851b0a3e25ea04fc2c10cfa027a052c0a5015a0af211ac0c1186905be1b3833502dd08ce12a830f04a63422116c78f023d08861318baa84372b3c0f98986807700ec10d4179838626ac1014021847600840bc42138c9a18dc4608703006507d621d80c908b905f63e887c90cfe1f8a0bbc17702fa33720f8c2cb04d101d603a8077015a1bd20f2c3a70e51074631a826e836300cc16c8b62835f01dc41f408988f20b5410a85a104561612011c0230111) (ReplayFast.packedGroup 6 0xc2c29c88dd017a1194242875d0ace16a42d6855905ae083440d407f8cee358a03dc2ab04b101a6034807b188e04546c7407b85920b4462440699b1a311408d8d8a80bb30dc6ba811b022a35cc2e38d70808f0aac15481628087168c4eb85a3018a00ec02180ef028602bc140801f0716011c2d1826f009e125c5dc82910062191415e8004808f012c01d801f01aa0a5c48780570a32337409288008087168c062803b003e0bec17b866d06ce18b416789d70086011c025806900ba0a5c48780570a320672034c7bf1732045a02ec01f00760e2c027c057186e345410b8d5a808f027c3a5811680872b0c08b4041825a168a01dc5a30596197c023865109be077c2d18043008e195c3e18111003e0b2c1b0865f05e6194402781f100ae003c3d8803b0f8a06dc1ac89cb134201741098295124a0b440b2403b8b46011c32f82cb06c2195c17987c30ca2013c02b8043022237f400f81f1001e1314364805d007601a43ce82bb123201fc60380c1187630dc25580c308a60102034c5a3008e195c3e180ef1bfa0d8432f801f0cc60984175845d011e052c0ba405d803e332c61c8ced1afe35e425580bf08a608440208d5d00d235c2021c5a3008e195c3e1811101de137c00f82cb06c2197c1798651009e07c402b800f0f62053c0b681eb029215843058df1040e01ec2c8805d0bf610340978a790086098449e808b16e230e2045c5a30cae003c262803b00fe301c06080390606257a03fc00f05a22cda021c5a30cae13141518925045a0b4401d8d831b0e322c0218cda80fb063c22d40478b460d8416587b10cbe007c05783350fce37f407d80ef05e6011c0ed81d70d0a15942b185610636054c3bc814d15b6168c1af83b9053606bc15f40478b460cd41af85a306c20b2c3f387b1066a0bcc00f8dfd02a60c040da89a101f60884057808b032e011a03dc2cb06c20bcc00f806900fd011e2d186450c8e047c0668046807700ec607404f8926013a01dc5a305a200ec133407783c60ae43f787a904121bbc01b8d1118ee01f460940198a1e01ec288807711de006203bc5110a1e123c03b407b8b4602bc2d7828d0a22143c00880a1009602e40aa8a230b1e01ea0aac5a300222b44146850f0a320b1c22d858d0b1e0a9c517826b1b3502e634580b881eb34ac698811b183902e62d18011051a012c05785af0a1e0d0c2c6858f1102086c0f1832b09d633fa03dc887153628a441689f500f6256a050c0a10686168c05785110b5e0a3428780110b1a0a9c0f7815502f602e40b8853910ea259c07a897081730554214804b0aa6078c0ad80b91a56046c69840a18b4602bc2d783430b1a006e54d867d0cfe28940b8895a8033006424a811880330e0c298838d0df6006400d4047854e13f41dc401b8b46006c150866d0cd21b4413b80af0d2d006e08385a28033226400e8019003602840c880470719064644c8511003a006400d80a1092a01de4778118808f013402386d1044d01ce039807682fb0a340be412984b60bb204cc28d04b60262090c0b30a5d000e0908003029504862a0839b149e000c383829f1d1a0fd411182390efe048417a82ad052600ca04cc099025105f619c82ac82cb361c66d84e71b05056e056851f11c904a620b82ac811f0d84165808e81fb35c4071c2d11ae5004600885a281b71ca41c1409981b6105c19c408f83222ca46ec40118022136c32387c102b50046236864709b6004424d8165051a0c1425e401188da136c17f857d09b62344057817d05fe094c07880fd08da03e432383ed097a023c0088129032620a2047c46d0c8e136c25e88d1015e05f417f825307da178c07880fd0a42038c07c82f903620e2c4aa8055030a026404782b305060a3438f88290b8a10f413a408f81c602cc053880f011e07f2141c2b3051a0a0a17fc8d10b2105f646880af100a02bc46881e30452191c26d846d097a12fc0be82ff105214c4146830593960aca17fc46d01f202bc46881e5092a10d40b2844309162b6c141834d06d90be62d785a280ef01dc15642f5852a0a6c15642f18cfe2142082c65f051a041415642ed851a0942175c66308c10ba612d828d08110b8e574867f146d0b6e5a2811b0f51024614f809085af100c4fc42d3880227e2168c3fb13f1018603089f880c7018c4fc42c987f227e2163c4cd13f10b0626989f8857f139428a42bd89ca11fa159c4e50a590ac627288b8828713940a1409f87ee027a157c3f3013d0ab61f8809e85470ab404f429f883a027a09cc139013d0a6e20f809e853313cc04f429588f6027a149c47d013d0a3e286809e851b142404f42198cba027a0bec17d0431060e02b8182804b16d401241498a96052206cc05701b1021e02b8086843b015c10e40ed8b1e1b1a041c641010502ee02b80ec808702ec021405f80be17f2145c05710f50a2602b8304850b015c3f2421f80ae087a119c3ab0465073602b81cc850714bc50d852c8503015c115401380ae004a13fc057110901560038054831b06343ad427d80ae0b8a06ec65f01b909ee02b87868143143c050408180ae020202fc29d00bd09ce10a8c0684e3015c268426f80ae1daa135c3e313f102e60bd88c9017228ea063c0c71535025e33e809684d327e414b830b11ba2df43a3426799de195c67842658d162b4212ac16d04a9098e2df838084c3))) (q (q (ReplayFast.packedGroup 6 0x29e01d83cf0b21026600f8a9105822aca04ac14d0686181c07580fb041e2ed4138406f8cf628ea01dc03b187604546bc403b8592046c61c4029810a1d7c47e4023806200a400e8094803f09142ec4001814e00c401680d501ee0004011866b0b6a16dc05a80c5003e2ca2011c02301aa0004120801d005200b41128959015224b201ac31d0286051406581388047035400085b30bf60402000c0f70022033c06a803b006225646e580a7015200b4014801d0206026401187f7050e00040f1852f02522ca401a88e307b620140a4402381aa040c011811f01ee01bc22d411f92b21642081c0f705f2198a07bc0d500760334016801d01ee0d940814101805a00a400e82250482105207bc34300621fdc30080c9019a033c06a803b0cbe029c054802d003a2b6c13180f702021fcc12082471652047c14c818481ef03dc331411f820e047a081c1030231035606a80f781f6053a065c2d10195035648180a5006225646e5859101520814053838912aa00b406a813d05620a3c09681e3026a263403480cf121e237416087a881ab25642c880a701ee256405483890062372c0668459019203b40348269018a049406a40f7806225646e580f708e9053e06e80ea829b023c07287fc81ab0a5c06a8b89017e23c4163890e82931fbc3d4811b0592305a0a2c2c9022a30ca0a1cc311ace046c6b440bf8a32147c05f40558aca01520a0c8dd017a1d1a076c0ed0b4504e611a85a28197032c2d1412f89ae168a096c5a50b45049e2ed85a281f303e42d14125884a168a088ca0f0b45043626f85a2820f194c2d141058ca2168a07dc6490b4503de32385a281df195c2d140eb86be168a044c189011103862d181b3009a2ed404486490345037619985a281b72ae428d8aae81af15945dd4095812a008a069c17f0d22035c5c940c58032096c06d82e880ef168c16a802d0c92080418b40338b46138400c83630b860f44450818b003a075401940278b460864146825b00e60314013807701a20ba41c18899014a03c406980e10c8a228c12a819307920ea409482ad01ba0a84368826c81c3168c062802700ee0a34069836304322ddc2c840d3851a096c062802700ee0344174838301e205f421a8740815f168c32285a30716015c329800f04f61d1c48e810d1535026616c82370e9d01de2d184e1051a096c039818b0087168c146825b07060f345a4889905d2170c2c781d50b1600cc04c854f0472130464c8bf680670d8c4b440278b460a3412d80730432009c2c7802b057213841748383113203c41e68033015e168c270801100ae01dc02140af80221d9a03bc5a30b1e01dc61a8c33180a12a442240778b4601dc08d85650ca606243d440778b46159432981891689010e2d18c2f0b16358405c811b1abd009e2d180a5018a0344146825b0706009c174801101a62c2439486c703ca1d041d6817d09ea010c10c8319015e047a021c04300ed034e070829f01a50386068828d04b60e0c013812902fa0ab409c80e081c7304c08d8d0e81c3004429740d3976e034627085a2818b168c12d80f88187168c2d986c08183078c029802b0572344a05fc5a30686163c56b80a5153602fc06083bb026e29fc28784e10b5e16341c1898f15b2118c5a040c18b4602fc0088ab7014a2a6c1a1858f15ae16bc2c6898f15b2059c124826b03e61e2440d40bf8b46029454d84ef0686163c56b85d9017a02fc0e7816b1096049c53f83c30f061e142eb85ff14960b7c4c7860d0c920ccc3cb8484817f168c1a1858f15ae176405e80a5153619542d1858f15ae28b40a8858d15b102e600c80110b8e0502042c67f010902be2d1825b0c02194c082814e814b168c19a800481432a2457c409f854e01e2046c057017a05a2045c9051bc101e668c8d1705a23052022c2c505862542021c45f03fd007e09f8144802718040cc4005803e015c2d18043002601141158c3700f219140458bbd03fe00142c582cd05ee08cc6b8857f01c5022e2d180790b1a01140098043001e1e7c13d407980860814007804500261c6c13d4043808a010a023c9d70b45011601d838a808700ec2d18045015e010c05980a90026011c6ba84df024211842d18013186e163c2c682a71ae60b446b883d712122dac21a813d055d011e022886301a101162d18013008a35dc4eb8120808b168c3eb862b0c4218b4021828f1222086405480130a2e094404f80e11ae21f3c00980f7194e011428b814705ba011c5498cc901a603ac35f8d730d8a2dfa023c5a30fae188431684df0f7a12e2021c5a30166004c1598079011a011c6bb804313ae022a023c04706c20e2a021c08d001e2ed4021408d8b4602a43e7408b83e6056a03cc5a313ae01e2023c5a307160e64165804680f3168c05982b3002608f46bb838b0f860b2c1b080478f8a37f40778b288027007c2d1808b0b16168c023808b0b1e00ec02b891d011a029415c84c100f2076c3d9816f074e004a046c5a30076243c05788dd0582011c02b80a103da06ec4588bb5040a080c0b7836901520074434808d016102862d18057001e083c10884df06160a9c6af408f8b16168a023c08b008e1ecc0c3873707a6023a023c5a30116163c01d8057057221a40238c2e811f168c083808b8b4600ec04587c11239022e2d189d70b4600ec3a380af052e18fc48782c70ad2) (ReplayFast.packedGroup 6 0x306201fc1c511b60784027819a8073007c4b14017814a19fc00b85d111f217544cd85c90fee23cc3dd82fd0c7215a402c803910ba153c03f820307160214470828900621c5c6a585ad1036046c61240398fee0bf42b4824d050a1dc40e581e304d60b4408d8ad10062004467e8d27131a080a00bc67f002e2d0401880170586118c01c85d9003210241c180e707762d343c285ff007d00e60208031002e14e42328ad100ae15ac0cf877b00722d3202bc539017a15543c187850b9e175c2ff806109060b4a023c1f900c500e600880bd0bb1005e2ea85d10b92005c33f8047146628c42d9824d05860b7417e85690062078c25d803903e61c343838e8f0e26087c10e8083054a1d1c080809d04060b6a023c67f002e093417e85d50ba215a42e487f7147a11ac3c985b5044608c4202843f0e1a1c1c74787690e263a3419e89af020200c415c800f0f7a07cc0e4821f0106176433b872d05b60a7c0238108802f17542e885dd0b9219fc2b480170fee28f4446846b004a088c03689af0dc62ab4041401785ba0bf40f982c30c7215a451987cb146222242a7820300fe26a43a3828902e61c54384871d00c6073402b833d1db6071c111822f02fe207437b8537002e1e9203fc5b30cb61e041b1823b006a18a4315861d0eea074202bc88914620bf403181c5006a0e2c3a38cc0806b29a44498781047621e4315835c800b00d4002400380ae000a03dc057035101e602b87dc80ef069c002407580ae230a033c05702d5019602b813080c7015c525406180ae1c2a02fc05715dd017602b812680b7015c1be405382760012027c0570ff501360de800480930bbc00240478ce60012020c107000900fe02b82e08077015c173403980ae0b7a01bc057060d00c60778004805f043c002402d81ca108a015c55b08721d0c403402380320e5a00fc0dd0009003e00282b901a2003c00f8023005600d2011c85f014a201405286ab001e008c015c67b0055008e00f80d10572038c689401f80221d9c00280d101ba004412e80a3020e00641c1862d03bd003e5f08a29000a037408e86fd014a2a6c0688057087e1c3474782a9039219fc16180a501b23674574808f01822b9408a81a8800b256400f810d1206003c10a801f054e016c01180d10b2218042fd8607005a1ac4020898d113610ac22c8445005e082c04081c3040224dc45488cd016209e4027803100c601840028c7900ce347a002c00f042a0014029821700fd00c60078215000a305403a8c40805f003c10a822b024200e2016c00f042a008c04f85910c0e0a9c115820b005a070c0178031006e310409080ab0073225c09740378046003c2c886010bf6181c10a809f010200b410581c3054e00bc043803108ba00e461d8005006e2a6c72784ab04e500e6007801f01a20854002805304da07d42ec8377187a02f42cd8ae2806f003c10a801f013e082c0e185910456034400286770a36147401c814b006e0a74096826d031a045c03b872a8063003c10a80050192169c1368c4100a60cac28e8036805f003c10a82d1042e357a016c00f042a30e410b8d5c8047240c00780050dd603ec5e785910c0e068410a822b000e078c0118117019a00b40b681f7005e0c4c06f80650df100be10081c300ca218a016c00f1092271c3304023801e04ac07d81eb01c21982007c023001e039401d808f005a00bc22d402d800a03cc15c81e3065600b46848181145100be289836b0b8a0a0456d402d800a03cc15c81e3065622ac68440238d16007c01180d10bb1008e0078023003e043456880e5098a023c3438a33017a073c045402380ba003e01d8057001e116c3fb8881000a00b40f186eb00621fdc0028bcf13be272c6e585fb072200bc0118133009a0c6408b4031856a1172016c00f08b6220404d400f801e00ec2898281025a04fc1c580050fee078c02b8281003e00fc0f68203003a00b401881050112372c0ae803900f224744348747017612ea01fc0050fee078c04d400f807604fc01d804900ae0a040e9800f0716007c2628005057209ec105891d10d21644707856503e6372c03d81391abe0b446ae403b803e034400f810d007e1fdc047803b002a0b9422d85c1008e01260d58204808f007c002820b020a012201dc03f0fee00ea01fc057008e00fc00f84c500bd00fe01f80e7012a003c023801f098a001404b85d901fe026454d80bd01d2059c586880b10321d94135863b0959026646c80e91025025e0f98097018d02560918204807f007c262810d007e017e02f80950bb202644c380a1155d026611f87dd04c9025604685d880bf001454d405d800a03943ea403f81ca039c01dc423022d00e607e8c36803f015c00f402f801e09ec01c891c803f044400f8607005d007e0a68111003d00e6007803f007215ac59b402f812a001401787f701ca03ac30f80fb054e00ec02e888100821b1c00c889903ce082a02ec095005e0394153803b01d6187c2208435007a094402e80bf1882046c6c3405d805e039404a82a700761104075861f013210240738445077603ec3fb800500ba2ed40f18195015d0176568822b0416070c02f81590162017443683791165026607580fb01ca1fdc0028bbb131a080c105402f829a007e04a82a708b600ec0cc8435014e007c04c80ad0b22157c017836f098e172c6c4811b1885)) (q (ReplayFast.packedGroup 6 0x1764393803b01ce03a43fa8012801700142fb8591005a000c54d81cf0aba1e142ff85f90516002421585d90572078c01d80e9001621dc09f87ec801700142ec82ab04ae017467282c10349002622d800100120394512400981ca00043e34003800228bc07286d880030044501800f002e005400780091536002c001800500021fdc020803103e60bf42ec8569003201dc01285ed1aaa0914568867b000a17644198a3d00be14f40cf8706803300143fb81f30c82176433d883300da03a40b94003800a00543fb800f0b8600240f98641001617642b48a9b106a1f4c29d8a4500be09fc386870f148216ac2d685d7004a00644d985c900061e4c4fd8405049610ba00ac0050022002c54d80090bb220bc074805f0e1a16b438785d7000a176451a800103e6190400c40098016004400a800b0fee007c00480388027007c404400b8036002c009867f0fee22d200dc00f0026005e3fb807108b5004e0088a028017004c54d800f003e005c344811d000a170c0208031028e176407485690c8207cc02f80b702e61c1c3f4800b06c60084576853d093e067c2cf40198ada15c430484870592122200bc01300221b62009c0050bb22a6c07480110fee19fc00f8993058619040f9805f02e61c1c1b88713006e2b5c00285d900be1c3c2d880e900f22f4c06982c100e9003e0098a9b002e006400f800f003620240af88328037006454d89bd001e004c00f867f1031003e0028a9b003207242ec80e900761c34747801f002e003c1548d9d0cfe01aa007c005153600642ec801f002e006c007896680370724074803b0e1a16b431c80010cf6258c16181f3174209f42b8860905a2019200cc6fd002f00443fb8df3000a004c00f80110fee176454d80170c72000400c82a912ba20bc0f9843f174203a4386870f0c1216b42eb8065090e0b242b84019803e1fdc0088a9b003225740f9843f1d96087200cca9b0022007c33f80178fee005a009c01f00321bf40098a9b0032268c007c56902be003a00cc01300222a6c3fb88c7002f28d44de8992802719fc00980170fee007c4b040178022004c00ac01f12b9004e0088a031536004400980010cfe0bf43fb80151742057c29e800b147a16d403e40158fee1bf2009c67f0cf6020c38a8709087e22243fb888c8023001c00f80110026259c3458112802715a400d4011953602f429c81cf008d003e5228ae9137a233a006c67f10ad002e0b1898106ad001e2ec80058062006400680a5000a00441a180e5032a02e4003800f04b60e0c0058005025202443a0400f814a078c01880e50096201407a80bf02b62b4406d867f15a2007c4bf85df1165001e1a18005050e02940188019001a06540f180e501720044174804b100a03d40ad81190062039400f8863040a37b42fd800705b6013a006c0050cbe1fdc007810b00650026343895a800b007c0024007983e34b408d8d32800b0024003802d001a0e2c00880d1005e0ba405c800504c90026004867d0019002600489030e8d00260528029008a001c052802900220a5c016891d0c7e034401782e9039e090a003c0d1001a0024008800704c90026004804100320044052800d052e0b1c009821904b601cc17481d900aa178c0c4800b001a207c28e80268027003400882970a32012c0048119001a004414b82c717e601040528491189e015440f8d31038207ec10b857f005500260208019001a0e2c00883830c4a18b412d804b00120a5c1638519189e366416881df1b3500364878011000e0dcc568400b8a5e0adc01e40078716004401880410032001c1c186250c5a00260ef8068800f004c00887670062006402080a5071606b40ec8adb000a096c03982e901f2178c078836d02fa010c0494005809602fc6258d9302363642000c00b0002007c01880170baa17442b485c9000a1fdc4cb833b0a8216d4052800d120e0b6a002c017003e15a40038569003e000400585910012010401885c90b6602940bc80050032030c00e81e304aa097c5bd4005803e000400580a50ad2164401885c900462eec00a82110c0e0012011c5c90ad2007c000800b0b2216cc0bc801d8062181c16d4015976a078c5e7807f071601a40a08d4d0236353a005c5690b92005c00f800a800317242b48017003e0004005c09d000f19fc0b040018002071400f80170baa174400387f712c6265c19d80a511b60724439800b0716253c1ba8056800f000400f80170baa001c4c881cf014a266a003c001038a007c00b85690b92001c4ae80a50dc2153c01a82030716252402b40078002071400f8017039e001c05286e0800f15a42e4854f006a080c1c580a50052015a000c001014a17242b485d10baa005c00f8bb5006200343fb81e3000e05844c8899b003a00541dd80d701da054400c81e9129900562b48825026e02f44b78977002200645db801502ee1cea00ec991179e15a45da81e700a2209409b80bd12de22fc4bb40078fee001c5e781e30ad22ed402080310b92196c2a7807f0092014c1c58069104a008c0a0400d8062258c2c889970ac215942358223001a06d401f800503ba0aa44394001803e005c2ea85d1008200c42b480010b22265c19d804e80031fdc2b482291836013c60c823104060814026826b059200740df80010166305c0dc8157002225f202bcc470ad63092027cc110ad6) (ReplayFast.packedGroup 3 0x14a000400187f7011e0b8c001808f00021a24037400392b2000c00080070cfe0012003c0071536000c000801f00122b844ca80bd058611c40e781830e1a01ec57385671192196c1e181d3150d002633f8002800f2a6c001800b000e0024006800105e100160028aa48013002c001800f01ca0022007ca9b001b03a4046400b8db2000c00080e5049d0026344800c80072a6c00180090016003c00281cf0bb2039405e8067106604fc02d89ae801f0004485400b800a000c2ec80bd1536000c00485f7039e15743c285ff0b2200b40058005039e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28504 : (runProg 6 (evenMask 217) (s28504,get4 s28504 0) p28504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h64 h68 h75 h76 h84 h96 h100 h103 h104 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s28504 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4948,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z5611 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z6750 u68 68) u75 75),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u116 (R u104 Z2916 104) 116)⟩,⟨⟨Z270,(R Z5236 u96 96),Z270,Z270⟩,⟨(R u7 Z1139 7),Z5739,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6958,Z2136,Z2136⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z483,(R (R Z5356 u100 100) u112 112),Z483,Z483⟩,⟨Z1347,(R Z5984 u68 68),Z1347,Z1347⟩,⟨Z2344,Z7501,Z2344,Z2344⟩,Z3534⟩,⟨⟨(R u7 Z719 7),(R Z5481 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,Z6324,Z1578,Z1578⟩,⟨Z2655,Z7747,Z2655,Z2655⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4975,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 Z996 20) u52 52),(R (R Z5631 u96 96) u127 127),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R Z1919 u103 103),(R Z6807 u68 68),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z315 7),Z5262,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5777,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z7103,Z2189,Z2189⟩,Z3352⟩,⟨⟨Z599,(R Z5396 u127 127),Z599,Z599⟩,⟨(R u20 Z1396 20),Z6060,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2423,Z7530,Z2423,Z2423⟩,Z3594⟩,⟨⟨(R Z780 u12 12),(R Z5511 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),Z6408,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2744 u54 54) u61 61),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5036 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,(R (R Z5649 u96 96) u127 127),Z1067,Z1067⟩,⟨(R u104 Z1961 104),(R Z6845 u68 68),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5297 u112 112) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5821 u112 112),Z1235,Z1235⟩,⟨(R Z2240 u75 75),(R Z7218 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3415⟩,⟨⟨Z649,Z5421,Z649,Z649⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6176 u75 75),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z7590,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3656⟩,⟨⟨(R u65 Z854 65),Z5551,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z6492,Z1726,Z1726⟩,(R u126 Z2815 126),Z4392⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5199,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1108,(R (R Z5680 u100 100) u112 112),Z1108,Z1108⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112),Z6892,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z430 65),(R Z5327 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5856 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u76 Z2284 76),Z7398,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3470⟩,⟨⟨Z687,(R Z5439 u96 96),Z687,Z687⟩,⟨(R u126 Z1533 126),Z6252,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u116 Z2590 116),Z7693,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3715⟩,⟨⟨(R Z911 u84 84),(R Z5586 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1765,Z6600,Z1765,Z1765⟩,Z2850,(R (R Z4670 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4953 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z971 20),(R Z5617 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1877,(R Z6768 u68 68),Z1877,Z1877⟩,(R u57 Z2945 57)⟩,⟨⟨Z291,(R Z5241 u96 96),Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z5749 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6993,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R Z517 u12 12),(R Z5375 u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1367,(R Z6004 u68 68),Z1367,Z1367⟩,⟨(R u126 Z2380 126),Z7512,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨(R u7 Z725 7),(R Z5489 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1600 u96 96),Z6352,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u116 Z2693 116),Z7753,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4981 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5635 u96 96) u112 112),Z1032,Z1032⟩,⟨(R Z1923 u103 103),(R Z6811 u68 68),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),Z5275,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1193 20),Z5792,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2198,Z7129,Z2198,Z2198⟩,Z3372⟩,⟨⟨Z620,(R Z5400 u112 112),Z620,Z620⟩,⟨Z1407,Z6092,Z1407,Z1407⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z7543,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,Z3609⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5515 u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u65 Z1692 65),Z6420,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2766,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5040 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,(R (R Z5656 u100 100) u112 112),Z1074,Z1074⟩,⟨(R u104 Z1966 104),(R Z6852 u68 68),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5306 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1265 121),Z5833,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2244,(R Z7248 u75 75),Z2244,Z2244⟩,Z3427⟩,⟨⟨Z653,Z5425,Z653,Z653⟩,⟨Z1476,(R Z6192 u75 75),Z1476,Z1476⟩,⟨(R u121 Z2547 121),Z7596,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3666⟩,⟨⟨(R u20 Z875 20),Z5562,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1743,Z6508,Z1743,Z1743⟩,Z2825,(R (R Z4443 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5208,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R (R Z5691 u100 100) u112 112),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z6897,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3207 126)⟩,⟨⟨Z459,(R Z5341 u96 96),Z459,Z459⟩,⟨Z1316,(R Z5867 u127 127),Z1316,Z1316⟩,⟨(R (R Z2316 u46 46) u61 61),Z7402,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3501⟩,⟨⟨Z695,(R (R Z5447 u100 100) u112 112),Z695,Z695⟩,⟨(R u126 Z1545 126),Z6268,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2613,Z7708,Z2613,Z2613⟩,Z3733⟩,⟨⟨Z915,(R (R (R Z5591 u96 96) u100 100) u112 112),Z915,Z915⟩,⟨Z1790,Z6632,Z1790,Z1790⟩,Z2858,(R Z4728 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4960,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R Z5622 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1893,(R Z6793 u68 68),Z1893,Z1893⟩,(R u121 Z2949 121)⟩,⟨⟨Z296,(R (R Z5246 u96 96) u127 127),Z296,Z296⟩,⟨(R u71 Z1161 71),Z5758,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z7031,Z2171,Z2171⟩,Z3320⟩,⟨⟨(R u76 Z585 76),(R Z5381 u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1385,Z6030,Z1385,Z1385⟩,⟨(R u126 Z2393 126),Z7516,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R u71 Z745 71),Z5495,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6364,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7779,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4987 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R Z5639 u96 96),Z1049,Z1049⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6831 u68 68),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z328 71),Z5282,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1206,(R Z5798 u112 112),Z1206,Z1206⟩,⟨Z2220,(R Z7174 u75 75),Z2220,Z2220⟩,Z3378⟩,⟨⟨Z629,(R Z5407 u127 127),Z629,Z629⟩,⟨Z1424,Z6112,Z1424,Z1424⟩,⟨(R (R Z2453 u103 103) u127 127),Z7561,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3620⟩,⟨⟨(R u1 Z823 1),(R Z5519 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z6440,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2771,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5050 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5668 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z6884 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z3105 116)⟩,⟨⟨Z387,(R Z5312 u127 127),Z387,Z387⟩,⟨(R u121 Z1274 121),(R Z5839 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z7309,Z2250,Z2250⟩,Z3443⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5430 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1484,(R Z6208 u75 75),Z1484,Z1484⟩,⟨Z2556,Z7614,Z2556,Z2556⟩,Z3675⟩,⟨⟨Z882,(R Z5570 u112 112),Z882,Z882⟩,⟨Z1756,Z6536,Z1756,Z1756⟩,Z2830,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5216,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R (R Z5701 u100 100) u127 127),Z1125,Z1125⟩,⟨(R u121 Z2117 121),Z6918,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u76 Z470 76),(R (R Z5345 u96 96) u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1331,(R Z5872 u127 127),Z1331,Z1331⟩,⟨Z2326,Z7470,Z2326,Z2326⟩,Z3512⟩,⟨⟨Z703,(R Z5463 u127 127),Z703,Z703⟩,⟨Z1554,Z6292,Z1554,Z1554⟩,⟨(R Z2638 u52 52),Z7733,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3750⟩,⟨⟨(R u20 Z922 20),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6672,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R Z2875 u103 103) u127 127),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4965 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z984 20),(R Z5627 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1902,(R Z6799 u68 68),Z1902,Z1902⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z304 7),(R Z5252 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5770 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z7087,Z2185,Z2185⟩,Z3325⟩,⟨⟨(R u76 (R (R Z594 u68 68) u75 75) 76),Z5386,(R u76 (R (R Z594 u68 68) u75 75) 76),(R u76 (R (R Z594 u68 68) u75 75) 76)⟩,⟨(R Z1392 u75 75),Z6044,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2402,Z7524,Z2402,Z2402⟩,Z3579⟩,⟨⟨Z758,Z5504,Z758,Z758⟩,⟨(R u64 Z1616 64),Z6380,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2719,Z7812,Z2719,Z2719⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5011 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R Z5645 u96 96),Z1056,Z1056⟩,⟨(R u104 Z1953 104),(R Z6840 u68 68),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z335 7),(R Z5291 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5806 u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2236,(R Z7204 u75 75),Z2236,Z2236⟩,Z3386⟩,⟨⟨Z641,(R Z5416 u127 127),Z641,Z641⟩,⟨Z1447,Z6136,Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z7581,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨(R u65 Z847 65),(R (R Z5531 u100 100) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z6464,Z1706,Z1706⟩,(R u126 Z2807 126),(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5056 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5673 u100 100) u112 112),Z1103,Z1103⟩,⟨(R u104 Z2072 104),Z6888,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u1 Z402 1),Z5322,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),(R (R Z5846 u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,Z7354,Z2259,Z2259⟩,Z3454⟩,⟨⟨Z681,(R Z5435 u96 96),Z681,Z681⟩,⟨Z1496,Z6236,Z1496,Z1496⟩,⟨(R (R Z2584 u52 52) u58 58),Z7648,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3708⟩,⟨⟨Z907,Z5578,Z907,Z907⟩,⟨(R Z1760 u100 100),Z6576,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2839,Z4636⟩⟩,⟨⟨⟨Z247,Z5227,Z247,Z247⟩,⟨Z1129,(R Z5716 u127 127),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6949,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u76 Z479 76),(R Z5349 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1339,(R Z5968 u68 68),Z1339,Z1339⟩,⟨Z2334,Z7491,Z2334,Z2334⟩,Z3522⟩,⟨⟨(R u7 Z710 7),(R Z5472 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,Z6308,Z1560,Z1560⟩,⟨(R u116 Z2646 116),Z7741,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3763⟩,⟨⟨Z956,(R Z5606 u96 96),Z956,Z956⟩,⟨Z1820,(R Z6713 u68 68),Z1820,Z1820⟩,(R u64 Z2887 64),(R Z4939 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4950,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z5613 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1842 u52 52),(R (R Z6751 u68 68) u75 75),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z2917 116)⟩,⟨⟨Z271,(R Z5237 u96 96),Z271,Z271⟩,⟨(R u7 Z1141 7),Z5741,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,Z6961,Z2140,Z2140⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z491,(R Z5361 u100 100),Z491,Z491⟩,⟨Z1358,(R Z5988 u68 68),Z1358,Z1358⟩,⟨Z2345,Z7502,Z2345,Z2345⟩,Z3545⟩,⟨⟨(R u7 Z720 7),Z5484,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,Z6328,Z1579,Z1579⟩,⟨Z2658,Z7748,Z2658,Z2658⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4978 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5632 u96 96) u112 112),Z1023,Z1023⟩,⟨(R Z1920 u103 103),(R Z6808 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z317 7),Z5263,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,(R Z5778 u127 127),Z1177,Z1177⟩,⟨Z2193,Z7119,Z2193,Z2193⟩,Z3353⟩,⟨⟨Z606,(R Z5397 u112 112),Z606,Z606⟩,⟨(R u20 Z1399 20),Z6068,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2426,Z7531,Z2426,Z2426⟩,Z3595⟩,⟨⟨(R Z783 u12 12),(R Z5512 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),Z6410,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2745 u61 61),Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5037 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z5650 u96 96),Z1070,Z1070⟩,⟨(R u104 Z1962 104),(R Z6847 u68 68),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z342 7),Z5298,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R (R Z5822 u112 112) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u75 75),(R Z7241 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3422⟩,⟨⟨Z650,Z5422,Z650,Z650⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6180 u75 75),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z7591,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658⟩,⟨⟨(R u65 Z856 65),(R Z5558 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z6496,Z1729,Z1729⟩,(R u126 Z2816 126),(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5201 u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1109,(R Z5683 u100 100),Z1109,Z1109⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z431 65),(R Z5333 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u58 58),(R Z5859 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7399,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3471⟩,⟨⟨Z689,(R Z5440 u96 96),Z689,Z689⟩,⟨(R u126 Z1535 126),Z6256,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2599 116),Z7694,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3716⟩,⟨⟨(R Z912 u84 84),(R (R Z5587 u96 96) u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1773,Z6608,Z1773,Z1773⟩,Z2851,(R (R Z4671 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4957,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z972 20),(R (R Z5618 u96 96) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1879,(R Z6769 u68 68),Z1879,Z1879⟩,(R u57 Z2946 57)⟩,⟨⟨Z293,(R Z5243 u96 96),Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z5752 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6994,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R Z518 u12 12),Z5376,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,(R Z6008 u68 68),Z1369,Z1369⟩,⟨(R u126 Z2382 126),Z7513,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨(R u71 Z733 71),(R Z5491 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6356,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u116 Z2694 116),Z7769,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4983 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z5636 u96 96) u112 112),Z1038,Z1038⟩,⟨Z1924,(R Z6814 u68 68),Z1924,Z1924⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z324 71),(R Z5276 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1195 20),Z5794,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2207,Z7130,Z2207,Z2207⟩,Z3373⟩,⟨⟨Z621,(R Z5401 u112 112),Z621,Z621⟩,⟨(R u20 Z1409 20),Z6100,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2449 u103 103) u112 112),Z7549,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3610⟩,⟨⟨Z811,(R Z5516 u96 96),Z811,Z811⟩,⟨(R u65 Z1694 65),Z6424,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2767,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5041 u112 112) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R (R Z5662 u100 100) u127 127),Z1075,Z1075⟩,⟨Z1975,(R Z6853 u68 68),Z1975,Z1975⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z368 71),(R Z5309 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),(R Z5834 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,(R Z7249 u75 75),Z2245,Z2245⟩,Z3428⟩,⟨⟨Z654,Z5426,Z654,Z654⟩,⟨Z1478,(R Z6196 u75 75),Z1478,Z1478⟩,⟨(R u121 Z2548 121),Z7601,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨(R u20 Z877 20),(R Z5565 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1744,Z6512,Z1744,Z1744⟩,Z2826,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5209 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R (R Z5692 u100 100) u112 112) u127 127),Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z6898,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z461 u12 12),(R Z5342 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1320,(R Z5868 u127 127),Z1320,Z1320⟩,⟨(R (R Z2318 u46 46) u61 61),Z7413,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3503⟩,⟨⟨Z696,(R (R Z5453 u100 100) u127 127),Z696,Z696⟩,⟨(R u126 Z1546 126),Z6272,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,Z7714,Z2632,Z2632⟩,Z3737⟩,⟨⟨(R Z916 u84 84),(R (R Z5592 u96 96) u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1791,Z6644,Z1791,Z1791⟩,Z2864,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4961,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z978 20),(R (R Z5624 u96 96) u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1894,(R Z6795 u68 68),Z1894,Z1894⟩,(R u121 Z2950 121)⟩,⟨⟨Z297,(R Z5247 u100 100),Z297,Z297⟩,⟨(R u71 Z1163 71),Z5759,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z7054,Z2177,Z2177⟩,Z3321⟩,⟨⟨(R u76 Z588 76),Z5382,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1388 u75 75),Z6032,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2394 126),Z7518,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R Z5498 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u127 127),Z6368,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7791,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4988 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1050,(R Z5640 u96 96),Z1050,Z1050⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6832 u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z330 71),(R Z5284 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,(R Z5799 u112 112),Z1212,Z1212⟩,⟨Z2223,(R Z7188 u75 75),Z2223,Z2223⟩,Z3382⟩,⟨⟨Z631,(R Z5411 u127 127),Z631,Z631⟩,⟨(R u76 Z1430 76),Z6116,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2461,Z7563,Z2461,Z2461⟩,Z3632⟩,⟨⟨(R u65 Z840 65),(R (R Z5520 u96 96) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z6448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2800 126),Z3875⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5052,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1082,(R Z5670 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6885,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u1 Z389 1),(R Z5314 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5840 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z7310,Z2253,Z2253⟩,Z3445⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5431 u96 96) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,(R Z6212 u75 75),Z1487,Z1487⟩,⟨Z2560,Z7627,Z2560,Z2560⟩,Z3677⟩,⟨⟨Z895,(R (R Z5571 u112 112) u127 127),Z895,Z895⟩,⟨Z1757,Z6560,Z1757,Z1757⟩,Z2833,(R (R Z4468 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5219,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R (R Z5706 u100 100) u127 127),Z1126,Z1126⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3220 64)⟩,⟨⟨Z472,(R Z5346 u96 96),Z472,Z472⟩,⟨Z1336,(R Z5956 u68 68),Z1336,Z1336⟩,⟨Z2328,Z7483,Z2328,Z2328⟩,Z3515⟩,⟨⟨Z704,(R Z5466 u112 112),Z704,Z704⟩,⟨Z1555,Z6296,Z1555,Z1555⟩,⟨(R u116 Z2642 116),Z7734,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3753⟩,⟨⟨(R u20 Z926 20),(R Z5598 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1815 u100 100),Z6692,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2876 u103 103) u127 127),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4966 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z987 20),(R Z5628 u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1903,(R Z6802 u68 68),Z1903,Z1903⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z305 7),(R Z5256 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5771 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,Z7091,Z2186,Z2186⟩,Z3326⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z5389 u127 127),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R Z1393 u75 75),Z6048,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2404,Z7525,Z2404,Z2404⟩,Z3589⟩,⟨⟨Z761,(R Z5505 u127 127),Z761,Z761⟩,⟨Z1623,Z6392,Z1623,Z1623⟩,⟨Z2735,Z7827,Z2735,Z2735⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5014 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,(R (R Z5646 u96 96) u127 127),Z1058,Z1058⟩,⟨(R u104 Z1954 104),(R Z6841 u68 68),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z336 7),(R Z5292 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1231 u84 84),(R Z5810 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2237 u75 75),(R Z7206 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3388⟩,⟨⟨Z644,(R Z5417 u127 127),Z644,Z644⟩,⟨Z1461,Z6160,Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z7584,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨(R u65 Z849 65),Z5538,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6468,Z1712,Z1712⟩,(R u126 Z2809 126),(R Z4264 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5193,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R Z5676 u100 100),Z1104,Z1104⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),Z6889,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u65 Z418 65),Z5324,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,(R (R Z5849 u112 112) u127 127),Z1282,Z1282⟩,⟨Z2271,Z7355,Z2271,Z2271⟩,Z3456⟩,⟨⟨Z683,(R (R Z5436 u96 96) u112 112),Z683,Z683⟩,⟨Z1497,Z6240,Z1497,Z1497⟩,⟨(R (R Z2585 u54 54) u58 58),Z7688,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3710⟩,⟨⟨Z908,(R Z5580 u127 127),Z908,Z908⟩,⟨(R Z1761 u100 100),Z6580,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2842,(R Z4646 u127 127)⟩⟩,⟨⟨⟨Z267,Z5231,Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5732 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6951,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u76 Z480 76),(R Z5350 u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1340,(R Z5972 u68 68),Z1340,Z1340⟩,⟨Z2336,Z7494,Z2336,Z2336⟩,Z3524⟩,⟨⟨(R u7 Z713 7),(R Z5474 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,Z6312,Z1566,Z1566⟩,⟨(R u116 Z2647 116),Z7742,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3775⟩,⟨⟨Z958,(R (R Z5607 u96 96) u127 127),Z958,Z958⟩,⟨Z1822,(R Z6720 u68 68),Z1822,Z1822⟩,(R u116 (R u104 Z2910 104) 116),Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4951 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z5615 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,(R (R Z6753 u68 68) u75 75),Z1871,Z1871⟩,(R u104 Z2920 104)⟩,⟨⟨Z287,(R Z5238 u96 96),Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z5742 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6972,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z514 u12 12),Z5363,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1363,(R Z5992 u68 68),Z1363,Z1363⟩,⟨Z2346,Z7503,Z2346,Z2346⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R Z5487 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,Z6340,Z1590,Z1590⟩,⟨Z2659,Z7750,Z2659,Z2659⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4979 u96 96) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z5633 u96 96) u112 112),Z1025,Z1025⟩,⟨(R Z1921 u103 103),(R Z6809 u68 68),(R Z1921 u103 103),(R Z1921 u103 103)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z318 71),(R Z5267 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5782 u127 127),Z1182,Z1182⟩,⟨Z2194,Z7124,Z2194,Z2194⟩,Z3355⟩,⟨⟨Z609,(R Z5398 u112 112),Z609,Z609⟩,⟨(R u20 Z1403 20),Z6076,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2427,Z7540,Z2427,Z2427⟩,Z3596⟩,⟨⟨(R Z784 u12 12),(R Z5513 u96 96),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1672 1),Z6412,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2761,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5038 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R (R Z5651 u96 96) u127 127),Z1072,Z1072⟩,⟨(R u104 Z1963 104),(R Z6848 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z362 71),Z5301,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z5828,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z7244 u75 75),Z2242,Z2242⟩,Z3424⟩,⟨⟨Z651,Z5423,Z651,Z651⟩,⟨Z1474,(R Z6184 u75 75),Z1474,Z1474⟩,⟨(R u121 Z2542 121),Z7593,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩,⟨⟨Z864,(R Z5559 u112 112),Z864,Z864⟩,⟨Z1734,Z6500,Z1734,Z1734⟩,(R u126 Z2818 126),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5206,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,(R (R Z5686 u100 100) u127 127),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6894,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z436 u75 75),(R Z5339 u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5861 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2295,Z7400,Z2295,Z2295⟩,Z3472⟩,⟨⟨Z692,(R Z5441 u96 96),Z692,Z692⟩,⟨(R u126 Z1536 126),Z6260,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2602 116),Z7696,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3718⟩,⟨⟨(R Z913 u84 84),(R (R Z5588 u96 96) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,Z6620,Z1787,Z1787⟩,Z2852,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4958,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z973 20),(R Z5620 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1885,(R Z6782 u68 68),Z1885,Z1885⟩,(R u57 Z2947 57)⟩,⟨⟨Z294,(R Z5244 u96 96),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5754 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z6997,Z2164,Z2164⟩,Z3318⟩,⟨⟨Z519,Z5378,Z519,Z519⟩,⟨Z1372,(R Z6020 u68 68),Z1372,Z1372⟩,⟨(R u126 Z2384 126),Z7514,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3568⟩,⟨⟨(R u71 Z739 71),(R Z5492 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6360,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u116 Z2697 116),Z7772,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4984 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R (R (R Z5637 u96 96) u112 112) u127 127),Z1044,Z1044⟩,⟨Z1931,(R Z6819 u68 68),Z1931,Z1931⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z325 71),Z5277,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R Z5795 u127 127),Z1197,Z1197⟩,⟨Z2210,Z7137,Z2210,Z2210⟩,Z3375⟩,⟨⟨Z623,(R (R Z5402 u112 112) u127 127),Z623,Z623⟩,⟨(R u20 Z1412 20),(R Z6104 u75 75),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z7551,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3611⟩,⟨⟨(R u1 Z814 1),(R Z5517 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z6428,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2769,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5045,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5663 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6856 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5310,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1270 121),(R Z5836 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,Z7293,Z2247,Z2247⟩,Z3430⟩,⟨⟨Z657,Z5427,Z657,Z657⟩,⟨Z1479,(R Z6200 u75 75),Z1479,Z1479⟩,⟨(R u121 Z2550 121),Z7605,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3671⟩,⟨⟨(R u20 Z878 20),(R Z5567 u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1746,Z6524,Z1746,Z1746⟩,Z2827,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5213,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5694 u100 100),Z1123,Z1123⟩,⟨(R u121 Z2112 121),Z6900,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z467 76),(R Z5343 u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1322,(R Z5870 u127 127),Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z7445,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3505⟩,⟨⟨Z701,(R Z5457 u112 112),Z701,Z701⟩,⟨(R Z1547 u96 96),Z6280,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2635 u52 52),Z7715,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩,⟨⟨Z917,(R (R Z5595 u96 96) u100 100),Z917,Z917⟩,⟨Z1805,Z6652,Z1805,Z1805⟩,(R (R Z2872 u103 103) u127 127),(R Z4924 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4962,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z981 20),(R (R Z5625 u96 96) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1895,(R Z6796 u68 68),Z1895,Z1895⟩,(R u121 Z2951 121)⟩,⟨⟨Z298,(R Z5248 u100 100),Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z5761 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z7068,Z2180,Z2180⟩,Z3322⟩,⟨⟨(R u76 Z591 76),(R Z5383 u112 112),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1390 u75 75),(R Z6036 u75 75),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2396 u112 112),Z7522,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3574⟩,⟨⟨(R u71 Z751 71),(R Z5502 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z6372,Z1614,Z1614⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7799,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3808⟩⟩,⟨⟨⟨Z35,(R (R Z4990 u96 96) u127 127),Z35,Z35⟩,⟨Z1051,(R (R Z5642 u96 96) u127 127),Z1051,Z1051⟩,⟨(R u104 Z1951 104),(R Z6835 u68 68),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z5287,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1224,(R Z5800 u112 112),Z1224,Z1224⟩,⟨Z2226,(R Z7202 u75 75),Z2226,Z2226⟩,Z3384⟩,⟨⟨Z632,Z5413,Z632,Z632⟩,⟨(R u76 Z1436 76),Z6120,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u64 Z2464 64),Z7568,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3633⟩,⟨⟨(R u65 Z843 65),(R Z5524 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2803 126),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5053 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5671 u100 100) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6886,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3107⟩,⟨⟨(R u1 Z392 1),(R Z5320 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5841 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z7311,Z2254,Z2254⟩,Z3446⟩,⟨⟨Z679,(R Z5433 u96 96),Z679,Z679⟩,⟨Z1490,(R Z6224 u75 75),Z1490,Z1490⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7629,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3679⟩,⟨⟨Z897,(R Z5576 u127 127),Z897,Z897⟩,⟨Z1758,Z6568,Z1758,Z1758⟩,Z2836,Z4603⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5221 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5707 u100 100) u127 127),Z1127,Z1127⟩,⟨(R u121 Z2121 121),Z6932,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u76 Z477 76),(R Z5347 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1337,(R Z5960 u68 68),Z1337,Z1337⟩,⟨Z2330,Z7489,Z2330,Z2330⟩,Z3519⟩,⟨⟨Z705,Z5467,Z705,Z705⟩,⟨Z1557,Z6300,Z1557,Z1557⟩,⟨(R u116 Z2643 116),Z7737,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3754⟩,⟨⟨Z932,(R (R Z5601 u96 96) u112 112),Z932,Z932⟩,⟨(R (R Z1816 u100 100) u103 103),Z6700,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R (R Z2877 u103 103) u127 127),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4971,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z992 20) u52 52),(R Z5629 u96 96),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1905,(R Z6803 u68 68),Z1905,Z1905⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z5257 u100 100) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5772 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z7092,Z2187,Z2187⟩,Z3339⟩,⟨⟨(R u76 (R (R Z596 u68 68) u75 75) 76),(R Z5390 u112 112),(R u76 (R (R Z596 u68 68) u75 75) 76),(R u76 (R (R Z596 u68 68) u75 75) 76)⟩,⟨Z1394,Z6052,Z1394,Z1394⟩,⟨Z2407,Z7527,Z2407,Z2407⟩,Z3591⟩,⟨⟨Z774,(R Z5507 u127 127),Z774,Z774⟩,⟨(R u64 Z1626 64),Z6400,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R (R Z2740 u54 54) u61 61),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5020 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1060,(R Z5647 u96 96),Z1060,Z1060⟩,⟨Z1957,(R Z6842 u68 68),Z1957,Z1957⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z337 7),(R Z5295 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5815 u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2238 u75 75),(R Z7216 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3390⟩,⟨⟨Z646,(R Z5418 u96 96),Z646,Z646⟩,⟨(R (R Z1469 u30 30) u61 61),Z6168,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7588,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨(R u65 Z851 65),(R Z5544 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z6472,Z1723,Z1723⟩,(R u126 Z2812 126),(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5195 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5678 u100 100),Z1105,Z1105⟩,⟨(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112),Z6890,(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z421 65),Z5325,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R (R Z5851 u112 112) u127 127),Z1288,Z1288⟩,⟨(R u76 Z2272 76),Z7359,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3458⟩,⟨⟨Z684,(R Z5437 u96 96),Z684,Z684⟩,⟨Z1498,Z6244,Z1498,Z1498⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7689,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3712⟩,⟨⟨Z909,(R Z5583 u127 127),Z909,Z909⟩,⟨(R Z1762 u100 100),Z6588,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2843,(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5234 u127 127),Z268,Z268⟩,⟨(R u7 Z1135 7),(R Z5734 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6952,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u76 Z481 76),(R (R Z5351 u96 96) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,(R Z5976 u68 68),Z1341,Z1341⟩,⟨Z2339,Z7497,Z2339,Z2339⟩,Z3525⟩,⟨⟨(R u7 Z714 7),Z5477,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,Z6316,Z1574,Z1574⟩,⟨(R u116 Z2648 116),Z7744,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3776⟩,⟨⟨Z961,(R Z5609 u96 96),Z961,Z961⟩,⟨Z1827,(R Z6721 u68 68),Z1827,Z1827⟩,(R u116 Z2911 116),(R Z4945 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4952,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z5616 u96 96) u127 127),Z969,Z969⟩,⟨Z1876,(R (R Z6754 u68 68) u75 75),Z1876,Z1876⟩,(R u116 (R u104 Z2923 104) 116)⟩,⟨⟨Z290,(R (R Z5240 u96 96) u112 112),Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z5746 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6982,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R Z515 u12 12),(R Z5372 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1365,(R Z5996 u68 68),Z1365,Z1365⟩,⟨Z2347,Z7508,Z2347,Z2347⟩,Z3563⟩,⟨⟨(R u7 Z723 7),(R Z5488 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z6348,Z1591,Z1591⟩,⟨Z2665,Z7751,Z2665,Z2665⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4980 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R (R Z5634 u96 96) u112 112),Z1027,Z1027⟩,⟨Z1922,(R Z6810 u68 68),Z1922,Z1922⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z320 71),(R Z5270 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),(R Z5785 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2196,Z7128,Z2196,Z2196⟩,Z3359⟩,⟨⟨Z618,(R Z5399 u112 112),Z618,Z618⟩,⟨(R u20 Z1405 20),Z6080,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2440,Z7542,Z2440,Z2440⟩,Z3606⟩,⟨⟨(R u76 Z785 76),(R (R Z5514 u96 96) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1689 65),Z6416,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2764,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5039 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R (R Z5652 u96 96) u127 127),Z1073,Z1073⟩,⟨(R u104 Z1965 104),(R Z6849 u68 68),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z363 71),(R Z5302 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5831 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z7245 u75 75),Z2243,Z2243⟩,Z3425⟩,⟨⟨Z652,(R Z5424 u112 112),Z652,Z652⟩,⟨Z1475,(R Z6188 u75 75),Z1475,Z1475⟩,⟨(R u121 Z2544 121),Z7594,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩,⟨⟨(R u20 Z866 20),Z5561,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1735,Z6504,Z1735,Z1735⟩,Z2821,(R (R Z4442 u96 96) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5207 u127 127),Z194,Z194⟩,⟨Z1116,(R (R Z5689 u100 100) u112 112),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3206 126)⟩,⟨⟨Z440,(R (R Z5340 u96 96) u100 100),Z440,Z440⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5865 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2310,Z7401,Z2310,Z2310⟩,Z3500⟩,⟨⟨Z693,(R (R Z5442 u96 96) u127 127),Z693,Z693⟩,⟨(R u126 Z1544 126),Z6264,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2611,Z7705,Z2611,Z2611⟩,Z3722⟩,⟨⟨(R Z914 u84 84),(R (R Z5589 u96 96) u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1788,Z6628,Z1788,Z1788⟩,Z2855,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4959 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z975 20),(R Z5621 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1888,(R Z6783 u68 68),Z1888,Z1888⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z295,(R Z5245 u96 96),Z295,Z295⟩,⟨(R u71 Z1158 71),Z5757,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2169,Z7013,Z2169,Z2169⟩,Z3319⟩,⟨⟨(R u76 Z584 76),Z5380,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,(R Z6028 u68 68),Z1376,Z1376⟩,⟨(R u126 Z2391 126),Z7515,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨(R u71 Z740 71),(R (R Z5493 u112 112) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6362,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u116 Z2703 116),Z7778,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4985 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5638 u96 96),Z1046,Z1046⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6829 u68 68),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z327 71),Z5279,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1200 20),(R Z5796 u112 112),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2217,Z7149,Z2217,Z2217⟩,Z3376⟩,⟨⟨Z625,Z5406,Z625,Z625⟩,⟨(R u76 Z1423 76),Z6108,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z7554,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,Z3613⟩,⟨⟨(R u1 Z817 1),(R Z5518 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z6436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2770,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5046 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5665 u100 100) u112 112),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z6878 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5311 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1271 121),(R Z5838 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z7307,Z2248,Z2248⟩,Z3441⟩,⟨⟨Z663,Z5428,Z663,Z663⟩,⟨Z1481,(R Z6204 u75 75),Z1481,Z1481⟩,⟨(R u121 Z2551 121),Z7608,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3674⟩,⟨⟨(R u20 Z879 20),(R Z5568 u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1755,Z6532,Z1755,Z1755⟩,Z2828,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5215 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R (R Z5697 u100 100) u127 127),Z1124,Z1124⟩,⟨(R u121 Z2115 121),(R Z6903 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u76 Z469 76),(R Z5344 u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1328,(R Z5871 u127 127),Z1328,Z1328⟩,⟨Z2325,Z7446,Z2325,Z2325⟩,Z3509⟩,⟨⟨Z702,Z5460,Z702,Z702⟩,⟨Z1553,Z6284,Z1553,Z1553⟩,⟨(R Z2637 u52 52),Z7727,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3741⟩,⟨⟨(R u20 Z919 20),(R (R Z5596 u96 96) u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6664,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R Z2874 u103 103),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4964,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R Z5626 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1897,(R Z6798 u68 68),Z1897,Z1897⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z302 7),(R (R Z5251 u100 100) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5769 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z7086,Z2183,Z2183⟩,Z3324⟩,⟨⟨(R u76 (R (R Z593 u68 68) u75 75) 76),Z5384,(R u76 (R (R Z593 u68 68) u75 75) 76),(R u76 (R (R Z593 u68 68) u75 75) 76)⟩,⟨(R Z1391 u75 75),Z6040,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2401,Z7523,Z2401,Z2401⟩,Z3577⟩,⟨⟨(R Z754 u75 75),Z5503,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u64 Z1615 64),Z6376,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7802,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4991 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R Z5644 u96 96),Z1054,Z1054⟩,⟨(R u104 Z1952 104),(R Z6839 u68 68),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z334,Z5288,Z334,Z334⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5801 u112 112) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2232,(R Z7203 u75 75),Z2232,Z2232⟩,Z3385⟩,⟨⟨Z635,(R Z5414 u127 127),Z635,Z635⟩,⟨(R (R Z1442 u84 84) u96 96),Z6128,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2507,Z7578,Z2507,Z2507⟩,Z3642⟩,⟨⟨(R u65 Z845 65),(R Z5528 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6460,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2806 126),Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5055 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5672 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6887,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u1 Z398 1),Z5321,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5842 u112 112) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z7322,Z2256,Z2256⟩,Z3447⟩,⟨⟨Z680,(R Z5434 u96 96),Z680,Z680⟩,⟨Z1495,(R Z6232 u75 75),Z1495,Z1495⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7633,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3707⟩,⟨⟨Z899,Z5577,Z899,Z899⟩,⟨(R Z1759 u100 100),Z6572,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2837,Z4630⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5222 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,Z5715,Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z6948,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3231⟩,⟨⟨(R u76 Z478 76),(R Z5348 u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1338,(R (R Z5964 u68 68) u75 75),Z1338,Z1338⟩,⟨Z2332,Z7490,Z2332,Z2332⟩,Z3521⟩,⟨⟨(R u7 Z707 7),Z5469,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z6304,Z1558,Z1558⟩,⟨(R u116 Z2645 116),Z7738,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3756⟩,⟨⟨Z943,(R Z5602 u96 96),Z943,Z943⟩,⟨(R Z1817 u103 103),Z6708,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2878,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4972 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z994 20) u52 52),(R Z5630 u96 96),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1914,(R Z6805 u68 68),Z1914,Z1914⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z308 7),(R Z5261 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R Z5773 u112 112) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,Z7097,Z2188,Z2188⟩,Z3351⟩,⟨⟨(R u76 (R (R Z597 u68 68) u75 75) 76),Z5393,(R u76 (R (R Z597 u68 68) u75 75) 76),(R u76 (R (R Z597 u68 68) u75 75) 76)⟩,⟨Z1395,Z6056,Z1395,Z1395⟩,⟨Z2413,Z7528,Z2413,Z2413⟩,Z3593⟩,⟨⟨(R Z779 u12 12),(R (R Z5509 u96 96) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,Z6404,Z1659,Z1659⟩,(R (R Z2743 u54 54) u61 61),Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5029 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,(R Z5648 u96 96),Z1064,Z1064⟩,⟨Z1959,(R Z6844 u68 68),Z1959,Z1959⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z339 7),(R Z5296 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5818 u112 112),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2239 u75 75),(R Z7217 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3413⟩,⟨⟨Z647,(R Z5419 u100 100),Z647,Z647⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6172 u75 75),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z7589,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u65 Z853 65),(R Z5550 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z6484,Z1724,Z1724⟩,(R u126 Z2813 126),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,(R (R Z5679 u100 100) u127 127),Z1107,Z1107⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6891,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z422 65),(R Z5326 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5852 u112 112) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u76 Z2278 76),Z7392,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3469⟩,⟨⟨Z685,(R Z5438 u96 96),Z685,Z685⟩,⟨Z1499,Z6248,Z1499,Z1499⟩,⟨(R u116 Z2589 116),Z7690,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3713⟩,⟨⟨Z910,(R Z5585 u127 127),Z910,Z910⟩,⟨(R Z1764 u100 100),Z6592,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2849,(R Z4666 u112 112)⟩⟩,⟨⟨⟨Z269,(R (R Z5235 u96 96) u100 100),Z269,Z269⟩,⟨(R u7 Z1137 7),(R (R Z5737 u112 112) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z6955,Z2131,Z2131⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u76 Z482 76),(R Z5353 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1346,(R Z5980 u68 68),Z1346,Z1346⟩,⟨Z2342,Z7498,Z2342,Z2342⟩,Z3531⟩,⟨⟨(R u7 Z716 7),(R Z5480 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1577,Z6320,Z1577,Z1577⟩,⟨(R u116 Z2649 116),Z7745,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3778⟩,⟨⟨(R Z964 u84 84),(R (R Z5610 u96 96) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,(R Z6738 u68 68),Z1833,Z1833⟩,(R u104 Z2914 104),Z4946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28504 ok28504)
