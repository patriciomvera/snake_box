import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s22162 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94565114118188) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 134704670769240) (lf 55528894275589) (lf 55528894275589)) (lf 99740291179273090748661770) (lf 2105581)) (node (node (lf 42334217805837) (lf 864791188845625398) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 972852293282758664) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 48384216547396) (lf 3350935)) (node (node (lf 10537312403) (lf 126450951569480) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476296319140) (lf 972878684648833046) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 2105561) (lf 116557561364552)) (node (node (lf 15944663597068) (lf 1103512759717183496) (lf 15944663597068) (lf 15944663597068)) (node (lf 1597507) (lf 1071953475720249392) (lf 1597507) (lf 1597507)) (lf 16175177901) (lf 8412490002516081475612))) (node (node (node (lf 1335443) (lf 8855419034664868462636) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 8191020976244990836744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14832738507) (lf 3195139)) (node (node (lf 647185) (lf 954863183674900534) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 6493974566855176880140) (lf 11879702695) (lf 11879702695)) (lf 6375923735) (lf 3252619)) (node (node (lf 1237015) (lf 9150611993433217990732) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 882806692369694746) (lf 12416639157) (lf 12416639157)) (lf 57181383442500) (lf 1026932874287022156)) (node (node (lf 4228112411) (lf 134700241584150) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 130854232637544) (lf 46734412128323) (lf 46734412128323)) (lf 1080995317645164718) (lf 864776895194464284))) (node (node (node (lf 10000375941) (lf 9150449850652492824628) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 720650714149552136) (lf 12416589989) (lf 12416589989)) (lf 1695947) (lf 3244303)) (node (node (lf 1695903) (lf 1116998268757803072) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 972854492306014220) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 50033282596890) (lf 954857688331354156)) (node (node (lf 10805747849) (lf 9150666041026793046100) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 972878685319921696) (lf 2039993) (lf 2039993)) (lf 61029808136231) (lf 1117009265149542484)) (node (node (lf 35736342749213) (lf 1103490771497566246) (lf 35736342749213) (lf 35736342749213)) (lf 954875284410613892) (lf 679987) (lf 954848890023739420))) (node (node (node (lf 1188959098322862084) (lf 954862084163272756) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 783720904639398026) (lf 101164197412872) (lf 783720904639398026) (lf 783720904639398026)) (lf 1728595) (lf 3211553)) (node (node (lf 1543675923) (lf 1117004865827602504) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 828759098391920660) (lf 3557187619) (lf 3557187619)) (lf 14832803997) (lf 98963160465419)) (node (node (lf 10404098780955983101962) (lf 1103458883646619656) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575599) (lf 8781442903887011250214) (lf 12953575599) (lf 12953575599)) (lf 66528037642343) (lf 1080990363735162982)) (node (node (lf 12953329809) (lf 134704671424600) (lf 12953329809) (lf 12953329809)) (lf 1035941177349128326) (lf 2007221) (lf 810742498040643628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412634126500250615852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 5903588682303826657288) (lf 15369281699) (lf 15369281699)) (lf 8043708269824413548682) (lf 1941725)) (node (node (lf 95118293082253) (lf 954863182198407222) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 828743704692031500) (lf 1433647) (lf 1433647)) (lf 117112149942421) (lf 3260741)) (node (node (lf 117110136283283) (lf 136347495776328) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 7969885235038023893014) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1153043565163249824) (lf 125351037042699)) (node (node (lf 88521223348365) (lf 134702523580428) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 891820490707484740) (lf 13356277955) (lf 13356277955)) (lf 1080994217999302828) (lf 810733699665920028))) (node (node (node (lf 872488965) (lf 9150611975841031946284) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 7969669054559328321544) (lf 12282355879) (lf 12282355879)) (lf 14832738501) (lf 3178761)) (node (node (lf 1187979) (lf 8855419040162426601526) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 7453205258689818394636) (lf 12819226795) (lf 12819226795)) (lf 8120901717) (lf 112159246352395)) (node (node (lf 12282224791) (lf 8486484175180238897236) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 7305793443383040573466) (lf 136902151184567) (lf 136902151184567)) (lf 125909316706469) (lf 1080976068271767563)) (node (node (lf 6375858207) (lf 1103489671583268896) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8191327254005001420868) (lf 55531042086981) (lf 55531042086981)) (lf 62129856913457) (lf 918820090991411228))) (node (node (node (lf 13221666949) (lf 1035926877187407924) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275492) (lf 828753600028393480) (lf 101166882275492) (lf 101166882275492)) (lf 13893198023) (lf 3195157)) (node (node (lf 2214731789) (lf 9150539929242110165056) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 7010456383720266088468) (lf 12953460911) (lf 12953460911)) (lf 999920078253867162) (lf 94565113888779)) (node (node (lf 14564139157) (lf 9150621008329054142554) (lf 14564139157) (lf 14564139157)) (node (lf 12013887643) (lf 7305793446681575456800) (lf 12013887643) (lf 12013887643)) (lf 135805726941383) (lf 1080983766665396314)) (node (node (lf 10625612834976808796176) (lf 134702523826218) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1026937276964839556) (lf 2007251) (lf 1026906484061798428))) (node (node (node (lf 1188989885118226438) (lf 8855419039062914973748) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 24741897609229) (lf 7305793433487435923464) (lf 24741897609229) (lf 24741897609229)) (lf 5704933395) (lf 3227941)) (node (node (lf 10403094675) (lf 116555346772040) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 7305793440084505690132) (lf 12148170915) (lf 12148170915)) (lf 778319) (lf 1080962875944468532)) (node (node (lf 10537361555) (lf 1103472077786349576) (lf 10537361555) (lf 10537361555)) (node (lf 864796144030826654) (lf 909828290939273254) (lf 864796144030826654) (lf 864796144030826654)) (lf 62129454227529) (lf 136347495776263)) (node (node (lf 2885984291) (lf 134702925938750) (lf 2885984291) (lf 2885984291)) (lf 57730333745223) (lf 136356019617974) (lf 7822239236948668891180)))) (node (node (node (node (lf 1335429) (lf 8043735273822407524396) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 8190984947447971807240) (lf 15369347237) (lf 15369347237)) (lf 981897982089117834) (lf 901182)) (node (node (lf 112711552966797) (lf 100062672257078) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 8781316788803793485836) (lf 7449485359) (lf 7449485359)) (lf 9003002018649834406036) (lf 3342663)) (node (node (lf 12147925125) (lf 8486457149184428113996) (lf 12147925125) (lf 12147925125)) (node (lf 34088551858198) (lf 999881587628425238) (lf 34088551858198) (lf 34088551858198)) (lf 7181492323) (lf 9060565064)) (node (node (lf 990878240020267148) (lf 134699570495500) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 107764488405060) (lf 13624729795) (lf 13624729795)) (lf 7584211047) (lf 8486313007608072929308))) (node (node (node (lf 1409392645) (lf 9150666019036560490540) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 6125039683181291503624) (lf 127005875364007) (lf 127005875364007)) (lf 15906480269) (lf 3293449)) (node (node (lf 1695889) (lf 1080963973644107830) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 828753600296828940) (lf 16040583343) (lf 16040583343)) (lf 1777877) (lf 981870490002604060)) (node (node (lf 10134659209) (lf 8486529211176512684116) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 828753601639006240) (lf 12953526453) (lf 12953526453)) (lf 1099004218327990436) (lf 981901276328181844)) (node (node (lf 14966595743) (lf 1103478676735262756) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 8191327255104513048646) (lf 117111747289283) (lf 117111747289283)) (lf 7584153648) (lf 1080949679992668188))) (node (node (node (lf 188423) (lf 7822338320538517733428) (lf 188423) (lf 188423)) (node (lf 101166882259080) (lf 7453250292487068925960) (lf 101166882259080) (lf 101166882259080)) (lf 16040714439) (lf 3227927)) (node (node (lf 3288604689) (lf 9150566950839874437184) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 6272613642368306118676) (lf 16174686381) (lf 16174686381)) (lf 1810651) (lf 1116987274648551468)) (node (node (lf 14564139145) (lf 8855473108646722584676) (lf 14564139145) (lf 14564139145)) (node (lf 11946770586) (lf 972865487422292000) (lf 11946770586) (lf 11946770586)) (lf 1108016365720846502) (lf 1080989263955099748)) (node (node (lf 10805829789) (lf 134702523875376) (lf 10805829789) (lf 10805829789)) (lf 6912811079) (lf 2023603) (lf 9150620974244193681436))) (node (node (node (lf 352267) (lf 8855464075059188760628) (lf 352267) (lf 352267)) (node (lf 24741830492172) (lf 882780300735184904) (lf 24741830492172) (lf 24741830492172)) (lf 14295916691) (lf 3195179)) (node (node (lf 12013723795) (lf 1035947767908483144) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8191246162823429537812) (lf 12282388627) (lf 12282388627)) (lf 1827037) (lf 100060390408203)) (node (node (lf 14698111123) (lf 134702523547656) (lf 14698111123) (lf 14698111123)) (node (lf 4362584096) (lf 1071957877524906022) (lf 4362584096) (lf 4362584096)) (lf 61030076801099) (lf 1117024657037197319)) (node (node (lf 15235063971) (lf 1103503967650562116) (lf 15235063971) (lf 15235063971)) (lf 48933166948361) (lf 991320) (lf 864785691287486508)))) (node (node (node (node (lf 1597575) (lf 8855392013067104190508) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 828743704423596040) (lf 125905692565637) (lf 125905692565637)) (lf 5167988748) (lf 17249018049)) (node (node (lf 7527046286980976582794) (lf 8043699250522946633782) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 7010456379322219577356) (lf 4228243495) (lf 4228243495)) (lf 6376071239) (lf 3318163)) (node (node (lf 117108525670533) (lf 981896876067078220) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 7305631313796454940698) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007363) (lf 136348502523976)) (node (node (lf 2214846487) (lf 134700107366420) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 108864000032838) (lf 15235375299) (lf 15235375299)) (lf 110620845065368920025317422) (lf 7527091322972686172188))) (node (node (node (lf 4630814725) (lf 9150404814656219037748) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 7231844327605877866504) (lf 11208532105) (lf 11208532105)) (lf 7449731147) (lf 3244301)) (node (node (lf 1302663) (lf 981890277923422272) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 7305793435686459179020) (lf 62126769446957) (lf 62126769446957)) (lf 52232909905995) (lf 1080949681536499740)) (node (node (lf 12416458903) (lf 8855473099850629562452) (lf 12416458903) (lf 12416458903)) (node (lf 16711622837) (lf 765699904562872352) (lf 16711622837) (lf 16711622837)) (lf 61029942616135) (lf 116557561544788)) (node (node (lf 12819095703) (lf 1103503965503078436) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 1071965570348154950) (lf 117111747289221) (lf 117111747289221)) (lf 17248952497) (lf 918820093004709916))) (node (node (node (lf 1237127) (lf 918833287144243252) (lf 1237127) (lf 1237127)) (node (lf 10994736874783047434250) (lf 882806691161735176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1974477) (lf 3195163)) (node (node (lf 1187981) (lf 9150666030031676768320) (lf 1187981) (lf 1187981)) (node (lf 16174686353) (lf 7969714097152671875092) (lf 16174686353) (lf 16174686353)) (lf 1810645) (lf 981883684142137396)) (node (node (lf 972878684649324680) (lf 9150666049822886068324) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592311) (lf 891802893152731172) (lf 4362592311) (lf 4362592311)) (lf 9076870067985174806694) (lf 1117018059967332363)) (node (node (lf 12953329821) (lf 134701986414640) (lf 12953329821) (lf 12953329821)) (lf 113263053914246) (lf 1108019663920054450) (lf 810742495758942252))) (node (node (node (lf 1400971) (lf 9150620987438333214772) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 8191246156226359771144) (lf 130303739125901) (lf 130303739125901)) (lf 1744981) (lf 3178801)) (node (node (lf 1220629) (lf 1035953265466703944) (lf 1220629) (lf 1220629)) (node (lf 3557179428) (lf 828747003898052630) (lf 3557179428) (lf 3557179428)) (lf 1826977) (lf 112159246352456)) (node (node (lf 18143888236557) (lf 1103492968507588616) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231119024) (lf 1071957878195994672) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 60480320782378) (lf 6641602571436743295004)) (node (node (lf 8338730055520019054755) (lf 1103503967784779846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1663051) (lf 9445854497302812229816) (lf 954857684640268332))))) (node (node (node (node (node (lf 286725) (lf 1080958476085690412) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 134705073422430) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 120410416455883) (lf 2105565)) (node (node (lf 80999653353768227677749252) (lf 8412580088802280210486) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 999873891047030792) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 48384216547348) (lf 3178821)) (node (node (lf 12147925139) (lf 1080990361923141704) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 999900282413105174) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1777825) (lf 119856096297032)) (node (node (lf 17594132365324) (lf 1103472078054785036) (lf 17594132365324) (lf 17594132365324)) (node (lf 4765294659) (lf 891817192172601406) (lf 4765294659) (lf 4765294659)) (lf 15906676941) (lf 8486276978811053899804))) (node (node (node (lf 1597587) (lf 9150566939844758159404) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 666607518621007880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13758980237) (lf 3227907)) (node (node (lf 647199) (lf 9150539923744552026166) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 828750301761896460) (lf 12819243183) (lf 12819243183)) (lf 51682550005782) (lf 3187075)) (node (node (lf 3691241495) (lf 9150621000632472748108) (lf 3691241495) (lf 3691241495)) (node (lf 12416639157) (lf 891813891624452122) (lf 12416639157) (lf 12416639157)) (lf 57181383442468) (lf 1026932871938015243)) (node (node (lf 6375596059) (lf 1103489671180615706) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 7969885257028256448574) (lf 46734412161093) (lf 46734412161093)) (lf 131957436039342) (lf 7822284264148849655836))) (node (node (node (lf 11074117765) (lf 918833285130944564) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 7231862342004387381256) (lf 11879620745) (lf 11879620745)) (lf 1695943) (lf 3260687)) (node (node (lf 1695919) (lf 9150503900445091135552) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678096) (lf 999876090070286348) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 121510733373595) (lf 981879286095626284)) (node (node (lf 12416458901) (lf 9150612001129799385178) (lf 12416458901) (lf 12416458901)) (node (lf 12819259563) (lf 101165808025632) (lf 12819259563) (lf 12819259563)) (lf 495453140528414790) (lf 1026940571136852058)) (node (node (lf 35736342732817) (lf 134701315325990) (lf 35736342732817) (lf 35736342732817)) (lf 1026932878448541828) (lf 6577340466) (lf 9150539909450900865052))) (node (node (node (lf 9740205138888510980100) (lf 8855392017465150701620) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 1071957875511640072) (lf 1417261) (lf 1417261)) (lf 696403) (lf 3244321)) (node (node (lf 1812111379) (lf 981901273039798344) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 7453277320681902964756) (lf 3557187603) (lf 3557187603)) (lf 14832738461) (lf 98965375500340)) (node (node (lf 85232590831888008332066826) (lf 1103463281693196296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 855785095410728998) (lf 12953575583) (lf 12953575583)) (lf 62129454243913) (lf 1117019160754192486)) (node (node (lf 1319057) (lf 16443179112) (lf 1319057) (lf 1319057)) (lf 48933166964805) (lf 16712130791) (lf 8855247897879028072492)))) (node (node (node (node (lf 1106053) (lf 8486421102795223040044) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 6493884492663606050824) (lf 125905692565667) (lf 125905692565667)) (lf 927853687049044106) (lf 140753864851676)) (node (node (lf 112710479126669) (lf 981884780365283382) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 7010429357724455305228) (lf 3288719403) (lf 3288719403)) (lf 119311307415701) (lf 3162439)) (node (node (lf 10537312389) (lf 1117024657037197384) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 8191246163922941165590) (lf 1499191) (lf 1499191)) (lf 1859683) (lf 125353654517832)) (node (node (lf 720662262378037388) (lf 1103489670241091596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 909834889216999492) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 7527082315773431414812))) (node (node (node (lf 1409359877) (lf 9150620983040286703660) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 675614717875765256) (lf 15503581351) (lf 15503581351)) (lf 15906480325) (lf 3211529)) (node (node (lf 1187975) (lf 9150566945342316298294) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 7969714092754625363980) (lf 16040452267) (lf 16040452267)) (lf 8120901705) (lf 116557292929035)) (node (node (lf 100615985488019) (lf 981901274113589332) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515703) (lf 7969885237237047148570) (lf 1515703) (lf 1515703)) (lf 130307497435301) (lf 1080976070084001868)) (node (node (lf 10805829787) (lf 1103490771094913056) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128261) (lf 972885278631592004) (lf 46734412128261) (lf 46734412128261)) (lf 7584202856) (lf 954848888547246108))) (node (node (node (lf 13221798021) (lf 98963160629300) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 7231871349203642138632) (lf 96768164659336) (lf 96768164659336)) (lf 14966972619) (lf 3227925)) (node (node (lf 3288473613) (lf 8486484164185122619456) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 7453178241490100633620) (lf 16174686383) (lf 16174686383)) (lf 999920078253801626) (lf 94567328989228)) (node (node (lf 12416458889) (lf 1080983764853407834) (lf 12416458889) (lf 12416458889)) (node (lf 12752142506) (lf 882793494874718240) (lf 12752142506) (lf 12752142506)) (lf 131407143297191) (lf 1117012563684425818)) (node (node (lf 1297071879269629968) (lf 1103489672254357546) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 1630279) (lf 2007219) (lf 8855464061865049227292))) (node (node (node (lf 1187977) (lf 9150566944242804670516) (lf 1187977) (lf 1187977)) (node (lf 26941055082509) (lf 7453367386077380771848) (lf 26941055082509) (lf 26941055082509)) (lf 745555) (lf 3211559)) (node (node (lf 12013707411) (lf 1080980466318344264) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7969876226739257507860) (lf 12148170899) (lf 12148170899)) (lf 14967070927) (lf 1116991672695062580)) (node (node (lf 120407060603027) (lf 1103473177297993736) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 972878685722574886) (lf 1581121) (lf 1581121)) (lf 66527500738633) (lf 136348502524010)) (node (node (lf 2886000675) (lf 1103490773510832196) (lf 2886000675) (lf 2886000675)) (lf 48933166964745) (lf 2039929) (lf 8043600165833586163756)))) (node (node (node (node (lf 1597573) (lf 8412670155297269645356) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 630578721601978376) (lf 12148056197) (lf 12148056197)) (lf 1679437) (lf 770110)) (node (node (lf 6346382602072256233604) (lf 1080963973643829302) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 675616916899020812) (lf 3154468903) (lf 3154468903)) (lf 9002984002601856041108) (lf 3162443)) (node (node (lf 14295408773) (lf 954875278302806092) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 6272613645666841002010) (lf 105015777091751) (lf 105015777091751)) (lf 15504023779) (lf 9329000520)) (node (node (lf 990879889489035404) (lf 134702523645972) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161600707) (lf 1071964475802632260) (lf 14161600707) (lf 14161600707)) (lf 7449960551) (lf 810733701947621404))) (node (node (node (lf 2483134469) (lf 819754093060210740) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 6272613635771236352008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854107422429315212) (lf 3326217)) (node (node (lf 1302667) (lf 1116992771199942710) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 891813890684928012) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 1026906486007955484)) (node (node (lf 12416376981) (lf 1026937270387376212) (lf 12416376981) (lf 12416376981)) (node (lf 12953526453) (lf 7305658338692754096160) (lf 12953526453) (lf 12953526453)) (lf 9003074083391570215076) (lf 1026937272333533268)) (node (node (lf 10671579287) (lf 1103489671851704356) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 972886378143219782) (lf 125907840311491) (lf 125907840311491)) (lf 16175194349) (lf 1116978477548503068))) (node (node (node (lf 319495) (lf 8043699249423435006004) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 7231916385199915925512) (lf 1400875) (lf 1400875)) (lf 16040845519) (lf 3277079)) (node (node (lf 9731940489) (lf 9150611986836148224064) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 828750302298767380) (lf 132504104607917) (lf 132504104607917)) (lf 14832853205) (lf 1116987274916986924)) (node (node (lf 828750302433935496) (lf 9150621013826612281444) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 104465551409306) (lf 828753601907441700) (lf 104465551409306) (lf 104465551409306)) (lf 1071983720075411622) (lf 1080989262411497483)) (node (node (lf 1319071) (lf 1103489672657010736) (lf 1319071) (lf 1319071)) (lf 6912794691) (lf 1859795) (lf 1080949679992946716))) (node (node (node (lf 614411) (lf 9150611980239078457396) (lf 614411) (lf 614411)) (node (lf 26391299260428) (lf 8781532959386884407304) (lf 26391299260428) (lf 26391299260428)) (lf 14698569923) (lf 3244331)) (node (node (lf 14161207443) (lf 119853881704520) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 891794097059708948) (lf 1466531) (lf 1466531)) (lf 1827033) (lf 100064887128118)) (node (node (lf 8043492070650799079562) (lf 1103486371437723656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362469408) (lf 7969885243834116915238) (lf 4362469408) (lf 4362469408)) (lf 61030076604459) (lf 1117024658043895920)) (node (node (lf 11476983971) (lf 134703328591940) (lf 11476983971) (lf 11476983971)) (lf 57729259970569) (lf 8121024600) (lf 7822284272944942678060)))) (node (node (node (node (lf 1204363) (lf 9150539918246993887276) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 7231790284410349322248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 42336164282380) (lf 2105585)) (node (node (lf 7527046286980775231620) (lf 918834386655871030) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 7305604284502109274124) (lf 7449468967) (lf 7449468967)) (lf 6376071191) (lf 3228009)) (node (node (lf 117110136348821) (lf 9150566957436944203852) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7969714100451206758426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007331) (lf 954875280248963148)) (node (node (lf 4228128799) (lf 1103512760522489876) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 1071965575314260038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507192058031) (lf 7822239228152575868956))) (node (node (node (lf 9463472261) (lf 864790089333997620) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 7305631303900850290696) (lf 12416589991) (lf 12416589991)) (lf 6375989319) (lf 3260685)) (node (node (lf 1433735) (lf 1026926274868215872) (lf 1433735) (lf 1433735)) (node (lf 62125695672337) (lf 7969885229540465754124) (lf 62125695672337) (lf 62125695672337)) (lf 52232909840411) (lf 1080949681804935196)) (node (node (lf 14563942551) (lf 9150621005030519259220) (lf 14563942551) (lf 14563942551)) (node (lf 1581241) (lf 7305703374689027883040) (lf 1581241) (lf 1581241)) (lf 61029942616103) (lf 1080980467862077524)) (node (node (lf 14966579351) (lf 134701181108260) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 999917871512141912) (lf 125907840311429) (lf 125907840311429)) (lf 1153054011731837104) (lf 9150503880653881835548))) (node (node (node (lf 1368199) (lf 9150503893848021368884) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 891813890416492552) (lf 11745468587) (lf 11745468587)) (lf 1679505) (lf 3244315)) (node (node (lf 1187977) (lf 954875276826345544) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 8781370836397368541204) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1810637) (lf 1026919680147488820)) (node (node (lf 972878685320429704) (lf 1117019159479009382) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4362592303) (lf 972867686445547556) (lf 4362592303) (lf 4362592303)) (lf 62129454243941) (lf 1117018061242564708)) (node (node (lf 1319069) (lf 134703329247300) (lf 1319069) (lf 1319069)) (lf 1035941177349128326) (lf 2040053) (lf 7527082324569524437036))) (node (node (node (lf 1663115) (lf 1080962874132480052) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 891787499989942280) (lf 97318390243469) (lf 97318390243469)) (lf 48933972369477) (lf 3211569)) (node (node (lf 29139004465171) (lf 125351439925320) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179412) (lf 7305631311597431685142) (lf 3557179412) (lf 3557179412)) (lf 17248805025) (lf 112159514787912)) (node (node (lf 15944730714125) (lf 1103500665089097736) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119008) (lf 7969885249331675054128) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 58830449360938) (lf 774704902646890524)) (node (node (lf 1351717) (lf 134703462809670) (lf 1351717) (lf 1351717)) (lf 58829174317131) (lf 1121531563521802424) (lf 981879282807144492))))) (node (node (node (node (node (lf 155655) (lf 1116987273641525292) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 134706147213416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 120410282221763) (lf 2007277)) (node (node (lf 81000833945388945089052676) (lf 9150449851752004452406) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 1071931485487693832) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 46734747664404) (lf 3195205)) (node (node (lf 14295408787) (lf 1117019159478976584) (lf 14295408787) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 101165136936982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 17248755873) (lf 125351037042695)) (node (node (lf 88521223397525) (lf 1103475376589717516) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 972881985465417790) (lf 5033730115) (lf 5033730115)) (lf 15906676909) (lf 774704904928591900))) (node (node (node (lf 1597603) (lf 8486529189186280128556) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 7231799291609604079624) (lf 12282290339) (lf 12282290339)) (lf 112713566560397) (lf 3293443)) (node (node (lf 647215) (lf 8486484158687564480566) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 7010483400919983849484) (lf 16040468655) (lf 16040468655)) (lf 1777753) (lf 3219847)) (node (node (lf 10256632915856606773254) (lf 1117004865827848268) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 999900282681540634) (lf 12953526455) (lf 12953526455)) (lf 55531914428452) (lf 112157300195339)) (node (node (lf 4228112407) (lf 1103490770692259866) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 7969885260326791331908) (lf 55530505183301) (lf 55530505183301)) (lf 131407076245678) (lf 8412580074508629049372))) (node (node (node (lf 13221601413) (lf 954862082686779444) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 738665112659066888) (lf 12416491657) (lf 12416491657)) (lf 1827023) (lf 3293455)) (node (node (lf 7600842271574581133446) (lf 8043735284817523802176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 6272586620770541846548) (lf 11879702701) (lf 11879702701)) (lf 122610245001371) (lf 1026915282369413164)) (node (node (lf 12416360585) (lf 1035947768177016922) (lf 12416360585) (lf 12416360585)) (node (lf 12819259547) (lf 7305766425083811184672) (lf 12819259547) (lf 12819259547)) (lf 131407143526599) (lf 1035947770391609434)) (node (node (lf 10625612834976808796176) (lf 1103512761730449446) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1026937276495052932) (lf 2023669) (lf 9150566931048665137180))) (node (node (node (lf 9740205138888510980100) (lf 9150539922645040398388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 7231979435594699227144) (lf 26941055131685) (lf 26941055131685)) (lf 6107603027) (lf 3277089)) (node (node (lf 1812127763) (lf 1026937269984591944) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8781442893991406600212) (lf 12282405043) (lf 12282405043)) (lf 1826911) (lf 1080962875676033076)) (node (node (lf 10671595675) (lf 1103464381204840456) (lf 10671595675) (lf 10671595675)) (node (lf 12819292335) (lf 882806693175001126) (lf 12819292335) (lf 12819292335)) (lf 66527500755017) (lf 131950455947370)) (node (node (lf 1581217) (lf 134706147819630) (lf 1581217) (lf 1581217)) (lf 57729259987013) (lf 16712130743) (lf 9150395803058917769260)))) (node (node (node (node (lf 1138821) (lf 918828889097732140) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 7231754255613330292744) (lf 12148121765) (lf 12148121765)) (lf 981897982156300426) (lf 7449862207)) (node (node (lf 95118293049477) (lf 1026920777310076982) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 7453151215494289850380) (lf 3288719399) (lf 3288719399)) (lf 121510330671253) (lf 3227975)) (node (node (lf 12147990677) (lf 8043735291414593568844) (lf 12147990677) (lf 12147990677)) (node (lf 34638307581975) (lf 891795196571336726) (lf 34638307581975) (lf 34638307581975)) (lf 6913040483) (lf 126452897726536)) (node (node (lf 990879889489084564) (lf 1103490769752735756) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 972885284000301124) (lf 14161584323) (lf 14161584323)) (lf 62129856929895) (lf 7822230220953321111580))) (node (node (node (lf 2483101701) (lf 1080958476085968940) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 5903651732698609958920) (lf 15503646887) (lf 15503646887)) (lf 13758931085) (lf 3227913)) (node (node (lf 1302673) (lf 9150611981338590085174) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 8191075021639542636556) (lf 12819226791) (lf 12819226791)) (lf 66526426865737) (lf 126452897726475)) (node (node (lf 819742003734659206) (lf 8855419056655101018196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 7305649331493499338784) (lf 16711622839) (lf 16711622839)) (lf 1099008066820260036) (lf 1117004865827602439)) (node (node (lf 10805829783) (lf 134700912672800) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 999906876395864132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129789796400) (lf 1026906483658915868))) (node (node (node (lf 1105927) (lf 1080962874132201524) (lf 1105927) (lf 1105927)) (node (lf 101166211170440) (lf 7453232278088559411208) (lf 101166211170440) (lf 101166211170440)) (lf 16040714443) (lf 3277077)) (node (node (lf 2214731785) (lf 981890278997311552) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 7969687075554907602964) (lf 12953460909) (lf 12953460909)) (lf 990912328639266970) (lf 1080958477897957420)) (node (node (lf 14563942537) (lf 1117012562409242714) (lf 14563942537) (lf 14563942537)) (node (lf 12752142490) (lf 7969885240535582031904) (lf 12752142490) (lf 12752142490)) (lf 135805189808295) (lf 1035953267681312868)) (node (node (lf 1297071879269613584) (lf 1103490771766001706) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 4899528771) (lf 2023651) (lf 9150611967044938924060))) (node (node (node (lf 106507) (lf 8486529193584326639668) (lf 106507) (lf 106507)) (node (lf 26391299309604) (lf 7969876220142187741192) (lf 26391299309604) (lf 26391299309604)) (lf 14698586323) (lf 3309863)) (node (node (lf 14161191059) (lf 1117009263874179144) (lf 14161191059) (lf 14161191059)) (node (lf 1499315) (lf 882786897804951572) (lf 1499315) (lf 1499315)) (lf 14967070879) (lf 100060390408199)) (node (node (lf 14698127515) (lf 1103475376321282056) (lf 14698127515) (lf 14698127515)) (node (lf 35738356162593) (lf 999900283486847014) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642313) (lf 136347495776267)) (node (node (lf 11476967587) (lf 1103492972534120516) (lf 11476967587) (lf 11476967587)) (lf 57729259986953) (lf 8121024600) (lf 8855256905078282829868)))) (node (node (node (node (lf 1204359) (lf 8486457131592242069548) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 5534689829625983565832) (lf 15369412773) (lf 15369412773)) (lf 42336231399437) (lf 17249018097)) (node (node (lf 7526974222789667537028) (lf 1116992771199664182) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 6272586616372495335436) (lf 4228243499) (lf 4228243499)) (lf 9003002017000365523092) (lf 3244363)) (node (node (lf 14295670933) (lf 8855392030659290234956) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841239) (lf 828750302701420570) (lf 105015642841239) (lf 105015642841239)) (lf 15369789635) (lf 131950455947336)) (node (node (lf 1302559) (lf 1103489670777962516) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 972886383511928902) (lf 15235342531) (lf 15235342531)) (lf 7449960527) (lf 9150395794262824747036))) (node (node (node (lf 4630618117) (lf 8043600170231632674868) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 6493974564656153624584) (lf 11879637157) (lf 11879637157)) (lf 5302214727) (lf 3178765)) (node (node (lf 1433739) (lf 9150666024534118629430) (lf 1433739) (lf 1433739)) (node (lf 62126769446959) (lf 101164465848332) (lf 62126769446959) (lf 62126769446959)) (lf 2040025) (lf 1035913685531148316)) (node (node (lf 14563860629) (lf 8855464092651374805076) (lf 14563860629) (lf 14563860629)) (node (lf 1515701) (lf 747685506053357600) (lf 1515701) (lf 1515701)) (lf 1099008066820014244) (lf 1035944471856726100)) (node (node (lf 12819095707) (lf 1103490771363348516) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 999907975907491910) (lf 125908377182403) (lf 125908377182403)) (lf 16175194289) (lf 8412634117704157593628))) (node (node (node (lf 581639) (lf 8412634130898297126964) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 7453277314084833198088) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1695949) (lf 3293463)) (node (node (lf 10805715085) (lf 9150620994035402981440) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 7010483405318030360596) (lf 12953460881) (lf 12953460881)) (lf 14832853197) (lf 98965106786356)) (node (node (lf 972865490509791368) (lf 1080989262411546724) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564735) (lf 101166076461092) (lf 1564735) (lf 1564735)) (lf 1108012517094375590) (lf 1080989264223535204)) (node (node (lf 12953329823) (lf 1103490772168654896) (lf 12953329823) (lf 12953329823)) (lf 6912860231) (lf 1859763) (lf 1116978477548781596))) (node (node (node (lf 1155211) (lf 1035926877456089140) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 7453376393276635529224) (lf 97318390292621) (lf 97318390292621)) (lf 14698569875) (lf 3260715)) (node (node (lf 14161240211) (lf 1080983764853276744) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 972858890352525332) (lf 1466515) (lf 1466515)) (lf 14967054497) (lf 105562176553024)) (node (node (lf 1286173) (lf 1103489669972656136) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 891803992664358950) (lf 141300197695665) (lf 141300197695665)) (lf 60480320979018) (lf 1117024657037197323)) (node (node (lf 12013887651) (lf 1103512763743715396) (lf 12013887651) (lf 12013887651)) (lf 57730333745161) (lf 1153058410315284696) (lf 8043645201829859950636)))) (node (node (node (node (lf 1335435) (lf 8486484153190006341676) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7305577260705321746440) (lf 1368103) (lf 1368103)) (lf 5167939596) (lf 17248952513)) (node (node (lf 253969) (lf 9150503894947532996662) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 7969687071156861091852) (lf 7449600047) (lf 7449600047)) (lf 5973270551) (lf 3285391)) (node (node (lf 117110136283269) (lf 8486529206778466173004) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 720660609754202138) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 954875280517398604)) (node (node (lf 6375612447) (lf 134702523662358) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 118759604682840) (lf 1613893) (lf 1613893)) (lf 131957436235982) (lf 8412535038512355262492))) (node (node (node (lf 11074084997) (lf 8412580087702768582708) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 7453205256490795139080) (lf 11879637129) (lf 11879637129)) (lf 7449731143) (lf 3162383)) (node (node (lf 1695879) (lf 1035933474257174592) (lf 1695879) (lf 1695879)) (node (lf 62126769446929) (lf 891789699013197836) (lf 62126769446929) (lf 62126769446929)) (lf 51683154083914) (lf 1116978478823964700)) (node (node (lf 14563860617) (lf 1080980466318524500) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 792721502327144480) (lf 16711688377) (lf 16711688377)) (lf 57731273252903) (lf 1080980468130512980)) (node (node (lf 14966841503) (lf 134702523793446) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1071975465952804952) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 8412670146501176623132))) (node (node (node (lf 1630343) (lf 8043735278220454035508) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 972878683709308936) (lf 11611234467) (lf 11611234467)) (lf 1974417) (lf 3277083)) (node (node (lf 1319057) (lf 1026932871938015304) (lf 1319057) (lf 1319057)) (node (lf 1466419) (lf 828753600833699860) (lf 1466419) (lf 1466419)) (lf 1810589) (lf 1026919677798285323)) (node (node (lf 972878685320413320) (lf 9150666050922397696102) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362592287) (lf 828755801064947750) (lf 4362592287) (lf 4362592287)) (lf 66527500755045) (lf 126452897759334)) (node (node (lf 10805813393) (lf 134703463465030) (lf 10805813393) (lf 10805813393)) (lf 126457193447558) (lf 2007269) (lf 7822230229749414133804))) (node (node (node (lf 1155085) (lf 1116991671688314932) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 909801898499457032) (lf 130304007577741) (lf 130304007577741)) (lf 46734814781461) (lf 3260721)) (node (node (lf 46732801187861) (lf 1080989262411497544) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140413874196) (lf 720658410730946582) (lf 29140413874196) (lf 29140413874196)) (lf 1810649) (lf 116553870278663)) (node (node (lf 18143888187405) (lf 1103503963624030216) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231053472) (lf 891809490222497840) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16175177957) (lf 7527046286976412385308)) (node (node (lf 55528894275619) (lf 1103512763877933126) (lf 55528894275619) (lf 55528894275619)) (lf 58829979623499) (lf 1153058410180837560) (lf 1026915279751938092))))) (node (node (node (node (node (lf 286739) (lf 7822338316140471222316) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 5682227753418909384712) (lf 12148056227) (lf 12148056227)) (lf 120410416439491) (lf 2007261)) (node (node (lf 81000834017446539126980612) (lf 918834384642572342) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 6272559594774731063308) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 48384216432660) (lf 3227973)) (node (node (lf 117108525670547) (lf 131948912394312) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 882787997316579350) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2105505) (lf 125353386082376)) (node (node (lf 86322065875085) (lf 1103478675124649996) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 104465953521726) (lf 5033746499) (lf 5033746499)) (lf 15906480301) (lf 9150359765465805717532))) (node (node (node (lf 7158066364012550996100) (lf 1026915280154820652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 7305586267904576503816) (lf 15503515811) (lf 15503515811)) (lf 130305886871693) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 981884781439172662) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 7305631306099873546252) (lf 11745452199) (lf 11745452199)) (lf 5973385289) (lf 85771235328007)) (node (node (lf 12282159251) (lf 9150666036628746534988) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 101165405372442) (lf 12953526455) (lf 12953526455)) (lf 57181383196708) (lf 1080976069815566412)) (node (node (lf 6375596055) (lf 134702523744288) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 891820485338775620) (lf 55531042054213) (lf 55531042054213)) (lf 1974385) (lf 9150449837458353291292))) (node (node (node (lf 11074183301) (lf 1026919677798449204) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 6494001586253917896712) (lf 12416589961) (lf 12416589961)) (lf 1958095) (lf 3178773)) (node (node (lf 1140957193) (lf 8412670166292385923136) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 828747003763834900) (lf 132503030849709) (lf 132503030849709)) (lf 999920078253867210) (lf 1035922479140667399)) (node (node (lf 14563844233) (lf 8855473103149164445786) (lf 14563844233) (lf 14563844233)) (node (lf 12819194011) (lf 855771897110446112) (lf 12819194011) (lf 12819194011)) (lf 127008828350631) (lf 119856096428122)) (node (node (lf 1297054836638056464) (lf 1103478677137915946) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 8412670172895966150788) (lf 2007267) (lf 8486529180390187106332))) (node (node (node (lf 1188989884648439812) (lf 8412697181293080428596) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131661) (lf 855758702970912776) (lf 26941055131661) (lf 26941055131661)) (lf 5704933443) (lf 3178789)) (node (node (lf 10134659219) (lf 1035944469373550664) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 972878684514615316) (lf 1482931) (lf 1482931)) (lf 778331) (lf 1080962874132037643)) (node (node (lf 120407194837147) (lf 1103469878763061256) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 891813892429758502) (lf 12819292319) (lf 12819292319)) (lf 66528037642341) (lf 131950724382826)) (node (node (lf 2617548835) (lf 1103489673596534846) (lf 2617548835) (lf 2617548835)) (lf 40136939708425) (lf 16577781943) (lf 819749695013699628)))) (node (node (node (node (lf 1204357) (lf 9150503889449974857772) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 7305541231908302716936) (lf 11611185285) (lf 11611185285)) (lf 981896882577490058) (lf 901214)) (node (node (lf 112710479093893) (lf 1035927976699035702) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 7969660049559096819724) (lf 4228259887) (lf 4228259887)) (lf 9003002018649834406084) (lf 3293511)) (node (node (lf 14295474325) (lf 8412670172889455689804) (lf 14295474325) (lf 14295474325)) (node (lf 34088551858214) (lf 972859989864153110) (lf 34088551858214) (lf 34088551858214)) (lf 7181475939) (lf 126453166161992)) (node (node (lf 990879889489084556) (lf 1103503963892465676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 999906881764573252) (lf 15235326147) (lf 15235326147)) (lf 7584211051) (lf 8412526031313100505116))) (node (node (node (lf 4630585349) (lf 1116987273641803820) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 7453178234893030866952) (lf 127005875298467) (lf 127005875298467)) (lf 14832738445) (lf 3260681)) (node (node (lf 1433745) (lf 9150620988537844842550) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 720652913172807692) (lf 16040452263) (lf 16040452263)) (lf 1549304248486494280) (lf 85771235688476)) (node (node (lf 10805764245) (lf 9150566961834990714964) (lf 10805764245) (lf 10805764245)) (node (lf 16711622839) (lf 738678306798600224) (lf 16711622839) (lf 16711622839)) (lf 1099008066820260004) (lf 1117004867103031372)) (node (node (lf 12819112095) (lf 1103475378200330276) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115943860034904068) (lf 1071964470836527172) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7584202800) (lf 1035913683047874588))) (node (node (node (lf 73735) (lf 1116991671688036404) (lf 73735) (lf 73735)) (node (lf 101166882275464) (lf 747672311913824264) (lf 101166882275464) (lf 101166882275464)) (lf 14966972615) (lf 3162391)) (node (node (lf 3288473609) (lf 8855419045659984740416) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 8781343814799604269076) (lf 11879686289) (lf 11879686289)) (lf 999919527894007962) (lf 1116987273641295879)) (node (node (lf 14564139169) (lf 9150666044325327929434) (lf 14564139169) (lf 14564139169)) (node (lf 12752076954) (lf 891800694129475616) (lf 12752076954) (lf 12752076954)) (lf 1108016365720846534) (lf 125351439925259)) (node (node (lf 10805829789) (lf 134701583761450) (lf 10805829789) (lf 10805829789)) (lf 5302198343) (lf 2023635) (lf 1035913683316555804))) (node (node (node (lf 221195) (lf 1026919678201331764) (lf 221195) (lf 221195)) (node (lf 26391299309580) (lf 8191237149027105013768) (lf 26391299309580) (lf 26391299309580)) (lf 14295916739) (lf 3162411)) (node (node (lf 10403111059) (lf 1026940568519524424) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 7969885233938512265236) (lf 12282388643) (lf 12282388643)) (lf 122610177917086) (lf 100064618414134)) (node (node (lf 14698143899) (lf 1103478674856214536) (lf 14698143899) (lf 14698143899)) (node (lf 4362584112) (lf 101166210678822) (lf 4362584112) (lf 4362584112)) (lf 13282196222757368004680) (lf 136348770959466)) (node (node (lf 12013838499) (lf 1103500669115629636) (lf 12013838499) (lf 12013838499)) (lf 57730333745221) (lf 991336) (lf 9150404810258172526636)))) (node (node (node (node (lf 1335431) (lf 954857686116761644) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 5903624711100845686792) (lf 15369281669) (lf 15369281669)) (lf 5167988804) (lf 2105593)) (node (node (lf 7527046280383705464964) (lf 7822338321638029361206) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 828747003226963980) (lf 7449468971) (lf 7449468971)) (lf 9003002018649834291348) (lf 3277145)) (node (node (lf 99516339626117) (lf 9150539935839179931724) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 7010483408616565243930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369789603) (lf 131950724382792)) (node (node (lf 2214846491) (lf 1103490770289606676) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 999907981276201030) (lf 14161633475) (lf 14161633475)) (lf 7449960495) (lf 819740898920677404))) (node (node (node (lf 4630683653) (lf 819754095341912116) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 7010483398720960593928) (lf 12416508069) (lf 12416508069)) (lf 6375989323) (lf 3195149)) (node (node (lf 1695883) (lf 954868679756546112) (lf 1695883) (lf 1695883)) (node (lf 35737416605713) (lf 1071957875780075532) (lf 35737416605713) (lf 35737416605713)) (lf 1794139) (lf 85770967531548)) (node (node (lf 10805764233) (lf 9150611997831264501844) (lf 10805764233) (lf 10805764233)) (node (lf 16711622837) (lf 7305676353091263610912) (lf 16711622837) (lf 16711622837)) (lf 1892455) (lf 116557293109332)) (node (node (lf 14966579355) (lf 1103500666968145956) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 8781650087062056714310) (lf 125908377247941) (lf 125908377247941)) (lf 16175177905) (lf 8486421093999130017820))) (node (node (node (lf 1122439) (lf 8486421107193269551156) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 792708308187611144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1974479) (lf 3162395)) (node (node (lf 11879456909) (lf 1116998268758081600) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 7453205263087864905748) (lf 16174817457) (lf 16174817457)) (lf 14832853149) (lf 98965375221812)) (node (node (lf 972878685320429716) (lf 1117018059967381604) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356211743) (lf 7969885242734605287460) (lf 35738356211743) (lf 35738356211743)) (lf 1108016365720617126) (lf 1117018060974129252)) (node (node (lf 10805813393) (lf 1103503966308384816) (lf 10805813393) (lf 10805813393)) (lf 98531217785703672605851654) (lf 1728691) (lf 9150666010240467468316))) (node (node (node (lf 1269899) (lf 8855473082258443518004) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 7969885227341442498568) (lf 95119232770189) (lf 95119232770189)) (lf 981901281160872082) (lf 3309867)) (node (node (lf 7748434236364146507923) (lf 1117012562409111624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 999880488116797460) (lf 1482805) (lf 1482805)) (lf 2105567) (lf 105562444988480)) (node (node (lf 18143888236565) (lf 1103490769484300296) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194036617376) (lf 972878686393663536) (lf 869299194036617376) (lf 869299194036617376)) (lf 60480320978986) (lf 1117024658312331376)) (node (node (lf 15235113123) (lf 1103500669249847366) (lf 15235113123) (lf 15235113123)) (lf 468422744657674248) (lf 1153058410315284664) (lf 9150449846254446313516)))) (node (node (node (node (lf 1597579) (lf 981879283881033772) (lf 1597579) (lf 1597579)) (node (lf 30239724199971) (lf 7969660047360073564168) (lf 30239724199971) (lf 30239724199971)) (lf 13758980293) (lf 2105537)) (node (node (lf 385041) (lf 8043735279319965663286) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 6272613637970259607564) (lf 11879702699) (lf 11879702699)) (lf 6376022039) (lf 3309935)) (node (node (lf 7822230220957683957892) (lf 1026932872340865100) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 828753601236353050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 57731139018789) (lf 981896878281670732)) (node (node (lf 2080595991) (lf 1103489670912180246) (lf 2080595991) (lf 2080595991)) (node (lf 42336097181763) (lf 1071975470918910040) (lf 42336097181763) (lf 42336097181763)) (lf 131957436235950) (lf 9150404801462079504412))) (node (node (node (lf 13221568645) (lf 864790091615698996) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 8191075019440519381000) (lf 12416508041) (lf 12416508041)) (lf 7449862223) (lf 3211535)) (node (node (lf 1433759) (lf 1080969471201968192) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 909804097522712588) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 51683154083866) (lf 94567328710700)) (node (node (lf 14564139159) (lf 1117009263874359380) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 891813892027105312) (lf 16711688377) (lf 16711688377)) (lf 61029808365607) (lf 1117009264881107028)) (node (node (lf 1318945) (lf 1103489671985922086) (lf 1318945) (lf 1318945)) (lf 1026937276964839618) (lf 811059) (lf 8486457122796149047324))) (node (node (node (lf 1122313) (lf 8412670159695316156468) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 999900281473581064) (lf 11745452195) (lf 11745452195)) (lf 131955221430416) (lf 3178785)) (node (node (lf 1450129) (lf 1035940071326974024) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 6494019607249497178132) (lf 3691421747) (lf 3691421747)) (lf 14832804045) (lf 98965107064884)) (node (node (lf 1269787) (lf 1117024657037197418) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 828759099599880230) (lf 12953575607) (lf 12953575607)) (lf 57731273498697) (lf 126453166194790)) (node (node (lf 12953329821) (lf 134703731900490) (lf 12953329821) (lf 12953329821)) (lf 126457663250566) (lf 2007253) (lf 8412526040109193527340))) (node (node (node (lf 42333143932933) (lf 9150666023434607001652) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739076749) (lf 8191327221019652587528) (lf 130303739076749) (lf 130303739076749)) (lf 48933972254741) (lf 3309873)) (node (node (lf 10182981046450943836164) (lf 1117018059967332424) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557064724) (lf 828753600967917590) (lf 3557064724) (lf 3557064724)) (lf 1810593) (lf 116557292929096)) (node (node (lf 17594132414484) (lf 134699302060040) (lf 17594132414484) (lf 17594132414484)) (node (lf 1153027619828400288) (lf 8781541988576371720240) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16175177933) (lf 7822194192156302082076)) (node (node (lf 55528894341157) (lf 134703731245130) (lf 55528894341157) (lf 55528894341157)) (lf 99739700883462732043010058) (lf 2105589) (lf 1035922479140896812))))))
set_option maxRecDepth 524288 in
private def p22162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32960878490994703f40c04ca1873a106a64fc4a90be117b62b385ec993b07b41304c9b80e601b420c4c9980e601c464bc50f0af5325623284c0887301cc21c80a6988f011404a4c11870e0fb462341b1836203746084c9382fa020a648c4dd0325323e01783e7188f0f5c6238062991b00ec04a4c8b8b6a111c2d04c898b0e10ca643c0b1015e168a2a4c32b025915160d2830d024903ae01180eb01da0f842a285490bb13216270860a872b0e541c985d898a7308c1e0427d84fa314a641c2e5060132060318c7f987602122dcc5b90b6e182a632c0c718c931f626f860a98f70da41768350989f160414242a3854606f46274c79837a2f7a63bc0e702592b5e0dc805915ad31d60e3808518e718dc3304bdf85622f7a638c44f07bd31be325863898db30a40e34c6b871231a622783d898cf110c6314c6580523112631c38907b131861c483c098bf00941e14c19814e306262ec51f0409316e23f80fe98a710c404b4c3f8c5a311261ec0d9085a025a613c389078918f631e8c4498470e3c1c685d898430ac41b44c1f85be0be260ec61517b1080e10186690ce50c761d18480862f0c5c2e8831c981b307c1eb46a580da308232ac0530ca91a8e0648c228d43066460e41a1852a0682110c28f04411a7e0368c3c8d3b0174629469b80da3032033c04f00cd018e027806282c301bc0b0408780da021a12bc07104ad058e037816287af01541eb408380da020a200c07308010496028812487ff01cc1ff408580da0212004c6a100111a66350869a8cd31a84334464b8d42192a053c6a3014d1a4e35186928d2f1a6434f46858d3a1a5a332c69d0cc9188635286208c471a9434240098c460022310c62100110186066804f00c12fee2708bfa8ceb065c33a42a780f20a9a2fec5db0bf92f6e2ed8bda97bb176c5ee4bd180ba2f4204dc0750135025e03a80968a5f177429743058bc20c12183c5e1060d102e03d840a881f01ec207423380b608ca130c07904c112462ef8490825b0164096409580ea0252049c0750125026603a80988a5b177429645358bba14d2298c5dd0a6114ce2ee8532892f177c24b44938bbe124a247c5df091d12562ef84948607178418143098bc20c22180c5e1060117de2ed85f68bf7176c2fd45f98bb617e20b9c07702e50f7602e83dc87bf01741ef45f58bc617d25f1c5e117c52f861c88be09783016c5e04ad7856230b2554c5830c15018661f80608ceb01bc071817702c119b60678c268cbb19740bc817715191976554817b15ad096614780d106da0afa0d0c071034209640b043e180ba0f8212cc2590cea197232bc6a30cad189600486250cd93166074802681ef049c07b4c5785561692111c05304453156168845e98a7037c22180c498a311ac5e64c4f81be3042610cc21010d313616580c48c9b1a743264c4b86da0712624c30d0c85311e3458628988b013c0304c37854a30da621c079053e0312206c07b0819104603d84109883016c15080c48f430db43d04c1b888a13ba60bc30d0001303601480868c7b18b433940a78c7a029a32acc0d0445000e18680028587013c1614069809e01a2161c02d00c10196027806484430db416140038532000602780010d3219b411080070006305a000c04f0c62195400046918012029c60d86208d0f1a8434346818d021a42610cc21014d18fe31f80a6987f30a40e24c3d809e031c0418063187718b431c425580e2095233ac69d0ce930e625285088cef19dc00486258d32189261bc5b50b45191632280a6986b0cac18c4c3386b20dba618c33b06f101961f9802f00c930be2ae85ee8c931924352862a985b111c0624c2b8566093a337c6a30cdd30a6331862d8d4218b2613c0530056018231bc6a50c6d302e60582c08ce31a943384c2583be0dfa611c19702f2029c0428c218c7a1a8c31a47918f061e440ff87c68c831904053468d814e0f5c32086a10d19307e33686990d1d00060308001024919ee31b86a50cf519fe03d865388820312321c643014d194635086508c87190c32981248c4f189c33f464f8d46193a60ec051005a03340308c09814e302431446598d4a1962345c6a30d15306e352863e9833197c0e34c17824a018432786a30c5130563308c138d4a1922608c4450189303e2878574981b19b405386270c89302e053867918131a8c31e4c0786aa1842601c5e118053016231848298070b9418145f58bb618542fa4c018bb60cbc2fd41ef83de009a5ffc4e50c252ff608685db05ce0ce41814bfb83ae043c0c64bf988d612fa5fbc33517eb177c173811506052fce2ed85f497e30d341a782f304c1022e271808b03ba063a153c2a704c12fbe1ac830e97db129c5f5c46309012fa6007802307812f9e1a6835117cb01e40f682a904c110261c884088bfb185c2fe43d980ba0f62329c69d0ca52f8e173830083e302dc05e802683df07bc0f885d897c3017422483d897bf114c0624bdd8c3217f25edc5e30bf52f662ed85fc881301ec224840889ff141c27f860a97af13dc278860a97ab178410a853497a701ec1c58bd287b7110c02e838907b52f4e20f844108112f4622183d8979f138c3054bcd87fa12f25e5c4db0c152f261fe84c081eb03b407a818c978f173c2e48617065e12d42fc4bc588de11c40134bc3857216c25e0c1f3054e08ca5dfc2b904d9) (ReplayFast.packedGroup 6 0x2af4536c0cd005a0b0c61d8086942f285c5d283f5174d285e1f88a1694bf28844fb83f113d528861f383ed07d62eaa50ac4e50286142227bca151442297c53683e707d613dc24684f1175113de5108a5f09ee29b25d8c1ff05fd13de1f383eb176613dc5d84bb3950627ba5d8c3eb07da0f9c3058a2d175529b65108a5f14da13dc02e84f1176a27dc5d983f317622e925daca5f07ea0fc45108a6d09e213dc02e8ba713f62ec63058a2d817a02ac2158a2d08bd2bc625584a70e7d29b602e8af089ef017453684f715e32ec41fa8bb494db0fb41f584f71775297e5108a5f017a02ac02e805715e2117c5368da707d20fbc4bb8da914d11a8e02d86a29b4f29b46d38a83015602f422f8da9945a2f5a605c26b1815369e02e8057150329ec1f18a7094db02ac05e845f09e213dc02b897b00ba29dc3058a81145a0f945364da58016334c57bc5810c152bc6510805d00ae2bc457b8b9794ee29b41f28a8095ef2bc402e805715ee29a41f78a7a95ef015c1f183e914e12bc65108a5f08562f5c541c0190016177c2ee83c494bf017402b8a7f14f20fa4541448d8032002c214848d0781288650a8057144213cc0a48a5e8e3705b46c546f98df21c6c1d28732944328841f383f300ba13cc5da4a21942a13cc02e8a2102922e5a510c3ed09fa1404510848b175928865d6801900160f141e085dd1551286653083e514b1285e1f98bb2942b285402b805d143a2bc457983f509e62bba50aca1507da0fac57a84f315ed285602b8059142a28645108a17029e127450f4a2180ae288402c81bf150b13cc0aa4a73950a0f945394da38a2614ba3a6c5650ad61d32351c057049501be03786a28aaf0cd408f45538aae17342a94da180ba36841fa83eb173136865ca83ed173931be63783f307ce2e62637cb8907da2e4258cc17d18dd2a6e54d8b1902f62a9a54dc17d02ee2a6a393c5dd0c16160c2be87268cab079c32a4a2d8032002c2bf857d078528261c383fe8dd7119424046d18da21bac0ff8756940f281c504817b1459281e0be8177140d367e0ff852698df021463780fe9b3b15f4296461985a60dfa194c5e5065218626cdc5850c15323e1c18c8e9b33168c2ab4d978b22183a6cac05b00b21794176831a9b270d643094d9189ae05b40c64d8f88c6170a6c6c5130aa9195614686549b170bb41a64d8983ce361e14d82229b0b004c00c801f004a2f142494d83816202bc2d24d8181262f3c04b4d7f87321762204c4c5081135f6150827503e609826bdc0f30259060e04081829af3187c3054d778bca0cb42fc4d75874e35ce28785209ae30c8c6014d6f874a15ac2904d6d835e347223ec5bd08fa14926b5c609031e063402080969ad3144c2964d678abe35962868520999f333c17d4d63896233426b0ca4916ca0f9c5b34d5f96ba2da42b98b7097bb12d45ee4d5d83fe09b26adc5110b85356607c84829aaf01ec03b84d7099535561c386909aa70cec30cc6190bed35460f281569a9f12ac3814d4d83ca0dfa1bdc1e506f5352e1d48480958f15f43054a8995a62b1c0bc8a88954b01d403c82d31549352616f82fa95a301d403b8d48953f03e40c84a958a1e148a543c079152a2a1c0bc817b15a12a1e54a807500f22a1c0bb8a9e9a9313740ef818e98230ff42ba4b1780f601dc2698ac4962703e417d4ad587fa15ea562c46d09992a962c08282952b01d403c8077152a2c4c0be8ac4953300a421a8c1095172a645458ad502f62a9254cca99162d351e2f0860a9a8b006c00685e10bbe047a6a1c02900c630ec34d4d4180ea01dc26e8d3f83b6063a564c2b30b5d2a66564817d15312a2e0bb817915152aae0bd8aaa9a7b011404b4d3b8b26184269cc5d903ee0d4269bc073086e029a69ac0cb01a22822699c111061134c60208d2f81ae09d404b4d2d835e0312695c45107bd34a62b585671205349e2b085650aba23f2692c5911215348e23284be95cb143c29247219a3a031403b83508df32b9437c83a70e412b961d483a30e0d2b8e15c836e95bf2b8c572857315bd348625d83fe9a3f152c11940e5833e03940b04c5b806e316a68ec07905520312324c3f108fe018c32480fe9a3718843154d1984ce07ac12a4d178096009a68ac1e904d20952689c5191a23179c2ec467b887a14e41eb42c18cf60b02687c1b301de04b2686c0810839342e2bb8d0986aa31ee129834a868b0d1463d4d0786be3416176834a9a07138c04881929a030a8c1bf4cff896a17f2671c1e509b2338a67ec50d0a4533ee25a84dd0a1133e6166837e97bb0cf45ee4cf7821a0c0a67ac20d060133ce26c860a99e313642474cef8b1e1842676c339060533ae2e9852c99d30aa41b44ce789d6102a672c46d091d338e284837f05460dea670c3a717d9337e23184a7090533762ed86170c15336e30a860a99b301b40388cd783fe09c21e4c5bf0a490efe1df8013079133562b485b099a7036404b4cd189a611b42484ccf8b7e1482666c2e706a1332e23684949993187416b85ba998f186c3054cc589ca183a661c2df06b20c42660c3b70a6532fe2b385ee997b12a42414cbb8b1e15e265cc61f03be0dea65bc4d7196b05b42644cb38a2e009a658c61d05ae0dfa657c61d0c1532b628b8515004d32ae23684c699530cec1bb4c39837e30e20eec1dd03a20312653c4a50be1)) (q (ReplayFast.packedGroup 6 0x402b863d015616d4539805b00ba154c2db834100ae038402d804d05a2090419a85350a8a293c5388a450a820e0c01b81e70d5a18946c4454580ae0f943a686d1148502ae05e80ab08be151427e85010c9f161c305463d92fe0f944ba4545817602ac19d82da8587015c51c83e51481021e18f8557029e00541f383ed0c7a021c15f8b4a810f18f400a83ed063e155c0a7805b166a18f400a800100560c7c2ab80e1010e0fb40a7804d155e031c1618241165d021e31e831f0aae053c00a80010ca2021c06380cf1541021e52e8413029e193c250808709e62ab2043c66d0c5618dc0158545010d193e1f68b3c8a8b038433686290c9e1514315863707da00ac042826702f62c745a383471671194631e801507da0f9c18f8557029e2d2a31ec01507da0f9c000831f033203340158019001613cc25886510c7a0f04209875709422b0a328c2bf0c7b12845d642bf95060afa31cca19163210d41c386350d261bac1ff42c380da079c16183cd1a350c7e000805701f2016418f81548c6305f40bb8a9c863f13e400a831f094200541f683eb17750c7e18f849d00290c7e00080f900b2015c0aa801500ae13e42508a7e843f173c2eb831e824b00c403680e10332286406486390c6a194400480a7043e04922abc00101f2016402b8a270a06056215fca2d017a02ac216845f0c36155c3054015802a0afc3934621883e2f4c66883c0857f188415f84fe8c43140c02e8aba873f090429742bf80ba2a0c4fd81a587e627aa00ac7270002017400a8b3f057e2cec0d28b4f00ba26ac1fa89f71699069602e805915f6038402d8b330056013400c800b154e01b406381a50c6218e4042841304822cb416181e70c561884609839f01fe2d2423c83c08c63017455380c71349069602e8aa7018e016457d805b166600ac54d8631168a000e0d280028c6301741a38b370c6209a41208b2c8c63016c02e8b3303d60a4c063863d04a90afe000805d00b2005457d80e100b62ccc393866d051a18a4337864f0a8a2d1451d82bf154e2a6c1a38d19166d0afe0008727002a017451d817500b22bec070805b166619b4314864f0a8a18c4313828d019e02ac005809304c60dc415f4a3b80ba016457d80e100b62ccc336862b182618dc067802b01fe11e451d8b4907e62d3a51dc05d0032002c1e08413085a02145534a27800203e402c805702a5005600a819900b201740ce8b0b0002015c07c8a84934b00ac61f40158e4e0004066802b134a00524fbc4fd1581269661f8662802b1c9c06681c7017205d400a805d00021c9c4d28a9b02e613440be80f913ee28b455c83f3157927de02c805d131a015c305850102a926960bb817500ba015c07c80b90156016400a800b012a136c21689a502e627dc4f58a2693ef02ac00580950846136c02e83f1147617244fb8a5989e6131a51dc0ab0016025426d80f900b2015c513cac102a9269602e89a516522b041f88b2a943305f450c4a1d80e207ac3104a1981920212507c64b0cb5155e00c800b0aad1d5e0be8c748e4f015c02e8059144e25dc00080f9017a00640058a191476066450e84fd0a0212c425a872708b20f046d28a69141e00dc0be80c9038e1984205863714ea1054042472780ba015c53d80bd0156117c20987570ad615b439387508eaf017402b8a7b12ee1dcc2b48aa90ead287650c805700b2055250dc03101922c6250cc05700ba016451384f90a0629e424d8a76891b137c1db8ceb0929000652c848d00ba015c0008a1914b5000652c800100ba015c50d814914392b06280860b0c0202f405584311b4a117a512c0bd0156117c2be86f89437123452c8a1b0001288e02c8057144a0f945154a1b9446015c1f281491435288e02b8149144529b66368c4494b32ba41f98a6d1582296402e8af2958312345604ae980ba12345368b89000205245744ae78afa35a2560c05d18dd29b6246805d18de000424683e707da05245764a5d8032002c25883c094b305240004a1f8b22150a50ac59109ef0d64308448d800213f45418a2d06eb140430540018032002c0008375091a13dc2abc42909b20f0227bc05d00ae13dc52d83f1171113de1f583e314b112361ba800100ba015c5738a5d172a12341f38b8c86eb000400c80150016136c26e84d9078213dc2ab837489ef005400584f7023e0ce457844f780ba015c27b8a1d07e22ba227bc3eb07c6286a1bac05d00ae287c57783e715d5000602c8a1500020fb41f58b0f09ee1284000ca1500ba016c0008b7307ea2dd2000ca1500ba01640008b0907ea2c32000c375142a01740008b7b07ea2df2000c28d142a033c27b81a70002305c185849b00ba27dc5d18a6d0c162aee5168a1694db02ec05c861f06d1285627b805d00ae285453b80591749285627b8b5900ba016402b8b568a0f0fa41f78a6886eb017402b83750a0e287450f83e91445141e1ba850707da0fac57a450780ba2bbc1fa8af286eb017402c805706ea368452d8a5d12e20f8c52c8a2d09fe056a1bac4f7142a0dd42ff80bd017602ac2dc845f04820b6c283841304c62aec5d38a2107da0fac2168b5116b629b45604ba789ee016402b8b59174b12845144b59893213da55dc0ab017a117c02e805900ae2aec53b8b578936289a55dc41300ba285c2168b5907ea2d5c5a68a6d15752d6602e8b4f16b2) (q (ReplayFast.packedGroup 6 0x32ec4a687d508ca03f43b24a57929e1f5c23280fd090628ae253890a8e77116412983f90e76116421083f904a6327c5154a55836603bc0b9483786b220da529c38b0a59294627384bc949703f451ec4650909266e232804c8843185c2ed84210c15218e2f1854e8fa7163c2c989028ee7139c6c9476b8ad617ba3a8c5f10f99190e23187d289ab176c66d400b89aa002a2f6c64302b5135604884d502da34fa005c00b0bd91cee4308cbb10c5150e1e885428e6f163c30746df8a8a241a35bc1ed0a5d17b626a84c908ea174c2e48461080a094c03d83f904ba182c36f861b0c2e17b439d893d0e6e24fc0138751197e24ca2f6c40500f60fe42f686b7004e1d4464f8c970d7332ec4ac46b799761ae43e987728bdb1adc2f680268d6f1dac35b87d381fa32f22f6c751133603f43e987d50bda1f224cdccbd0ecb120c25389088e7728f43a8802719761cea3aec0fd1a911b7e26a84c90b92182c12e84750ba61014129875d0c2e01ec1fc86df004e1d4442f8a2b0eca21ec43785ed895217b23b2cc970af2163c438475d89aa13242e48cc68ea30eec399c2190a65002e201800b0c3601ec1fc8a4b04a61c4465d80010e291c4600087108db716fc17d46b38fae03f44a0400b8db61354201825300f60fe430584590dca292c2ee800b0e6628cc02d85c70b8a01742ac85dd0ea21acc3b2875d01fa16444cd4a4f8b221842526c1ab01891b6e26a840304a601ec1fc860b0db6292e22d8a30948f07ec17f4a4581fa0bea521c58b0b75290607e82fe947728ec24146d580021b5251fc2110a6928f664b8cbb12691d4664b8cbb0ea128ee2de857a8d671acc64b86b68e671cdc64b8732947315a46ba4a37855616ea51ac2d3186128ce074811e8db7177436d4a3184b605bc062485f90be325c4304a2f890628b62e082fa8dcb0aac2d146df8dbe32ec37246db8db6325c36f4a2b90fe32ec43e40a181920282510c3a51acd287606681c681d71144075433980ea0ce2029c0531439285e5108a169453076c67d4a278aba34a2512c0311925095614a825484430344110469f80521a7a3abc4d70ead1b8626986e0858706dc1614a198062286230cc61d0c31288e2ad8cfc94270abc68f4a11837a308213ec0d904f91a6e063869a941b0b9c1a54a0b821a35c2392c72513ee025a503c40d08160e5c65a49f78022004c4d2c2610186102a260c5bd09811d5e0b684ca8ea71104205474f8c121d360b6872989921c9e2eb83508e4b02bc0588261004a102a391c45305560312356c5110af51aae35686aa8df3079428446ad99361ab2373c0f905fd1b860b682a68d5b01cc03886ad0afa160c3928cbb0e511ab635687230afe1d4c3a786c980e601c465d46ad99b21b242c386ac8dbb0bb418c46d186822f62364cc990d911ab664c87248d571aac373857d0dc2326436e46ab80e601c465d86e08d53178c336c3410bed19ae2f18d528ca30b9c1a6464398ee057231ec0d9013118e6023811e8c630ea457246258c622aac58d459f89b212422cec4e718a1155e2b485630ada254a2a2c5910b1e2402214c84711ca03f43d643cf8ab615a42b38904879b23fc69388f88673015c0698bde863f034c64642bf8efa1e041d4877e854f11b426442238a36009a0f9c1f3054d049619c85f681cb1374055c61b15ed02962ce80c30b3d013616f85c2802b15046c3400180b200540268001014a0fac1f68b0e814b016402b8a2907d228aa000c04d002a000405283ed09e6140c02c80ab01ca067458840e580b22bf2055c3ed0a06016457e83ed07ce01640558b0700b20afc54940ab819a00ac0be8a6c814b016402b804d002a25941ba8a2d144502860188756810f19ac111404d802a00042ab831f010e0284072812515060e740a78a5d082610a40558031094a038402d8057009a28c452680c90c71013603e8057009a029451a8a3d1a6a0a3421a8387079a069c2798a3e879b0134052803100fa01b407080570c860f3c1868637143a28dc0428a33068e281a052c03100da066406480a51431049602b82bf094213cc50840ab8b7202aa072c31f01ca0282052c637079e02941e68124858713140b940e5883e2972050c087063e155c00080150a8a03940a782c309e618f41c180370c4a066402b841308461944050843b0eae2842328c05b00ae01343288a47024a282a328c19900ae03443ab86d08c7b015c3544625817a0064205437589fa0dd2072c015063e021c31285450aae053c00080e100b6015c02680e50c7a10d43288a4b1472294c532828d03320344624465180ae0f9452083e500ae295c1f2805b00ae293c068819901c2015c026828d0c860c34533463d80ae1942072c015063e021c31285450aae053c00080e100b6015c026863d147a29345358a5503320e0c01b80d1051a0f3c32c8a1d14a20d1c517817701c918f600a8557063e021c000863d029e13f42798501096219b43058387086a015c35584130d5a0f94520805b00ae293c1c3843500ae013409286d189422842356c05b00ae01345258a39024a2832355c057144a1aa62508a6e8cdb015c30285dd12ea10cc37c463d80ae13cc4fb84a112f91896312807300ae18f4211865194d60f9453e463d80ae1aa425889f70d560e8c4ba462580da015c50683e514250f3e1e7863e8a8b021c18f8557002a) (ReplayFast.packedGroup 6 0x1e3415f86ad0f790afe1fc87c109861efc5538c0f0b16154c10e8cc9045a1e8c3c5879a8017002c0fa82bf102e244c3e7c0810f4b0fe420c42bf8d5a07d400582be8f33010c04d42bf87f22a9c15f84c30f321e7651d890f122207fc60782f90b160b7c2a9822d112d1e662618813102a303c2c585530f3233243f94799843a08b43f4878b85be2fba15fc7dd147621420fac4210e9a002c0fa878b057e1ee43c2847d0d5a1f2223ec1ff075211f43ea85250b7a143424087cf094a17d223ec5250b7a12a424042bf8d5a002c210874d03ea327c3c583f9057e1e74683847d11361f34261866b0f8d11f63da89f70f32143c0ff847d00991e7655383f9140e226c3d287cd0986176c22087c70816178c1cb83991552153c3ce8a318b1613da503caa707f21eec3da8441181e130c205858b0f6e0e6443142bf87f21df415f8416926707fc60f491f8f6a07fc5d885f108fe2b923c5c7790d5a0fe43c9878b0f1e226e1d48c97083609a4318474d89ae1d320fac6ad001607d449983f9140e03f41fc88271476247c492889b0bb60bb42f2844108160e5c6bf4827901a28c44134a078bd603f40ba8a07146e020420d83a9154128de5d8891e940f03f44068827075212a4243493387f21ab442c41f58d5a07d242fc1fb1b4507d60fa800b10be24cc07e83f9147627de1fc84c3176226964908acf123924ce07e83f912662abc41484c3159e2092499caa707f220244078c0f0986162c405886307321d4a42fc85f07f228ec463c0fd0be20bfc25681ff11b9217e07e88570be20bec25685c1090a0ea43fe4857901217bc17f82fb0a3e2bb20fac1f50d5b28dc3a944c38a22164c2ba41f588422a9c1fc81f509860d3c1a883550ba2175442b86ad0407080c64b48579a7621b4203861083eb002c0fa46ad90ae303c203c58b0a9d07d61fc840703ea1ab4101c3a9181e0a5c20d8631010201fc0f482031a291ab60fa83f9154e01ec42b8c0f0b16186c2a985bb0882037c2058c41072e05bc26441f587f207d2203cc9703eb215451d87de828726944fb872503e601ec503816d031e030c060840703e213240c88bf103ea173c097814303b20c6c1b444218016269457584210d5a217c3e084d709aa0d1a42fc25307f2217c30e8afb192e1ef242fc25307f2325c392807b0f7a231c26b8a0702da063c06181bf06e20d545f846ad8842002c4d28aeb04a6217c49981f304a62a9c1fc86ac90bf0fe40058253134a2bac210885e9267205c4898af312651ab664b86ad0af224c42c5855295f7135c52ec16d0c161724264489b901a226c0ff8a5c95eb179c36e4aab904e247c51dc081083115ee0ff86308843002c4d28aeb0e4a07cc1298aa707f22bd42108c9f0af61f54492895709ae05b40c883a9099203e423084848af7325c2bd85790f9a142c288858b09ae05b44a985590b9e1322210c00b193e2bd44d28aeb04a62a9c1fc842114762aaa57ac6150882102c012873b8e760982555c82f124a2bcc4ab4a3b89a203f412983f909aa325c555861b187228ea555c82903062482210c42110b2325c2bc857b1556162c285886295e707fc138c08104e126960108023134921663f0886f10b20ea4578c08108352bae4fb8a3708161adc0f84adb8086025254ec2df15b50d1e49f8abd0be1002e0058a9d068e2baa577c22d0aa92bb62e0848495d70b44107c2810506083c06c809490af215442b8ae98b26303a567c5f5094a28ba1a3cacf068d2b6e0fd82f8959f17745614a91959e2b6c0bc8a909587186c560c4d10c152aee1fc8c96955f0ea420b4aab90de1ab44364751945a12121a3caab04a6002c5538a9d07f20d1c3a88c9715762abc55ec4ab11d12aee2f88aaf955e24fa3a8c9330d5a24c42bd85790a1616fc2c58863126e17c417d84ab08510d1e55783468ca703f43a843479556094c0058a9d07f20d1c64b865309521f544928ab981fa28c61d4875188c61212329cc970ca603f42f889250752121a329c5f10fa90d1e555825300162a7403d83f90c3613441a38751094a142406e84410ca628c23a8cc0501fa1d42550c9570c861f221a3c34715412aae5558aaf89a21352555c3f90016094c42f8aa70842186c268860b0b8a171c555886f10b212a4556c4631a952aae64b85790b16164c2a7886c95530bb46894aa7872211242054aa18992175c1a6434780160d1c26483970ea52a7626b816d09921ca423a839704ba102c0f8808d0216064254dc21105012a4e16f8a8588d6170a005c00b08460b441414a358c3a28d2541c5670ad6213253fc4e70c2529f62f28c0094f7159c2b587b08823110420840f7820a03da53cc0c106d129de2c78a7589ce183a539c07b091e12441c58c5894e3159c2b4890894df12c42474a698962142238cc4a50be21c4600087188deb000437a46538e22325c0008706884329a443e400b8842002c3294a6d86aa0c3a52ec2df05f9194e12d809109c6297403d81db0ca5297600c8a5c94d7170417c465388b6063c0b2865294d3325c4394a67845a154a532c4ad0be1297605e841094b705a4080819094a7129424144c1898215ea51bc39914a51cee14f8a368d6f07dc35b442188b2108412983f90e76295c52d8cbb11d215b42f74a5b997624fa52bc94111d61d9625585f08e771cec22c800b0842327c12983f914ae)))) (q (q (ReplayFast.packedGroup 6 0xda415882ad0aa5310619d8cb0987f159c2d647db8fb621f261cc93311392a5634986348b5b2a542d682651589045e08b8213060d30c60ff8ae508fe0bfa610caad1235305e2bf8bce982b0d5453f4c1382be2fb62358b4a94a72fb460745fb866e0c0c52985fa961b0084586410b89ae05b4202810b161530060af818c97f70d540af82dd0699226e1fe889a97db2efc2b9885497bf0e742924bd98b1e2b125ddc50f0b8513562bf84d4957734e43dc49a589ae05b455d84ca83632ccc3dc8351069a004400b8143855206c426b816d0286132a085c10b011e06420e7c4d702da2ccc5ba81cf134a132c213c427031d29ae53584be976b15a42d54ac58a1e15da433c4e102da2b12429c867155a214a5d9c3a90dd5294e07c8a528363334c0d8818e975b08545d5c33517c52ea61aa825314192e9e173833519ed2e96225840c974708542984b0f85ce2ccc0138b0f01760da45064b95867a32c25bec0450321227e462858f113d22964a388a511962dee2c784f6835f2dd405681af1ad52dd61a88ce906992dce15c85ac96b711ac5e44b5986d22fc25abc2b90b1e16ba5a8c44b08152d3e2be8da2969b162c6624b4b89ce12fa5a4c57d0a6903560c6819101aa025a5a3c3a317d92d162328bc8967b163c2d54b3b802200941e044c187fa130259cc5dd0a26344259bc2170a69104627185830026023c1dd8410965702cc4d24b0f96562c3a59ac3d90aa52cce03b801d0f712cbe03e841c965b14442c68576965702ec1304b29835e063258ec56d10912c6e43d856d10952c661a6834f00f22c2a588c07700f20d3a587cb0b004e2c360b487b896170bcc17a802683af075c0c980d302a92c2608784e103221ee45fd8011012d2c1e4af82b9105d1046208843295fb0a7c1304af581fe30540e34aed8716102a574c5110b26342c3084acf8bce08b4289855095572aac25f4aaf87fa130a15fc5e7057d2aae0af834c953f0ff465d8a7384a6244c1a54a6d81f2291a533c2ed18f529462aa855113ef11441ec49a5817e06f45f8489f89ee227a48fc5dd0b062f3a3dac2530f69244e1aa8cee88d31794176834b03e611a2463c07d04dd225e2c183b71ad1218e15c8aee90b301f454f46b78d6e098242bc1fb0a61215615c85ae90a3144c29848279a0e0d7c4fb481388d62942405c80b0ace15b447d480b92aa15ac48347e98082024a3efc5830a591f7641787db926622ca234c32f0db9002e00584688f9f08f42a947c991561f1e49988228f83179c28d85d88f6f174c2e787b68f7b145c29647b986a20d3415482608f0b177c2bf84df195d17062e087848f6f08bc2ac47b586aa0d3a3c2c2fd0f0a14923d2c39d1ae51e76269846d091e33441c5804907851e6e28b82090a5d1e3628b820b0a5d002e005846d09a6132422c878c8f270e74572478f86561aaa3a9c38b0ea51e36220840b004a006400984b114e51e161ce80f909291e0e176836506951e066a485f101f21294248477f856630ca3bec5db05da17942ec469785da0d4a347c6970d1d1d3e23f83c987920be2005c00b08d11ca602583c48d8f164c30746ab845a2bd233bc2dd069511f6012826088d3110422c840c88cf17142e3854e843b1104206420389ce2f32005c203001615fc2c083f90e9e087448987c11476205a10ec467001616042bf874f040608742be87bd07f2303c23485930f7d11a62be87bd0b021dfc0ff83f9181e162c60f8a670f35087623484670016080c2be860107f211f410e8a3b0afe245c0ff857f0c02108460f8896843b15fc553857d0b020fe440d8c97181e2bb4129858b10c6154c53385d5043a1fa41a582df14d911f649b84c30d5224c2234c4670406002c2bf857d0b0211f42348aa707f217bc2ae879c88fb16042be857f08d2143c4038d6f0ff111a655383f91026130c3ce4467801616042bf874f04061f74428878d010215fc3d288508407002c2bf857d0b020fe43a7820308ce1f243c9878508fa1ee2233c57f0afa1604555885901fa2ec407e882684070fe423382031136002c2be85810afe1d3c234860107f2130c3e38c9f0d521f32234c2030f9e119a101c4670406002c2c0857f0e9e11a42be857f0f6a0fe433b891f0f7612d42fa467795d21eda234c20308ce002c2bf857d140e03f41fc84c3118e2692233c46708d20fe4557446988ce002c2c0857f0e9e080c2be86090c021df407e83f9192e094c394815f02fe06fc07e88570a1212d44074467801616042bf874f0406119c2be878101fa327c567882888cf1aac2c083f90f1e1f6c23384c30f05119e1d4858107f203f420d807f0752303c64b85970b261b1c318848503fa345423384690ced1f6e2bf858115d2202a3c7c57d0b02130c4124203801616042bf874f0afa0fe4101878f113615fc67088428f1f21543c78081083221523bcc3671a39080e00585810afe1d3c005858107f215f42bf87790fbe080c3ed474f8c12050c3a74a678afe2a9c5334afb8a22164c2a14aef86e62bbc1394af38a6a14bc1dd8cb295df05f417f4aed90262ba440a4aeb85ae0de2005c45900152a862f3831a946f179c5774a0783fe29024fbc1f30db9243e0af835506a51fce68486108f47157c6ba478b85b23132356c56b1ae910862f2832d865a17da15fc22d186907d60ff82f8801710843a681f50016) (q (ReplayFast.packedGroup 6 0x123c0c7846d06c100662f880188e43343c0c644b98aba159c43b43378ad6159c40140198216137419b84b9003113560b684cc8033042c2ef80190c36305c3ee833703b6075e30d84dd0a12207422b84ee8033075c1768835021613543ee881f0216075c17684d50fba20d400c833709ba1cfc3908793003220d426a81d705da042c3ee873f0e421b9a3eec46d02da1ee401287dc89ab042c19b885c86c3180426a83608e7f21fc4358a9f10b5075e26e810b0bbe006419b883510ba1624305857b03ae175c16e873f09222c4c40841d782160cdc42e81db09ba043c58484970326343c0eb8d3c90bb076c26e810f092e10b40c94835866e042c26e8cdd0b1220d42eb842b091d214e26684ee906b185c19b8d770216185c26e8cdd066e16242ef814306c205b40b284d4902321ac273886b18a2216a3eec4dd0dc21f6e67384cc8efb20ac0ff88788e4307fc64688228b6721fc3f281af109d15ee3ed882e828713745ba81d102850d8626e8361030a142225cc5d719490cde258810a860f115c22e8720823721fc2b4884e8033042c173811b06060cc400c41178abe257200cc10b00320b9c08d8303064213742ef861b0c160b9c08d830717ce05941818b0d066e08dc587846f092a308c1c485e90b66154a00cc2e70216046c1818321022e11a4173811b060e2f9c0b284dd0a0a00640c98043040e025c057836904c22832234c2e702360c1c5f3816506062c3463a859e822f177c26e860b0b120066173811b060e2f9c0b28303161a2ccc26e811708d200645874469840e31bc62643618856125a0d8c16d06c206c2085c5f10215109e626830083eb03340314143884e063a085c4dd0286172c17382ed08d2042c30d8c170c1607d43ee877d097215ec4928bb3129915ee2bd86eb0fd70ea465a47dd927e2194451850f0efa2a4c497477d83be05b42c6c45d1ad507d626e85cb0c36182c60b82ed05ce16340fa877d0fba143c2bd84650fd601343f7457b904615ec48d47eb8dd60ea461c44b990b62ecc435410b828611a417682e70b960b7426e810b0b12182c39f84b90efa1f2423286eb07522eec492477d90b621f43f2889b10d51cfe30f82ed0bae13740b68cb7099a13b427584fb00f6102c0c78b59002602bc04b44b9927e2504497850f0b86163c60784b90e6d109e26e84310c1507d640d873f10c9042e17385cb05ba175c26e810b03be187c305877d03ea109c3f5882f03fe118c65983a712111fae2878a851021109e0b68427099907d616e81f510351df6432887d0a1e363a085c2ed05ce0b743be810b0fd6143c4a688b30ee6235a3f5ca850f91042e17685d709ba05b465b84cd09da01ec5ac80bb02151df6420887d10fe2dec41c473f9266228a336c5d117e5163617685d709ba05b465b84cd09da01ec5ac80af03b635aa234c5d108d1150e2c6854288d3185c3364421926622220fbc83103fe21fa0d7c5690b1e16b20a1c469035e050a0d8c1df09ba1ee40c7801119a5050e0a181b1191a30820d8c4dd02da06c20a1c143191a24ba0a1c73f166613740b6834d0f720d440088142835f137466e8589035e077c5ca41af835e05b40fb8c8d12322ab449541f7835e05b45fe8c8d0a1e185c0fb842108c6214c0268d4b113107de486885c835f137466e834d0f720d440d781f7178e1df2234c46908b21faa40ec16516551fae3f58361103a207e646894c903b1fac6468361125e20464a78a3911ed1fae40888d7191a25343f58b07105e13740b687b906a2097c1298cbd03a2231c0c7481188b220423f5c57f0c3605b43f580170f7120463d187fb991a253c2c787f58c220d5465747eb89ba05b452e834d06a2022c27584ed1a391e8e0b6834d06a2094c1548cbd09da26920e7c16d039e0d341b2866b86ce32f22fdc1650c2e28a426ac45509dd11a664684dd09aa11a41b08d530bc617ec479894b128a15a41e8850d143d17ee2fd866b128e1e8c47a466b8cd620743fd855b1ae919ae2c78c970b5a15a447845fb8bf62042058c0b109dd17ee4968c970cd624a21b0c16d069a0d841b18cbc88d3137426a889f0bf611a41aa836506ce32f446287eb08c612041d388f28fd71fac67788208fd72b8c2318481074e23d22fdc4dd09aa33740e785fb0bc61fac3fa88a7129628544a247f595d222923f5c8cf119a1fd464b88ca8bf7137466e81cf09aa23142fd881f114e252c1ac8ae28bf7137426a8cdd039e231444f85fb0fd624cc27b858f10411fae3f588a903fe163c52945fb90d220d423185fa90d3137426a88c508c6137426a848301f233b45bd8868918b233c46687f50b1e16b42b488b8913f137466e84d5113e11a41aa836506ce32f4496881115c6231265ecb3302da1ee40458017018a100c2758756913f073c496889f125532d61d388e0921b24ac408890d11c607fc1d28ae490a7214c42e4cb389022b9449f4caf8696326e1298ac4992f156c2c685ac9143116c22a80c490c314442bb481790c222844998816907715ac41d4c8d89ce3232649c5d308de2942111c51904451e4e3c98496991b11ac53f8355155531de3e0802698eb11bc5874c6f978a0ec424a4c3f8b1e30fa575c3250c3a2baa636c1ff17bf0bfc17c80f90b7e2f7c24a45c183fe11842de85c098b330541a64b0f840e084c1908b0e989b081c10980269893) (ReplayFast.packedGroup 6 0x30c461ec369069d2dfe21a8d5496c32d8429e8b7e987713442664c39896a0d042fe4c3185da19b2579c179038d0c6611685550baa0c62467c07900ee3332438c58315e5100e20184eb098d1cce2c283bd0e65035e14280d7012921b628b820b119d03ee17180fb05f51a6e61d869a897312e4436856110e130862df82f8982f108c06c844108bd30360ef850897fb0fc44f94bf181b210b46234bcf8bba176c2f0887301fa1f325e3c1e518812ece2ff86050b752e5e2ee85df184d2e1e2ee85db0bbe2e1a5cac8e50ace23aa5c3c937128215a44764b05859608a4127430d96de2c141868b86970b162c5624b838bbe32125bbc25d06a12d660088c5e968308442c2852e966f137c1db848e8a87158c2a14b3385c20bea149c29705260a2c5b04b2b8c12063a07bc46d05da05c407b4b158962125a57ac0e103322bd2589c4d109ba05ca069c03b01a52c3e0218cd295b301242474a198b1e15da462c5851189214e56c885314312c362c185349613138424a4b078642320a56cc17d14312b365c1853d16c52af606380629547110c1ef4a97845a0922547c4df092d294e5478acd02f22b6250ccaa302ee2a5a429c17b16290736064817d143231cc0e6467d8562168a0e4c1c90cca19f2244c029010504ce0df8a53091604cc429890c826706fc529813309111d4e20f875289131364245805909122af444c88c6957b187c26c848b0a1206ec60d4aad86d6018254fc0df08bd0f5e1c3843507ad297605680c108bd294e0df8853064f187c26c84b102ba14240aa8491064e06ec6bd485381b6214a029c29300a5214e02b84b10676214c03b88c6947f10b418f485389b2187c0df84b10a1228fc19d844500ae0ddc0de885308da13ba51fc4d90c3e06fc2588509088a177c16b845f0856182a429c1bd088a28fc20f8852947f06f42228853088a117c03d8bd318f2021c3ce4a398b0a14b2514c44907220f82347c38b16a116663478598810f15f4664405380a6021a512c04b04350e3e19a838e85d30ba4013810306050e3e2be82150f362f542978305071e012408180268733174c26484cd07322d423b5c5e10ed5287e5e08248941712ec58f49a5869a172c1a78079179e161c5f8499b8056038c0bb80cd02c62044031494b81c6065c0b1494787e2105464042c3833a2872077c0ef0585251604a8013081519260158648854f134c153492d96d60c345c2492b86560c5a0f3c16d0699005621e81e7002924a62708ca49233134c3c0490d8676056a47ac4a116d923ce2c0861d05a616ea19bc51300ba016c19b41b1812206c2471c585147d233e2c18cc0867306f419c48cd8c2e28a2465c0c91449042e26b810a8f1b16143c645e589a63392196c5e50c2e0cb2463c61f19c500562a08c0d002923161088da2916301241e048a981ba30b2453c25b069d2296258859e8df312c437c489f817e03042d1489b80ea01ec219489980ee01ec2664869942e2e5a093c1270635217628988358bce08b452840d381a6025a416c515076a14b23bcc7791191208629a852f0a2a0f0240fc57d077a2cda40cc5170412089417781f8902f145c104822503f1204632c862a9003062c68781528ff7077c64847ed8292051c12747e3845216923edc57d1b46144c11687a5042e31823d2c5e70aa91e8e2be87938bba10823bcc4a711811dae1728d12839f12a40e7473f821e358a336c07700f20d422fdc57d0a5d135603d84d482d7173c528410b82d6042a2d9c04b0a5915ee173830289ab0e2c01342578ae6095a058c0ad016111ee22c8cd283e30ac42d2414389ae11d40b587db09ae050c264840b02d607c222ac46b08c624ba175c5e708aa1762150c2a10aa103ce18d80f30bb10ba617482eb004d1156177845488d3011461e445b8376056a22ac2f1004d108626e8cc6861304341844361970a2ddc1b68b40866f178c2aa41b189c632220a1c4d7098d042e23a84c8802f0064252801709ba187c0ef8509103a115422d84ef02da06c40c785cb011e10c46c0401788b2050c26a8019094a042c0a1801709ba282c53e895f14e221f40878497073a367c41741438032042c00b8337094a17bc51385e7045a043c649859e802f0064085801705da0d840a181d7103d0d8600c833706c212a461f84ab11d50cde0858143066d005e176816d01160d443dc834d08aa005c3bc433785da1fec17687a2828700642528a7d0217116400c810b028611a419b84ab10010cde19b84a509ba1082234c019094a042c0a1846908f6135640585ee88f711ec2f789330ad6159c449447b894a13745418421821e1e9424b4143821600645d3842109aa050c65f882c8287143c2bd85b30bf6159c256850f1ae611ec0a145fb9042266c3f645b3997e1f8a2bdccbf103113560ed84d488432e9c08580190842205c256884b126632fc4584421884230fc2568c31109910862108a830bdd10863b5842089ab13740b6818f0862108c26a87570b922f5a1b0c4a909561fe20ebc4a91579073e25588b6835f12a425588e282172e9c085857b035e1fdc4188b7b0fdd06be2bd85b3126622d40d78894828701343f3410b8032185c252866d0c2e137466e85db0286073c2fd40198032137408585df0c3e182c1b0858903be12c422e8d6b02da075a1b0c4b109ba177c30f860b03be14242158431103a))) (q (ReplayFast.packedGroup 6 0x1f2e54485588da308441688b4917e20a1a08fc0230026047a14ccbe90da1046e541811a852b0a6414a8b5c8e2729ec3e540f181e21c4a51fc1050226009a43dc19710f51ce62698ade81bb037439c499b832e266a193c02f14a501a606780688287079419340218042050a0b5c5d302d5005e28e80168033147400c4a09886a282241bc5c7106d1be630f86f89097187c425473581be1cd2201c4d10805252e0148abc925305dc4a548c789a632aa079c2f101e521f625888c68287003c0a1416b88e605aa3e0c2ef0f8107be02381ee90f70324579448984ce12221e1c03f147e10b4234821107860efc1c6892890eb032c605486f836a347241fc2ab19390b0606582c1010520de2e685d50aad1f862ae8900865f1774563422f865e1aaa0fcc22f03f11d2630f8d0119711aa625889288c2f2b2c354861710fa21ec30f883f106e0ae43f085ef10f61d242b3886e906f1aa430f883f06de2b2c354861710fa187c41f8355106e0bb42f782bf0e91212e26e8c0c8b5716442d546a995c22b2c43d85ab0b2221d442586a910f92b865658c39163621f256fc5e50ea632aa569c5dd1b351ce6223873890df23144374acb8cba21f4425c7651095197625a865c863b118c18e47db8fb62b9a37cc4d90df11ac62ef86b0839303440e44a9b8b0a0b3454d42d38c3a0b4a119c23317820d2a191c2e912ba164c4af42e98b1e16444ad411186460ba40888c0284e702041394a9189be123a2fcc16d0f7108ce156823283d706d41b4405383d6014a180c3010ba217e2546c4d919b907860f08a8c8a4730842914487874e121a0e4c1c904412a3616a837e951706640e347278c2a1c9a544c39507b12a1e0108025167621c41e24a5387e20b0c61481f49497038c3244a47886e3482513c18f008206324fec047008606424e2c07316fd101e19a84d9022a12442eb846f08e2101a4e0cc5703e20d2a44cc2e50ed631da074c0e902e5214e02080948aaf0e541ee43cd879a155c08b856b0aca254208bc55712b214742ab811686130cd418447b78afe186c5e5479388de20d23b3c2e506460444182420d841a2c1a3b0c441084610323afc60106f10b4e16983788eab16042c3845e8e9321d42b0887a8e8f161429947458622126c30941b1873a0fe40d847218e42054a3a1c56b0a4d1cf63018601086603640494739856234b239ac2a50b6a0b6a1e6c3cd144e0f3c4854425884a34f2398c3ed0cf51cae0ce8d368e3b037c38e454d896e13ba2a3c5470a9a176238fc2ef0f6e1f0238ec2a51859095e14b82568e2f12a44724713837204b2200c38508011c3e0cd828f014d1c0e6118d168df709640e4c36d0336072237bc85315111bce46487a701fa2102375ca8b0dd6214c56946eb86da214c57046e9940a27ec2a089c28dc7012c1e346d9818e350a36bc041023d1b46024811e8d9b1b3429d853d13f91b364e2853913811b0e0228b9682df05bc32846bf86a206d41a546bb83a6142235ac51f11c9197630a86d0880f313418241838a223042059cc3f178e02cc3aa8a908167060c35f865d080e02cc3b383fd0d9a1cf403d8075003600344678d410dd2047c35d8081113102ce35a80b28c4b08b412740b38d86060c35f8739016618941ce84a90dd518962898ba310a21b8c0fd8c1f18621bca203c0b3080e189439587170d7e1cf40c180b30aca12b43b086eb0a260e743ef46258d7e060c059856d0ac2189437b88cf0dae2b4436c870e8def02cc2b686fa8d6b244c5884625816615b432e8625016a02a416d86f70572233c35a46258c4a02ca35ac0b30d7e1ad464f871c8d6b02cc0c186d706e606fc2b0856d0d7e01d403b86b50e03138c0c746b5816e02d403d801b001a01e408f86d90b421cd435a80fd15bd1b6628986af0fbe1c041ce8a4a8d8702cc3b385610ebd1afe52980b70152117a32ec0b30cba1c5c2b088c50e1d197605985650ada23143b046258ada1afa203c7670ada1c4a0c1c8cf00ea006c0068077080e060c312811f0cba135c0c7465d880e03e436c8a470db2101c07c82ff001a006c2038625023e01dc0c18075165619740598c3d0e92368c2b087448cbb189436c8077030601d4006801b080e047c5958a8d0d8607fc3c987428c4b02cc58b865d162e101c07c86d90c4a291c58b80b3169e2a1c3a24625962e18920c1c4070166006c006818303b6047c58b87028307076c20380f90036003408f8d45162e1d1c0c185810d63186c67941838d621c7c0df81830d85101e203873100f601dc26884f909951d56059856b0ada1d52548c0b30e2e159c38547478166294c32e47318166353c2f846258e0602ca203c0b3080e1894381c7490ada1c0a312c4070166189432ec7430ad61c0a312c4070db202cc32e8d4f00ea01dc0c586b10962189232ec07500ee062c35887470cba1cc2543c5650e05197607e865c94a7160c62046258c4a294a32ec65d150e02dc05a807500ee15cc54882ff03f62d3c2d2465d80f601d403b865d1595310626f83b711351b5e05986e90ada1b5a61ec0b30e92159c3a14a8d80ea01e462740b38166007c5e8489981fa2a32393c2d10b75101e03c807709a21c9c44c40b3986201e420380b5016601dc61e4407867630e40f28cb10eee2c441aa807900ee0d442e885d5149e18442038762987f02d4059807900ee) (q (ReplayFast.packedGroup 6 0x2cc11a824304821e2c0958d9d05320372095c5d50b9a2c2c095831a85b3044c3ed84590c3615f429a8821007e0b642dd824b08ae1f8a16cc1130afa0b2c16c85350f461164410803f02120a640598457018a0cac06ec1290609021e30d80b3064a0b5c0438c2101ba0dfa3edc5e715ce144c11687db07662942182c1d302a50b9609483168463179c2cd82310aa104263cd80b306420b9410a8bd50a5e0c1428a8109116120ee56d8282892720b4059852d0ba6145c2494767877a2c2a38cc5dd01662c2c3818d9c8e270edc6758b3685a723cc06e82d2823702cc41683b7091a14b428b8a3e82271c4c3b3811b02260cac41d845909b2177c30d8af70bd620f42b288dd0f5a1ff40408719113218f6551863d1565226629c84990c1d20f63b288f88e271d9c0898713107713642ef861b021e076c2588a7115ee11a40c947138226046c389876708b215ac2ae84d90bbe186c05984b1059e22f43d788df10922f141aa82ed15ee1ffc0408c7b19ad1d9e3b3883b0aca327c472483b82361d9c47c8a6512611d9e08d855d0ad6327c473471382261b761af8aea8773131c30385d8823b0d941b380c48213047408443b189be0ee4248848f076228fa1dcc4df08de1fac51f83b9092d190e28d85d30a3228fc248462595b2124218cc6090c0616ea0f7c1ef09290bc641d883c8237044c11685e702360d54308858b0aa2154c28c8bd082d70fe4463411b865608b42f380b3186a0c6418b8a5308a204a42cd80c50f1601ac31241138bd60f34089816b0bd60cac11685e7024e02cc08d85e105ca1d9c111880282270bc40b585670ad608b42f380b30656049c32188eb09621e4c4528cf10226088c41a83890f490bc60b5856b05e22df45ca42f182d6159c38941098212009a0b5c8fd188e179c2b68c41045a0cac0b588ef182a1b720b5c22d02d615b43d680b305e2211c32185f111ca12942ef8cd10f822aa451f42f18bce08b419581270bc21d9c44c412785e2049a620cc41188f17ac1e64c41988223f63b288fc988315b464f88e516fb1e4c35446ab86be0c9435548038f4a0e5441a476784261d9a1b4c5ef16fa310437f8c470236159c1b4893310050da637f85ef059a2df46208c4702360b7c2b380b306d21c1c47543698236159c52287b106760da2623cae11729310e304848e98831bfc2f887170e161c1a3a2c33b17811c1e19d887c8dff1c1c62085ef18861bfc3a2811a988722ec423874586b20b7c3a285f09883233c2f782cf172b327c5ca4c3d8eba213a616c4d11789308616b8c0d83ca32a25e2c371037e2f12605c4b10c3613642844bc597fe1422380c0910e011c1e383888c9783187c6a647078e0e17ba5bfc58f1211212e0ed818c8e93077c568874910952df6383888c962f2c5c3d5486788da134c6364407909224cc3ff42cf8962101a162c2c5059e03123cec79d10cd2ca6572880a96371fac1138a508f27174c3c947cb8ba6175c3e54b19836a2ca258bc4a90f651a3619d8cb880030004346472380021c8a526c00114992b2e0008aca8223000408844938002124a0f7c00103dd28fe0008a3e81bb000406e486f800221ba3a4c0010e911e2e000878a880f00042034a8780022a1a111c0010445226600088988cff000433f470380021c0a38ec0010e390bae00082ea9617000465648a9800222a21c7c001071d135600084d491430004450430780020c1a580c00116152b360008b1890e300044384abd800235b2548c00118852a260008d1c90fb000443e41dd80020772496c00118f10a8e00082a2818b000406240278002009a3f5c00117891ea62f087b68eff039400c472785ce0cd467a47198be223fa38ac0fd18091c460ff85228e1b161c04882848e0f224c2b388948dff22fc2b388c08deb160439346ef91da1fac47f46d588e6131a081c103084f000421346a39086236c07e87a880b300043a68cb704ba2af202bc3b1152100060008057067a016402b45438a22150a1c1c3830759015e3888ca700020cec02b461586660dee30f837a8bef15fc54443698c3e309202cc4b500af000402c805703ca056a19bc4d319950c3630d832e82b30d540f3405b896e058a000c05b0656016c18680010dde056400086ef0efe1bd2186c3350da9056654e86a2822b02442c38286821b04342bd40bd833a071a05dc92d160102e630d8b1680bb12c4678405b80ba02e405d805900b60c5c1aa81bf06e21bd205dc71100b2015c653815a817302ec00086ef00b2015c0ac80bd00ba1c4405c85f0817b03e408a8d490da902ee02e8718817312ac25486fe80bb365405d80b906d21bd400080bd00ba016c377870706b20cdc386830c817b017402d80bd00021bbc38a83590c2a0c342fb85e30e1b2b3438640bd8b4e02f400086ef0e1a156c18640bd817a02ec02e805b0bc6366258bc5811a8d0c3602d805906192bce0248b7c83c30cec0f04ae186662fd2246c583091929c627084969017202c4ab8a7112bd293603b8a4c95bf160c6d1476b89b2125a346cbc5092910f602a843d0d19124e51f8492822301ec3b581109597176455ec47515792b1e0ed84dd03192af623980268ed70e5c3b548119252204453d472380f21c8a48ec8df12220e9c48e4a898bbe31f2541c00b118d29ee01580cd188901c6038828b0c81294e2e885d50aa1) (ReplayFast.packedGroup 6 0x88c17543578962101a142c07900ea0a12188c4ab0e2d048e1ab812306210cde1ce8336816b02a405a82da8173134405c41078232041c5854713918a08442c28a1f05011c3e1db8b0c8c070f445cc45eb818e180a081c2e702050da62f5836880b3355c02c4489818e12222f8c01d0be10c5602388708043008c01040478a2a011a078c31501e11bee02a89c48c0700d44a345f180222a1a2cfc0d10e1d158606886fa8abb173c3e545458736173c2aa43c7984601241e344ad80da21d2249c1090bdd078624984e303c1124e19d81d90e4107860ec880102a6025c68781e10c060352081c335020615ea0dcc33503ca18542f681b91219101e2c18712871f0ae4139430987f232ea167c1e502b90896166874483d70574073815a839f05a4013400b8016132a08dcd3d032504561738be3022607ac5f3411385ce2f8c64e834a8213042408a85eb079a2eb408941158226046c05981148237046c08481130a8a073c64f8bf711cd073e28885931a762ea42bb411b844a0b3c0894115842a17ec2ea838e822704240e78113022a1d9402e85eb06d2046c5a085d30612167a08dc1150e6e045426c81090eca073c089859f023615843c489068237045426c811b0eca04240e7878b0226167c02e85eb06d224043ff88df0be21e04252846d010e12b4478411b8eca073c02e85eb06d204542c1811a839f073c3b28115021221242ae8493108d073e0e787d9039e045420385df0f5f15f42104407822a073c2708765021201742a284070aba22343c4c2df1ab611843c041cf8f7e073a2a2c1090fc223ea0e7c115039e124e2be882d0166207c3c441cf839e15743b2811500ba23ec44682df08b223746ad8aaf08c2246447741cf8eca0454084805d111e24043ff87af05be101c2be81cf11be17c425282fb01f233444788493095b0ff41ce8af0839f01740848765039e101a06ec3b701b90c2626c8780839f15f408d8115821201742f581cf095a15141b481130b3e0c2410887db0f16045415982cd0fc6158448388bf0fa613da3f1c1090b3e30cc45e41158b0a04523edc1090eba167a3ecc5810212186c21082d10b9616ec22b89c08da3160436847bf8c36160408482d108b216ec6c1845718ae1ec641d8280895b073c084856b0ada159411289511272161410884ad0a6a0e745f58938844b073c08487b114ca08923d8c5810aca15ac53286d1126108962c085650ad624c41688211022b0454143808d1041073e2f882250212073c2548308839f08942f8805d039d101e447840711f10896084856b0ada15942f884ad07de24c411289390bba15f422c8421122234343df47ab874624723c5c7af0ac21ec22cfc05d111e1584449430991ce158447541098212231402e83090eca04242f5836905e31604358410986121cdc18482cf0eca0bc4184859f00ba17ac1b485f1094a042426c808682131d94178830909b201742f58369112e0e7408483090eca01742f582f106d20ed41de85130f561e022cfc3090eca01742f582f106d2225c44887e70f2e221c04084191a1a0fe41fe839d11160cdc23684d3099a03e40af818085e30c243c5830905e20b3e05982ce85e32f1c3b285f1094a186c18484d900ba1f64178859f11750bc602e83090eca186c5e385f1094a1f6426c859f05e11f6626c888d0fce22044198c6d178a11842eb846d06aa222c2738aaa85e31fc449982f08f5702cc2e78b1a8e6f12c4087873714e11e2e57383bd0afa20b405987898f360b622cfc35917890c262cf88c50b3e1e2c10a83090f16327c3b2859f0a262e8c10a8da30b06236c1ce87890ff11e2e64f876500ba22244228a9d193e1d943fc884500ba222416f859f10a2368c1ce85830f160bec07c87368f17236c3c4cd0d0f551cde0ed846919211bae5068be7036a31222cfc05d0bd615143b283688a8b01742f884ab039d11c62c086bf05020a0c2e580e515b5073e30d84a5178e073c254888906b229fc61681ae86ff186c2dd42258ff2159440a404787661f7a021c043008e064a0f7c5131b1a0e24528412784a20c4c12541138226158458e4113909a159443b4087816607bc093848e80bb021c1bf811300ba0ed442e85610ada24042a2873714ea139447884b10e7103762708583091a2c3408380dc824f11bc2388304810f021c09380a506fe044c059832b0dd61594483859300ba0ef41da83db173614f45b8822505b101761bf81130166167c10b82090fd60172375c087024e1d94481459f816614c429a85d30a2a145c3048a3f09290dfe64f837f0ada158409388e68a9313746bc437f810e049c64f89390aca23aa093c087022602cc2f3822d159e3634643889f08a203141528acf0bce08b46c684510a2602cc195812704920c141c487df08bd0c6e1768ae8860b085c104802685b31fac09541ef8a6214d42e98c42825728fc45240878226021c2be882d103e02cc3cd87eb0256329c2cf412b816628fa084c7d9108634343c440dd905a1774059852d0ba617340f7408782261e8c2be86d1010d026e2e681271615021e08987a30fb6116416c82170c3615f404d80dd0b76162c22b8109010e16940f880bf045204ac5f48299125615241278137027a17c40e783050dd62c4c6628508860b17ac58b8565095a1efa095c52d0baa173461a40dd88ae044c10b857d0212))))) (q (q (q (ReplayFast.packedGroup 6 0x10a0f6c1ed00d6086a30cc33b19f1185630f85e38bba178a2f6c10f03b632422f4c10f162909fe587827f17ad15be1f6856e8bc7160c5e541f984ba07e22d2c48f076a28fa2cdc78d004e086418a457b8ba61ccc3f5456584a62cb22a9c4d909620b643f583b5091d151e26e810f076e2c522a2cc7114520f741c984c6810f20ac4ae8923057216c4686839d010d14ee482893b168e248a28dc61106aa2b2460641ef8bce2b9c11681ee8967144c023883481e7144c567822d0f4a114407982c90b4503ce11685130bce177456780f30f4a114454b8305071214b433e875e88e31d9c083442f8faa03f449f4427927603f43e84403903603f43c341b19ae606c42ba436789c204645798b0886cb21fc2ad887886c32f846338432825304a40e9815a868712cc5ed4335896629f2190c00d003e0f1444d4317817e03042d241a782d20d420d1c1a3034e2be20d1c19f03462c0a188c33b18490bbe5ac8a24859702041fe8abe858f0cec16942838676079425886f9088a0434140c0db08bd07e628d81f883c70d040f1405788de015a0f0c33b03c108a60568470828b0d0c18341438962043c3a4814301a605143fd421585320552083c5d3020e2c22106cc3b0d1e13220fcc2ef03f1081e166871282df1a6c632412596162b2a089c9fd01a904462c080af058e0aa43d8842f0505040e3f588a480d7178403588cf05ce0b2c19085e7045a2a846018b0701ce081c381842702220e54081406b85962c1c103820d05ce01ac467830302260d94450411385960c84601820d160e081c0898a0d04520c5c098861480d72e9c19a857b119e0494035816f042a117422b80c5023a08a41b3421588060cd45f18bf700d60cb410a83bf0a320a02092c33500d60cb419a806b041a100c5d582150a760d8409283110abe1f444918d0d105514ee1b08311074a248c492855f15f50c4618884a88a331e2c37744a994ea23da243c5e3124d116e4178d7310510d9e18b8131160905be1b3816e85cb02c4277892d05c9100e165839180ba17ba1c7c59116e50d864ab892112a62abc4a143119212164c4824303817e098435f42cb866a01aa119c90911c20ff447b421388862a7a0f1c4b3183905063c581410aca1eaa086c45b0bd901ae086806a8187030c53c41259aca35cc4ad41158a320c0c2a741038a32151205dc2a505b501ae0788213119e0b9c3938bf502062eb42bd802301f202ec119806b07120e4c39e84db0f52124c08a80af017e186426384e509e6078c55181250596075c30787bf0b1e28aa165cb9f173a202c3df82cb0b1e242a165c58f090e2562035c2330176233c081802305ce03c426d87a9059618640968473098e100c188806b018a078c2fe80f109262eb4467810305ce17841c785e906c20f341918c2317722ef41f18bae871f08ac2a941e394221c8c1a5406b80d6078c0ad43118176136c11988cf020603c401182e7059618642398a5885971c9c0788742846702ec467810300461c9c17380f1080a1f4a05dcbe303f62eb45fa80bb0bfa124c11989090c6223b2119c4930f162f8c1df81fb171a075c57284a7126d05062b2856b126102ee05d82e70bc2233c081839507260e442bd872701e2051c0a08547049e0b2c01186df16ea18645898a58828312d42f440bb975a2fd45f181fb119e040c01180250af61c9c17380f1071e33fc36a853b04661bac121814102620c442cd86ff06aa0d2c05d8253162e12a4402827111c11bfe30d86110c26162c27283190a110c461df8be303f61bfc18883e907de2e22188c3bf06221e2c5c843118f960c4237fc2e70dfe13443e9c6190e8702fc08a46ff8c362f8c0fd8509092613943c5861306aa1d0a375c8cf020600941738727071e14ec11980f10fb114ee078853a8dab0e3c2bd8be3119e040c012872705ce03c42f0814709fa16e430a87ed0dd608ca318c8ff0c6223821c7cbad17ea0efc5f181fb0e4e03c436a8cff071d1b56467810300462eb439382e701e2178437f839b00d6297422f8b750c3211042228b130da91bfe2c48374871f1bfc40287b311c223041c7890a8a7714ec3e985528fb3093c165c2cb0229166e47388ed185e239229dc59b02290d861b0853a8fa708ac08a47bf8b1e2502140c3cd064602945d740d781ae0a023c5c78b0f7e24da293cb290a4d1f2e29385ef0f15084e1098d328f7f0e8c1d389208f170e941d3891686c31bfc4608359112902ee05d836111011d0e05d836111061d0c44246df817e02b416d461982e62dd230acafd03e6093a0d3c1a71649178e1d489408a770da44858a4f1209141e4148569106112ae28480df0b72111422f439b90d2285c283878a81e32b8407842d385a61862199c7d30dbd0cc626c8d788607173c1cd4301860214ec29e8b9a86032d9c29c8b7081e32f1c07842d3954a0b4a0dccb53156209a45ae40f186060cc418081b90c2a079407880f90666075e0eb84aa8667124c2f1430386662f8c199824317810c06249830081e30c0c0788152839703340e5478b942e2a023c4c4450a111e062738942860318541aa81b9060233bc48543018c2a244c19981b9128215ec23184a71ab106e61998bc10c3e0cb425a8301048606e2390c17916451c5e5cd8b710a7a2e822f1cc05127d12ae48484a7127d0bae1d18d0c824b178c09242239a26) (ReplayFast.packedGroup 6 0x2c7c03b80c5023a0a240438b6281d3319c5b38029084e2daa024c06b023d01165f88ab0805301140c2802916ca01242458389184e22c426d858306c100a60c38147149206145588029018e140c27e84f316622db40ce818916d210dc1c2841502f22c7c13c81cb01d207a434a40e986d62da401a89bd07fe12dc07481b516c60db45af85b90dbd09e633181e98c5a31920bcc1790e9106265f08044830f086402289bd09fa140422187550c15061610c803510a61fa42c389bd06e901165b384f30ebe2db2020c4a115fd00d60228b65006a2ac40c48b31030e2c7c0cb8175008229240668184808300d45588041043226f40a38b6b03d2110c0988aff04f2025c072845e84f326f42188bd70b3507a60a38b6b006a2ac44de8b6703d210c413c41e9808a2d940a38b6b006a2ac40c48b31030e2c7c0cb804102ea08644de809703d209f413ccbd70f4107a613189bd16be03440e386630cd212645b6827f17ae2d4c13c803916ba2dbc0f48c5c808b00d40228ab0826b09f41ba4035826a2c7c2048b3108022924063803516ca13740ba8219137a0b645b5848b09e614041ba8b6d0856067463383bf038e2d9c28e832f0cc6117c5b781090d32111c180856e85b301dc06381750432319c5b383eb129618ac31786370cca071c161819b16da2d8c222886f05462d742448b5e826b10245988401149200a4063803516ca05d443d86630cc218b431b894b010a104c09a82d916d504d624584f311622db409a838915fe113e2508b6688131ea427c850316da126c5b54401806a2d94193c14716d604c457f832716ce0e243be432782622bfc0a38065893a2daa01ac03501921ef201ac03516d60c9c57f814702ea29242818b3100ca2a2a193c0350dad06160e3806580ca198a01ac76315fe00d420080a3963e0fc44a5862f0cca21ec0978b30806b1d8c57f8175030a2cc40518b6707c600d4209841516d204c4524832716da131410e4035806a1eac200c1311491028e0c28b3100ee1d8c57f803502ea08640518413010a18ec33281c7033a066c5b68b63089e047468740a3830a2cc403b803502ea08643d880850c6a18ec3498665038e028c0ce819b16da2d8c227840910de24b45b48d5f08011d8e24e8b67006a05d43b180850c76199454587bd83b62cc23b1c4150ec51ec620a8aa716d11eae4a580c718fd1b5e09a8b6a81cf039c03586d68f5304bc57f47a590a62ac2032c62d00ca2dba3d0c49916d91e3619980a516e11df624d8c6916d91d8e5f08b688ebf128409a8afe8e8f12645b546e788662d9a372c26b02dd166e24d8b6c8867127457f442787d22dba1ddcb5f16622d8c1bb87a08733266c58f431582f212dc0748b1e861304f457f430587e62dba16cc3f516dd0a1641f8b5c8433036c06f824e8363266430541258a1e06c2079c32501e500860b682ed06a200841cc825d024a0864579874683e315442aa84510dc9023e04783bb0865050e0238305062902460a1809109c61614108828514b6166a0a1c3b30a2a28e2043c19b014d01663af808703e2050c02c84270fa224ec522895b06460b743f986da8287050c16c80870ec621b42bd84b1166d050e043814311aa07c44ae8309115e0d64677895a8613254c04381f112b60c8c64d808703e20c8c1768c0706950b664ad8923010e07c44ae814311aa2dec45782ed0b1e1674677860f12920d54272834b118e094c1844087905601643e88087127601ac43c8427140e254c0a188d50ea229041ce81fb169225741918854810f20ac0a188d5010e0ae44ae86e712a6207c2be879b0afa20b43b182d88dcf01ac43c877d05f20bfc2df80f90bc7149429dc39d09b22c52043c06b10f220ac0a188d500b21f4404389530efa2bba043c0871246137c03588790ec6160c1db87bd0a7607ec10b80018dce000229dc0870e1e248a043c06b1056050c46a80590fa21d8c209808104e630cc3be88af12a60bb41378253102e13642588553103e021a28dc4a50efd016602c875e85fb097400b405980b20d540a188d506b222bc176834d02be0bf45f6894885fb0d540a188d50e360d6445740598286235426e8a7f129205b417e895d15c620ac1b881bf144e2ffc02c42fd94fe252426e814311aa07c4186882b12a607fc1b881bf0dce36420f8c5810d62116429d414385fa050c28d88f3088e07c217ec143146a146a0a1c06b0bc6254c3be8767115e21e416f81430ec61c1c21382fc8bc71e342ee861f1af2178c26c853a8f1b1e344a4858312b61674491478d89a2187c197851b92ba0c8c28d41438ebe20ac0a186150f1a254a164c2c91141050e3d2814312751e9623c853a8f1b1d9c49988ae8ecf0c943b346db8db615da3b3c35f06f51d7e0358878821f1e7c07e88a2820301ac30b4045808a01d42168bf108d2040408783bf16162d023a4c385082a291c54a80848e87039452e436586ca21ca39ec33b19722b44151401587961cf411e824306022d545b7801517411cf6531853914c11cce24988b48e4f05e455a47139246365c49345fb8c6217ea08cc1190fd51bbe0de8a88856f10fc148819d056e30622f7c5ef1872042448545ef987217bc48546eb9a4a2412169c33d05a51b56684826c86870d041a1469b8432082c013435396020d4a33ec05500e610d4320463189ba186c19781ed03b6)) (q (ReplayFast.packedGroup 6 0x2dac0378b6303360a740438a4900522b7423f839d16da001c06480d115622d7c01d827d16de090c2788b530a6a125c35a400780922da4039819b053a021c524838500522b7423f80370c8218fc21c864b0d0e19c432f83ad08261054558803b063e034c0ba826300da316c5af80071a5e095c5ae4087809e0fc40668c09014501be02d81bf005205740148add00b62dac0438b6508fe2db40248b69043201bc5b88339125a2ac403b84151436038c58f406f80522b740438b65006e2db40de8219088a2a245ae805b037e01245b48297013a0a8c03b8075163e062c37b8ab10d4e1054037409d96be2d740248b690ae6162c0148add16d62d9423f8b6f07de16a42f78319092e23a2043cb6d037a08642228a8916ba016c5b5804916d231ac5b3838716de02cc1f4892d05462dc46af829306022d7c33d85a90b310196110859f0cf1016e2798b6c80932f840638ab1013a2cc40148add02fa021c5b2803700b601242098065149235843d540c78846031a077c13d1491031e04e8b3100b62f84024409d80b604ec57f84f516da2f84227408780b62f840bc405b80b6021c5b6405b80b62ac4211809d00262d4204ec68f16ca112c0148add018e2c7c071805b15622dac10c809502ea316c323865702062cc420684b702c602740cf864901dd040e0148add16d6031c58f80e318b6192c09840ef95fe04dc52440c780b62ac40638b6d0846040a063c4c50ec1016e5b5802915ba01f401880c7166203240be808716da016c58f84c517a62d9423f80ef15ea2bfa077cc9101dd016e0638b3100522b740be8b6b01c6065c098864b18b604745b2866117a6196402d40c782660fe4063818789f22db2099cbe116d604dc373408796d6126404340c79492031c0998b6882c300a456e81ad03660e64598413396d600a456e8a490056040c2098423083e2a3c22c8ab116ca0fc423f80630bde1b64315862f059e188c34288b7075e12bc15c85670b61040e5b58499154e2d9a041cb6f02062924041824c82072dbc059826300fa00a410c803f02c206e4124829f02060b6c0f28b31026617c457e4103853e11642db86b7077e2d64081416182c233fc01f8b6f04c6090c5af826716ba07b4295837f16e216a45f28b63021207243de87d682c3098c0c3824302c22d7a0c3c44704c601f40148add043206e41248a910b6a1cd452e81d306d6104c0e68b308107020c0b3c3ed010b319c5b3408380522b74018804b030e29241218b5f01062dc414885a9058217bc131826706322d7418681ec8107061c524824316be032c0148add0062021431a808304c605861338284810b061c5248243016602140b0821102be111c5af80cb00522b7401882190312031452681b3036a2cc41bb83bb15fe2d8c086836d02ce2bd464a88b883130aac1588b5d16c6099c3bd85610f790586223804b137a05841df8c2708562d9c01a8bd716d905860148c6716ce00d45b681b71ac613ba042c657030e29241218b5f019600a456e8031010a098c0b08082810b00a456e8657030e29241218b5f019600c403e8189082602140b0c02915ba2c7c071863b0cca21ec59884f9026e068c0b0418980d6090c02580b30052086417782090aa60f041c48b67006a2db427c892d03160eea0c3c0b30432017c063894b0d3e18a431782630d1619946158b5f030e1c742da80bb032a0dac0ea81c51661061e5b8875316d2061c5b3838908862cd41ed4187870e1cc20c2c13715fd05e620f80490a062cc2086caff033200a456e81bf021a2d94097c4150141043657f802918ce055c5b384f311e901965f084f316ce00d45b6404996ce110410c89bd0092043452484f308be2db40328ab10076025c072831e821b11040148add04320334086862f0cca02f40ba817d128a2ac205ec4f3017a2db2086c02914f62b72024cb67037e00a456e8b1f01c605dc0cb8049149200ac066812f0cc61984316865900c6058c0868d60825f06fc5b38049149203340148add163e065c0bb81c680932c7c014821909e62db427e8049156200ec0c68094823b00a456e817701c62dac08e8c5b149204bc5b2413180522b7432d8674825f0e2c01f8620823b00a456e80cd0586292c5b68b6518d62f4c5b384b707d6266a086c4b717a5021e5f08b6680db0344625406580ca2cc4281874680cb01b421d805500522b7410c819d019205f460c82890cfe06cc020404980522b7424c8b6b0a062cc443d86610cb219d201ac49909420c245b5402980ca2d9c22183d900ca2d9c0438029006a0e4c678804881d32dac073c3ef16dd028e01781f480cb00a45b5843300ca021c01485e508f22d945b583e3006a08640978a5516622c7c0988a49005e0334031862b0c5e188c332838310f6104c3d24065806a028c558806501ce2bfa051c02916d610cc074808708b200a45b58b6507c604c40518a4916d2031c21a8c8f0a6e1e32074c02916d6021c5b283e3006a08644298ab101d22da420a806515fe04c452485eb129618a424c8693025e2db45048b3103760c52074c219006a214c558802916d610cc051c02916d6021c5b280350262292424c8b6d01de028a032c02900c9021e0148b6b006a08646338b6700aa2fc4558806d0ea62da421a80e9064e29244a580c70c5218bc24c849d0cca2db457f844509f206ec598810d10f6) (q (ReplayFast.packedGroup 6 0xb341af83250c3e0de2033c97f00c727ec1f389f280a3136c327401b8bba15f4561801a8093139c47b403d80d6213a00dc0670afa00f402880630c36004c2ea80490a12003c00884d909ba006c22c806d169222c40aa815d065604b4368830280db085c01e40518b6614ba01ec57d00a214b422c861b00c6012428484d90782007c59d882108ba137400d806b04220a6439d815502ba29541cf803d0b750146031845d0c36012428484dd08b2025426c857d1042006c2ea85cd0a2a145c289852917e60f741cd805100d60cac249889511da30f43d9405183d6056c38c802714aa01b4357401b80c61164024857d0bba186c00d852f169217542e6803f18a61364534401b8afa186c121845d0f36084439d845901a6091467f85bb043a01243d180670036055c2498a5500a200f656b834e803700f430d806b048a33fc031804900ce142426c87a30422116406982390c72047c14c8a3300362b9c6ce83dd0a16026c249805900e601bc00240738f2a1f14549879e80df01b429e863d0e422cfa036cb270e4e2d0a033c57d0bba0dd2031c7a3183613cc031857d0c36116402485dd062e16ec27884aa80c702c422c86d1013215f43cd84f300d62e940248b4f15ce17d42498051183606ec03186b10532055a031c21700d609142a9821480b7043c41c405181661b4c35e876f0e5e0b2c3a540498afa177427f40458a2a14ca020c36306f900ee12f8782806b2ba44ab40318b960d42015c58f024900a60af83551b15008e01280130435005625c8364800f136c66e4005800a2cc400a8007030d00560188b65002a0c14524400780522b7400a8a490056019c0248b69086e00ec003803507b2008c0188b65070a001459886290d260ffc52384b7163e06ac0ed81728077001c01a83d9002600c45b2804916d208644de8413082a014455840358886001a018cc67000d00560028b31029a0014598818516d60014598849b030d001e5b3800716d6126400a8b6c800f0014598813b000d005600284f91661001e57f8b67094212745b68b6b000a13d45984005800e2d94002819d00922da40148add002a04bc5584015800e001400a8b67006a00c200ac045002900c6018802915ba001c5b28037000a06740248b69008219f4316806300762922022c219137a2f440098443008a0dd2028c443008a117c2108094808b10c43aa8cd2806b00d46b04041802a00140668a49027a010200ac04916d2001c5b2800500522b745b58045163e00544de84991a1e2d9c2218bd107be0e4c554404581c605dc25d8c5b141e24a2018c00716ca0014272804916d200a456e8219051200c4524803b16ce110c5e883df003e0e4c062804516d600546c28bdb08fe06cc58f84cf097606bc49740458062292410c803b16ce2f4400982890886007c062804916d226f409e8045163e04340da8ab116c60a3c09a8b5e808b001404f804916d200a456e8177097624a432b865f017900ee01a80048063001c5b28305000e017c144802916ca00140df821900622d9c2218bd1003e031401d81528063027c144804916d210dc1e58c8f094214dc57f803116be322c1808b6e807701245b481b314160582018c219051e0a2c1488b6316ba2dc403c8ad6800f00140228007006229240b38b6e8063021409e8b6b084e001e003803b16d601440778005033a00a40188adc80a30014022caff0942021201dc007000a06740148add137a12940188a49007e00ec0e380c915622fc421683c308d21d0c022403b8cc218dc01d8bf1137a10b40148add000a06740038031149211a43a1803f094a0f0c022c07500922dbc124871d058a34bc2218d5f0f9e0c04480403b80522b740038ab10106232a018c02b03ea30a450e400780522b740ba817d008900165b6805b00922da4002843516ce001c5b5802915ba31ac5b2847f002a06ec6388bd117b6008c6c28b6f11da01740964015805206fc0ab400796d631ac0738b64800b016c5b5800516da001c0438b64800f016c5b580e7000b00145b8806f16c6066c02d8b6b16da01245b4807300522b7410c8015149200ac06681f500a218ac317828f052a18dc3328b5f0e46001c0db8ab1163e09d40bb8a4b08d22d9200ac00516e201bc5b1805b16da06fc0148219007601b400a829500621c8a036c05b16da01545b38b6b00522b746358bd116ca361423f86fc80772db402d81bf005203240688ab116be01d438e80318376055a00acb6d000a2dc4229806f16c6066c0248b6900e600a456e82190c7e191405386370c4e197c0038ab100ea00ec00a817502ee024c58f8263036e0314152825916bd00560cd804916d201cc60c4007833600a456e817d119601b40e2826316be0dac39a400580de2d8c0cd8b6d00922da4039802915ba162c14e800516ca001c5588031019205f404e805118d62d9c02a8387087a10e400a865f00da2d7a028c04f00a102760028b6500b62dac5b6808798d6109c5b34051981207d2003c00516ca2db410c89bd088a11a43aa8bd6800b01bc5b1829d0336016c5b5804916d201cc0148add073a11fc0438a49000e01440028aff013a2ac405180c708260c7c53886fc818f01245b4838500522b7401b83ad0d061a24349864d07fe03fc25b817502ee295458f40a380b603a204ec4151435001e02d8b6b01ce01245b4807300b6) (ReplayFast.packedGroup 6 0x178400e8079001a007c03a83c50152086c05b810301d2262a081c5df0bba181430383210bb603c6249851881d326cc13489ca816f02a42ef85dd0166000436286cb1aea1b02054c0b70bbe17743028607064202a462a40b58dbe02d42e385c501be1c7415082da813725ac4bb85411301000661c8000810b0d645f7812306de364c27b829b01a213a4098404989b2047201ec50d009a330c24f8d928003124c000803c8063285404d4001806217bc5bf890900020214024889505da1fd2000c04905ee0002024c049118200c42f78b7b1211035e12e820b01ad0126078884f00921ecc1128805020623b4074851d01fa352408788948207089440280f1109e01243d98103010a043c44a8d49183e03e40fd870f11c228ec68683370465043e0788158820703c442780310bde0894402871112660f3c35588948173231454d856500b10126346803106aa077c30f8153021e0124309403180d6213c00d8085017220140ff80310f66281c17f88ed01f20be42df85e2806300c402484dd0172201400d80850c3601ac427803111ee040c47685f711c224242e08bcc8207137400d808500d6213c05c880503fe00c447b8d2305fe057c07c884a8173006c035884f006223dc17888ed0172116428c875101f2304c56340b985e223b400d806b109e1ecc32984590a31000628e8000806300f405c880502aa056c04281ff02da11640ae8519077e0584081803082c310840ed858c82bb11642ef851b0f39056e3d18155803605520acc30b000105563d980b9100a0214503886711d902e601e82f702aa05b426b80b90015055617b813b010a116447087b3157223b454180b982aa02e442741558b021ac447684630036021430d84e502aa2b0422c85cb11c214646a586130ca6056458b41558036160435888ed010a139447b890908c6143c2e18a7f17f6348a0a9c73d062104ee3d186d0824b13dc6c9843f06b20b7c1b78371183e2fbc068819d024904de2498058826b0fe42bc4133892630e44644045876a0112089c57b041607e2071c1690225026e071809a80cb038c032413181c63062096c0e30d2104960718654814f038c053400981c6002208fc0e30d4104762bd85a5092102fe05f826904d6271a05fc9af04ce26c2020c0bf06c60594020818d031e2694698834e821f05b426e818f182e132a086c7d70b1e1f52081c631136503fe462805881df216c3ca80810fc9038e24980e281d3281c04240e789a23372071cc390eda32643ac801b0d921dd2000c001109d034e0138b0116ed03364c9860a819311b460d40c78ab6157c2f740bd873a03e43b540b180d6020a051c6fb082d026e1ac8c3306e20af404d409f8b921572047c4e3011d02762ef8330813313842f44083892621fa038c45305c9017628e8526804314fc187400180e20214196800100ba0e7401083b707221ecc32988ec80bb0cb4010805d0722020a04ac66d039e1ee2041c7a3010612a202ec09105da17e40f3881704be19aa010c2ed0bba025433684931212238402e88c500b22abc47b816d09ae08342e7802080bb238448482ed01322cec3ee805c813324242fc805c812b0e74249809505da20143d988e112122bc41fc82330ca623b4463846d09ca2ce43638058812b0bb44628098800302140388095000101762ce88f680030cb417685dd013a36742988b41041219b402e80010bf20ccc24984a880bb179c116880280032d0429887990a5a1824104821703f6367419980a500020bdc17f86a306562e845c98ab700ba105448484c300b10276196851305da0266249890915d2016204ac459010a01c404a85830a6a144c05283330b9a0cb417685dd0422026404e8ba116f2017411a8059106e1c5a04ec241046e2e0402e80590aae2d8204cc0a5066617bc04e83250722026204ecba1104e017404cc8c10572201204ac7df0109020e2c58acf0dd501c60428071003617ba038c085013201c4448858f0c1e139446640718de21bb43cb8095110e03ec448858f0106222407e8a450ca61b6c59985bf073a0eac1d0857519de183c47180090b5e0fec0d487e7057601c2041c0991122163c04a8887013e222c44880830a22027204fcaaf013b0d0c44740998132042444a4099967a224204ac797012a22242468a6d0e1d025607e8a410ea207ec1ce8b0c810f1d441ce885705fd021604a80a3010a22ec078861d108e0264194888d05be0bec21482d70621021604e8d93013e05d41ac80870ffa1c143848084813f028c47287ad0eba027a051c09503c60262043c095010e22ec24982d311fd021e0438099892623fa043c099111a021c04ac0951176028c44680b1065223fa058c0a307222232051c0b111ca028c272830b06d223fc04a88bb01e2211c16f8a45119a1eb2051c095117603c442382df01461eb40588a4511c902c604a88bb06160da447f870b067e21f2051c09511760c2c1b488ff0c260d5419e8cb8812b025444683590bde1c241b78371057a01ac50a809b108d027e0358846812b01ac2f7809f05da0d2c12988fb09262cb404a88fe813f0d542f78709108e0dbc1b882bd149e026c04ec0991119026e16f84f71b26307c5f7843f033a195204cc391065a23fa04ac22f11f1021e51886f4810b30cc30882b706e1020e30784e502d615d2039c58f0c2d01be0ff886280db)))) (q (q (ReplayFast.packedGroup 6 0xfcc4f1402d92fa00b44b28033093625ea019c0330bbe000c2ed84590bba0efc4ba8519000212941e5810907ed00ce00185dd0bbe116400083bf015225fa016c9710c0e17fc09f81390a1100962ef85dd077e181c30286c306c1000e019802500060034000824b00be01a4030842d005901a61f783f312f501864ba83f513dd017e0128003001a177412580010066177c1df839b0886117c06c802d8c0a003414385dd0bb600b2019c025000600340008251049600cc05485dd0bb6110c000800d0c0a0524025845f01b20a1c016c1f3092600b4283404b8bba176c1e684430456089c2818001094a02cc2e385c50b96177c2e4804b01b2305c06284f302120ee422a8b8700be340c241809b0901017e2e583028097181c3028360806717742ef83bf085a104c0128503000600342ed825104960f3411580010166052463380751142065401980a112ce0fb44d54033932e0fb44b1402d801a02fc4c3898304ca2612012c003004a25fc4dd8a01003e01e2012c025006625fc2818003001a27644dd89ad04a2281409f8291087e047c4d04025805a25fc001800d024e111c000800d0bba177c4ec89bb0496009402f83bf085a104c3728990804b152c509802507c100ce2798a02805b25fc025803300060034128814f001a27644f4802d094a181c2ff85db0bbe18142f0837d135a066c1b6814900c206c40ba85f30de5012e00189ba8067012c001800100d22804000800d0bba177c03c896f12e625dc147805507c625d41df841f085a104c4bc8961086a00cc065826b0d4a066c0d4896709f225f203cc001001a17742ef83f107d627ac4ea83bf085a104c372898c80d325a44da83eb136d019e3df893e809725fc500801f88860004631811c8007000c0258b97003e08dc2ed85c50b8e15542498059014a00be36686e880070004033801f000201a403c897f023a043c22185c70b8a08dc001855107bd000e017813f134200344ec89c3051a033c027832b029e0cec0018c45135a27a431481991422029c501843717c227fa03cc069003e000400685dd0bb60fcc1e683ef00f208dc29b897b12d604fc4b287ed029e258c4b380e10332024a04dc3a7179d024e01b85dd0bc227dc5f08381004625e4029812f12da09dc4b04069803e25d44f98079067601a203cc5dd0b8e17142ed83cd046e1542034c001023a27bc11b813f133e00344e989bf051a000408e89ef009e033c19587ed029e000c4ca89a913ce29ec508862913e22f8439589ec803f007c4b889db009601e44f18b9713ba01a429b853913ca111c15785a080d3276c0258b9713ba0fb400689d10bba177c04986e30716277c1eb86810c6601a2049c00d13a2033c4ed841f01d22a644ef4079801a093a00fc97113c60fcc000401d80be0002006c6070bba18142f0800d003a0a9403c80b513ee007c34e85b514ba0d84049824d04f6008a049c093003e000404d80b5003a1144631897507de25ec30386050b6a0a94006869d14ba0d8406f807912d627dc1c08d2b0a6e09040a4833b027e25a44b180bb12ca00e413a80e100a625b205ac079013600742ee85c70b8a176c2aa85b5079901e604980788137024c05b401d8126007403cc23d047625c200ec0b5154602d400e80010bba176c03c83cd0d9a0b4402c856b104901e603c809b012604244bf409b816a024c2ed80591546026a05ac5c70b8a154423386050126181c2ee85db0bbe08f411a898112fe25a408480b506c20efc28c8974816b04240498be112f217742ed86c31afa25d44b6851f0ae6255a049c0b50c0a181c08183610126003422182c50b9609d435f4093816a1814303810306c22f4403e85dd0bc2008c0494103816a084c00085dd0bbe0efc08e801d0bb60b440818493063a206a081c01d000217742ed85df100e203c40486ad101903a64ed842d131102d600e80010bba177c02f83bf082602d4216816f132102d62ee85df077e104c00e800107da10b40b7898c80bf017c031c0a900c5007600085dd0b8e17142ef85e104c6007401182430e5208d452883dd00cd0076131801d003e03a45e88aa30026024c4b0847b016a0cec4b8409381d22f440098aa318ce037c0008103023a043c279850302460fcc4c88a03012626b2091c001023a043c28184f301be262c4d489f10127024c23d819d02ea2ab405a411d87ea2ff2087c9ef07e62802081c02f005a26ca074c01f000201d4234806780ce02a605481a512ed02a61f283ed12e901d64c8898d07da258200fc23d048e007c2e285c70aaa17742ed80a913c5007e11e85c70b8a110c5518c370aa1007600e826300ea03a400085dd0b8e17142ed85df0206007c4f583f312ee08f42aa83cd08b20502081c29f08fa2f42074c07500fa181c2ee85db0bbe18144fd8361077e03c44f94075800201d41f683e7003e27ca03ac075016f25fc03cc24713c501d600083e907ca0f2c03e86070bba171c2e285e1003e25d44d989ef047a051c2818555137e26540c989a90a7a05f43c8401f853e177c2f88260803b01f400086070bba171c2e285db0bbe181403a83bf06c2007400f83ed00f208f42aa80a9879a042402c85b50d9901e64b6826912d101d603e80010c0e1814074807506c200741f2801e80eb17742ed85df0a32042400fc9bb04d2273a00ec9b504d22732006c5dd0bbe) (q (ReplayFast.packedGroup 6 0xd44148045096217941ce800b0f9a11646868920808b01ac43980410eb6352402288ac806b01ac43980410eb6134400587cd0156256403c893708da12c46b18625020a352417d88ad05ba02e401a805880f3098c5228653148216fc1708039040a255c3338a1919de19bc12a404588da000417684d109620cac07b8625017201642a281170c050106022800b8082234c005835506b21c6c456400b8c2613943ab83f90e9a094c0b6806b09ae255c00586b88083187c0ef84dd00821d6c03c82c90e8901e606c84dd00f22f1c2c440d98c3e077c30c40458f9a03e407e8d63126d001e0038935066a0112067c093025501161c88958800f033c02285850002231449c80070eca2502003c00701ce2454557801c808b08442c28045186203642bd812a819f2554067893c81b3097440c40cf8b0a2a341c8895e819b30c417681131671032e26d8078817f2e3c5c584bb1641000e0018ac28177000c1e340b98006088a055c003015502de0018548816b000c3bf40b380060392054c0030f6d029e001871e8143000c381409d8006108204dc003157502560018aa88127000c3e04079800635e203ac003072901c600180ea80d3000c305406580061762031c43f0261018619d837a80bf1be40dd84b106763542029cbb50001007661c801c803f158c000401d8926017c0008053003a250c4a78569003e246c1d2806080a7007c48d801d12860e940fd80530b020b44597828680c335cc4a6405f803e246c00e894300d6012c435405380d621ac00f891b003a250c411805183fe012e17c85bf005e1492019c1ff079100be1d28000803b01ac00e813b129a253c05c88d1003a04ec4a7886b005e00c4455402f803a253418d80fe803b0074017894f19de253200ec35500661a3400e4033805e253c4a6858f10462154468402f80061ebc00e401f803a007c4a780030afe108200fc74b003a007c4a180910b06104401783b316021e6c04a402f803a007c4a18411012200bc2ea85150a2e0252017c01f0fbe250a00fc01f005715a4000401f803a007c015894c803b124c61c802f0066012c455894f00620072025cc39092600bc176894f129a33bc18d8355057e0162019c06b092630e4435402f892601ac32e886b0926197401780590036250c0008a2108b2246a017c4930cba1f1401784a509621c54497402f89261974017822d06561d2c3e28033125e00fe07e803d945e00de25380008067179c30d84d90c8608c42a880710d7622a4284402f8926197400e88ab005e14dc092402f803a006c2498943115600f402c401d803a124c61c88d0805b0e9c0004025807a0492011c00300a10076012802307220072012c3290039008e011801d06be2534035886b0f8a1b744a782ed0696094c2c78ac50db6250c07e8585013a24ba011c01d00461b744a740239046169c3a5806b10d600740118943129a03cc18d8058804707fc51186ab00b100760358bdd092621ac455801d128608943e3401f80d621ac3888822803b2f74249801d0c2a246a00ecbdd09261f1400e801f1046169c011892f05d60002011c4130505007e19d8206803b2f7400e8493129d0076249801f003a2f744a182c717ba1f2200fcbdd0926006c4a7401d80d62f74249886a801b041c28a8517077a0252002c5630ada0162001c005000617742ed85df003e0074006803f184e119c11f8493005e0162006c01f000a000c2ee85c70b8a176c00680230799003600f80030002003400285c70b8a27cc1f189fb1546008e11f8550803f0004006801f13ba0fa44f1401f8002003401289db07de278a006c005001a17fc30285bb003e000c09e8005000617742e385c50bb6008a00fc005000617742e385c50bb6007c00e802394020f342a8823f13c10076002801c803f13cc00f85ff0006181c0a8814b0a11007e0118003003e055c002800d0c0a17fc2dd800301b617742e385c50bb6278c1e6854f0aa2110c025845e8047000c0a389e0803f05344f04005800a000c0a58b4d000a000c30385ff02a21422002c5df0bba1814303800301b6111c00f845f0642104c00085c70b8a17fc2ed89e3079a00144ed80e9007e2e5c4ee855507d20abc4f080c5028e140c0ca80cd0142269a002c5db003e17744f183cd0a6e000c06d844708be000400686070bfe18142f083e507de27744f0854b028e001412480cd027a00dc5e88361133a0e04011827701c2014c4e4401f8bba176c2ef84590002278c1df89db02121e2a00ec00d1765000e00e802d0005007600e801f000700742528001000625d4034897e8007000c2ee85df0065007600e806112f500760018459003a13cc02f402d805a00042ee85df077e018a030c4f3003900b622c8002803b000c2ee85df005a000400e80610066297a02fc5dd0bbe0efc02f800080c30074000802d18ce017e08e810e803b177c2ee801d000600ce22c83be803b00cc02f802d000600742ef85dd0bb6013e000845909261e2a00ec459003a013c21b8aa713d9013e0a789a9003a115c22e800d13a6013c2d3806113ea27cc059806513ce0ac406281b513462f844f684bb102205244ca4061801a17fc3028a4280bf00b4501800d13ae00042ee85df07da0fcc4fc89f10d860e241df898f0e52104c02f4033805a000c2ee85df000211641df803280bf1b944dc403393b6) (ReplayFast.packedGroup 6 0x34fc06c8c3f09ba0234044807902c202940a480b8814b137406c8c3f011a01e404480a480f301e400e812501a5029606c81ab02c21bbc002811d025e0d442eb85d10baa0bb40b8801d07f22a9c0628a1109860ab42ac813681231674002407b80d6000a031c8c5023e01ec09d80d9187e0014048813702c602942888183026a15dc129819500c611c41ed8a38832b0544308846506aa19dc2e14135832a139c5db411f80f604ec002809109ca231409b81630a2230440c340c586a20d3c0de834480f7036461f812f023a01ec569814902c213ec513818f0112031412d806306a22c2c2eb82f302e2135451c407b823a04bc0bb8079003a01ec2e98397035d027e562800b0aee144409b857907f2142c097811d026a05c42eb8125023e19b404f81af8b0a034c34d8af30a65027e09785d706a20d3415485fb03e605842d1809e826b04d40bbc12f023a05da0d6c1650d7e2af438041ab825e03260ed8700818f04dc00580c7044a01ac005805f019216ac09b40c982122ec4041406183f601ac3a8839d10a2002c1d480d680bf2f7402f805d8e8a0174030405f8df203e4452805f019106a62c78140834f143c2928d73005605f20d2ca770009068e0d1841701ad011608b804483470f240a5819f81e63434075419d80ca045c24840db826e036c005419b80d6066401785208333052c388814c8197052c00d802f001501ce00180f301961e142c180830016185c039802b0b59065e00180f30332020c571800301e6066404182b9032e03bc137825306aa0d6468281268333000c00d800b032e03bc0a5802f0839065e00180f308b2020c039885480030f94000419587a200020c9c4b708ed062625b840e803b132400e4177899600720b8c4cd003905b6202801c82c313ac00e414989da00720a2c171003904be0b6801c824b11cc00e411f88ea007208ec4d70039045e269801c811f134400e40538b06023a001c0530006020a029c5a7022e002c039805282370b7408041178006020c4628113826e00142a1800082232ba409b40598a26179c02c4105958a09b4430800b03f62b7c09b4003800a04ec005850f020a094c001801d15aa02a40a540038b02000a082c00b0a1e1604010834b05ba170c08280030039041623282f1024504065398a18810b0d64042837081cb12c41d840df80d6052a06eca93029d035e0a581ff0299018e17a81a680430b440108581013a186c055811100460514107402185a2006c00580ab0c36008c1148253000a2e1418c400581be008406e84d308da001403181170093161425884070092189406b40df80421cfc06ec01d09ce018c00d811d01ba365c09b40dd800a2314031c00b00d6018c30b40d18dc20072031c0df023e0014010802502361364055811d0962018c27284e70e720072031c6130c1e0d543c78160800b037c08f810500c6047406e812f000a002c0378100800b037409780d10292041406f811f00c6047415c800104e634342d881fb073a214400240dd820a037c08f8063023a0ae41b780df023e0d6408d82ed06aa079c00e8c1306990346068812f0042000408280df023e018c08e82b919aa002c06e8bc281a30084258806b0042018c08e810501be047c30b806f080e002a05ec7110015018e08280bd0042006c0058063020102f6258802080c707fc17f80bd0791008603583470042185c0bb81d7145d008606f811f0042046c1ac806301a100860318021003a1c6c1aa80d181ca0402031c0630236037c0358617023e02cc018811c80c7037c010801d02ea047c089871b06aa02cc08e836f06e2184c30880d1056a067403140e581be047c082837106de2b8c0df82b3023a006c00581ff01ca006425286fe80430d1c23280df023e062408d835900d6185c026812505be0084308418b918a04da0c4c2ed1919019e24980668017124c00540ef892603ba02dc49300b50436249810c830f124c389418589261de20bec49303ed05e6249840282ef124c217417389261aca0b7c49308b505ae249848682cf124c3df416389260c8a0b0c49305d1057624986f282b7124c367415989261d020abc4930eed0556249877082a7124c46c41518926245a0a7c49311390536249880e8297124c42d4149892624920a3c493118505062498926827f124c396413d89261eea09cc4930fad04c62498786825f124c3ea412b89262102093c4931071048e2498864823f124c46b411d8926257a08dc4931165045e249876e8227124c3b4410f8926228a085c493103504262498830820f124c3fb4105892620ba081c4930da503fe24987ee81ef124c3d340f389261f92075c4930f2903a6249879e81cf124c3e140e5892624fc52087d481c3124c00b891f0015037e249876f00c21c1c02e874480c318441aa806081b7157c00040b9914e031202ec49300d60b5c03982cd01b602e400581ff00ce00041d3805c81b7124c418858f105d02e624982d700ce02e4191851300d6021c03940b989260b5c191858b159e01ac03982cd05aa03e407e810d03b202e410b824303c102e66d188510c12160c08d407380e6020a03cc10b00390196236801c80b30bb40324045898e0072020c2a7003900260048672807b0e8c000400b80160074235878112ae2f3449080a914ee256201accdf0001002e03588730082002c01e89368017))) (q (ReplayFast.packedGroup 6 0x2d5c002401f800a2d5c003c0210162008452b801f000e00341768071000a050401e8ae905fe018409b401f82ea008400f802902aa054c39982df010900a600280870b1e2154011c0050b1e003403881470b3a184409787b5013d007e046802100d6020c00f81268043008c010800302150086011806b0246006c00580210065008e0108463006d008600d804e800f01b40074003801e000c04780aa8007000c054800e8007003c010802905da0d2c129802d02be001c00580050046098c2608147158a16542cb806b00060bc409f813d00ce054451e817f03020bfc01c81c103861a92014c06b005a057c003800b000a003c0118003009200a4054850f145a2f24026404985e2003a016c00f05e2003c0118007001600843288d8b00060d3416e82fb0053016c012815c801f0014014858f001e001c005850f181e183c1fc84e50202018c2eb8a850089003e016800500d6003a016c029000a001c005850f05da0402014c007000a002c0118049063604dc0358003005205cc52b802d0ea100a603d846100ca139c53f8029097d01ee0ab8095019d0126003800b02a61ccc01280b0800f01ec0038049000a0c6c0c54049800a0bdc09d800f81160262003c13b05ee001400382ed019a0442003c08b0046001404c800f022e01940038cef06aa2c44024409994ae025e0998b7b021d022e0118003011603f46a482fb0e66018c002408b80d204e203ec2f7029e035c60f40759762002a034c0e9006203da033c15101fa04f2031c5bf0235014e12986da808f065c095404380d6022a01ec03d01f2076c26e812f031900f62098005007a0ff42f6809900fa328201ec00514ae03e40a081db09ba30045a2400782a6147426c847902ae001c3998359009229fc032402782660614013403b8246118c091803d006f00dc2404027807a120200fcb7b0009003603180b7000a0274006800f801e29dc3b98732801f29dc0a9400d80c60bb462c806b02be003c0068047002500360b4816502be003400f806300ce004c0218c9507f2014c013803b1141010e0af806b001f027405b800500c6003400f8465010e2f240a3814b00d20502006c013001e07ec01180670a5e1754006400f80d602dc00785470025003e00987a3010e003c07c82ff0256020c5718bbf06aa299c00e400f9706018c009802300ce1e8c270800f01aa057c0028b5b00e9003e270800f077a11c453885330a0a010a045cc6d0105007609383590255006605681d102ca35aa00bc08b0a11004e009800b0046005a00ac083026e00541c7401389ba008c00c812f00c6162404b85d7003a05c45a8801319a634fa04bc12f09ba0d341a887b905520044669818f03a20c1a00cc09101be021c011800b003202440ff809702a21d3c17f409780461cda046c06b0255022e3c4854c810f008c043800508d6022c005801704060532045c0870046001400d8a770211021e0978005010e04dc2c988610f6a1842043c02300c601c409784dd010e002c2c480b5094a010401b810a80830194020817119e2058457640878046018c038814d025e01ac07984dd0a26021c085808980ca1aa2043c03d010e216420e40718c02008c070406985da0ae457183550696094c6ae800b00d204dc596800480d3217c5df401f8046042c0358123013a295c05b81330572007c00581ff183e043c17686d500462b8c085401f803e04dc26e806b0246008c03385131b4607ec104852d183e043c17685e7159e28dc05080710966038a00fc0230216027452b8591016e04cc00f8b7280c704bc0318067816e30fa031c02300c6174c2ea85cd0135018e08e806302e2175c1a68351004607cc1aa85cf013a07c4076406380c602dc08e80690046019c00e881d09f6063c513807906a2031458080af02da025a03cc725011605b45448acc80cf018c08e80230bae04941a88be70f72102c12f82fd01160774005818f084a14ca031c0b7013a047401180c102c200740bb85d7089211341a68b750f720d5405380ec8047018c1aa802314fe04ba031c06700c61184354406380c6002c03c834b05ba2eec002407981b2008c0978165187e02cc031800b04a600142878089011901d60d48a7480cf019c1a5825304b6018c00580b301b2008c0978075000a05940af8c3f17922b1445081a880eb00142328bd914ad019e011812f01b202cc17382ed0006019c232813314ae00c4087406780c60b9c001802306920bb416e812f02be002c002850f05f22f240fd870d009b01340a740238166018c005807900460d3c12980050a1e0324046402380ce01d401184fb0e0101d6059806301b2019c0de807900160294061854c80cf01d435480c903b613740c680f900cd02961768351000a094c287808d8aee2b540d4406780f211ac031800b000a143c03382dd0b85019e031800b000a143c059835104a601ac001808d0aee1d44033408d97b205aa03ac35500f202cc06c8c3f09ba018c2e785d706a2097404680ad0182227c0e88b19035a289c07a81190172034c05d80ed00ea0452046c5d706a2174c2e7835500f202cc06c8c3f00c62dd405280b9011a0e3423780ed01e202fc18981f081db058c308408d80f2175c06c8c3f06a2097426e80ed011a034c0ed80f481db13740c8811901da064a05cc397031102962eb83510113096c450407989ba) (q (ReplayFast.packedGroup 5 0x41c095800b03fe001c26c801701ee00040a3827104a631b400385d700ca29fc273890f17f1000600b800300d6004c00b8047000a1164000800b03fe001c0d3802105fd000600384b101e6040c0728011000e040c00b810700ae0004005802501fe002403284e714fe2fe41aa84610946057c1a9812103e6087a004c00709be002c2478093073a04dc06d8d648003004c01b80390016005c00380090002007c00a80f702a6051c035812b0e2207fc01682730b5229d200ac06b002e0d540058015027203ac38880690f1e0f3a00ac00b002a01bc01e8004802b005c1aa801d0f1e005200fc017000200241aa800b020e0424098835b06ba0d6407f806b01e61e3c02a8137079e0f541e9801e8003002401c801700160004083835b06ba01ac00b8131029a041c2d380f301f6012c0fe8201005e008c1b981c30145008e0a68055083a068c21a84ac8003002401c800b000e000409e806b01d607fc01682f90066204c273859d05c60b8420a8a6b0342335a000c0390016008c000806b0069000601c800b00d600040cc4023801600bc6864009807e00e402180170016001c01180f7028e29fc040861309ca00bc00483f90835008e005800714fe045c0328c6d0045010e00b8007020e0dc40df861309ca302a01fc039007d00ee003804314fe00ea021c017000e2b8c53f811700ca31b4046403f8016001401f8cef021100fe677803d800e05042ce803b822e0194021403988b200e401b800b0076042438880b0807700e459e8004807300dc005802b0002116403580b102fa0f2201bc0170005007e29181fd0402007c07d812c804303e429d4017800e005c26c80650962123c3a9817100ee1c1a00bc225000e005c0818706802f2f1c00b8037000e017c010889700e900de0358073000d005e00384d90c3e0cec25886f903ca0a0c2228017050204a201ac14b01ae0f22016c11700ca2f7a013c357000d00860038bc700421d9c1414021800e0d5c063400f82120504040813880130194022400780ba0084003800914ae02c40b9803480130024007806b000e057401a402380d6065a00fc2bd03860dca007c021000e003c00f8131021a215200fc06b0012001c01f81968013002400281510042059c007813302160ae400380e702b201ac09180970c22183c082806f06aa139c129800b0286051434b400980420014004813302ce003c42a810a80130014677801f000a163c27b835b00d600ec010800f0046057c2318855000e056c098817919460bfc24280fb16661b6c03f8d1507420022011c355000e0084007885502f203fc0298696803f118c0134007810e001c00f80228053) (ReplayFast.packedGroup 4 0x600142fe8000800b12d400040038682000601b806b0002005c0018005004e051a002c001003600140018017020e001c07b84130b3a002a003c01702a6020400384d91a1a10641ce83f9001206940324009800e125407c818102be06940b840038006000400d800700120194006814d02960504018885515c6053c02c860d030d003600a80030002006c003800900ca0034008800f0102004c07740158002006c0068131005204e2009c03101fe01640894011800e00240328117083a0e74537400d800e0024044400b800e019408b8017001a0344097801906ce01040b084f502e235ac5958079015e0312004c0090016139c0b1860e8017006c000400980060024048814a8013000c273846b097a29d4000800518a206a42b881ef01b9000e013800180d6005c001801300020044004814b0196067a004c00b0012005c0018001002a014403e40158016002400384d9017a036c3c98c6c8013005c001800100220024005814d00860094017835501fe05bc3c780da8023001c00b8003002601ac25880010016001c00a8109029a03cc0988011005600bc07c819b083a06742de817b1695005600080090016005401d40118002002c084814d005600bc6674009802e000c009806b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22162 : (runProg 6 (evenMask 217) (s22162,get4 s22162 0) p22162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h84 h93 h94 h100 h104 h107 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22162 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5254 u100 100) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,(R Z6694 u116 116),Z884,Z884⟩,Z1894,(R u126 Z3201 126)⟩,⟨⟨Z267,(R Z5431 u100 100),Z267,Z267⟩,⟨(R Z1124 u94 94),(R Z6879 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3613⟩,⟨⟨(R u76 Z467 76),(R (R Z5698 u100 100) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1336 u94 94),(R Z7253 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u112 (R u104 Z2497 104) 112),(R Z4476 u100 100)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6026,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1659,(R Z7732 u116 116),Z1659,Z1659⟩,(R u126 Z2813 126),Z4931⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5289,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z6745,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u104 Z1952 104),Z3319⟩,⟨⟨(R u7 Z306 7),(R Z5469 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z6935,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2207 43),Z3854⟩,⟨⟨Z493,Z5741,Z493,Z493⟩,⟨(R u84 Z1422 84),(R Z7354 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4530⟩,⟨⟨(R u7 Z719 7),(R Z6226 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,(R (R Z7768 u28 28) u116 116),Z1717,Z1717⟩,(R Z2874 u117 117),(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5350,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R Z6791 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u104 (R u71 Z2007 71) 104),Z3385⟩,⟨⟨(R u71 Z331 71),(R Z5596 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),(R Z7032 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4216⟩,⟨⟨(R u76 Z583 76),Z5786,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7449 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2632,Z4584⟩,⟨⟨Z761,Z6422,Z761,Z761⟩,(R Z1760 u100 100),(R u57 Z2947 57),(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5378 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1072 u117 117),(R (R Z6846 u28 28) u116 116),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2083,Z3470⟩,⟨⟨(R u1 Z389 1),(R Z5661 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z7118 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2393 126),(R Z4299 u117 117)⟩,⟨⟨(R Z620 u29 29),Z5954,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1581 93),Z7587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2671,Z4700⟩,⟨⟨(R u76 Z801 76),(R Z6554 u28 28),(R u76 Z801 76),(R u76 Z801 76)⟩,(R Z1817 u107 107),(R u126 (R u121 Z2998 121) 126),(R Z5204 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5262,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z6716,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1919,(R u126 Z3207 126)⟩,⟨⟨Z287,(R Z5444 u100 100),Z287,Z287⟩,⟨Z1129,(R Z6891 u28 28),Z1129,Z1129⟩,Z2171,Z3637⟩,⟨⟨Z476,(R (R Z5703 u100 100) u117 117),Z476,Z476⟩,⟨(R Z1340 u94 94),Z7274,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u112 Z2503 112),(R Z4491 u100 100)⟩,⟨⟨Z689,(R Z6062 u28 28),Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z7741 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2821 u117 117),(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5301,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),Z6760,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u104 Z1961 104),Z3351⟩,⟨⟨(R u71 Z318 71),Z5485,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z6940,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2245 43),Z3931⟩,⟨⟨(R u76 Z525 76),Z5763,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,Z7370,Z1427,Z1427⟩,Z2596,Z4543⟩,⟨⟨(R u7 Z725 7),Z6318,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z7812,Z1729,Z1729⟩,Z2885,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5358 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6808 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2016 71),Z3413⟩,⟨⟨(R u7 Z336 7),Z5615,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),Z7059,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2344 u125 125),(R Z4239 u117 117)⟩,⟨⟨(R u76 Z588 76),Z5830,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1490 93),Z7461,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2656,Z4640⟩,⟨⟨(R Z782 u48 48),(R Z6454 u28 28),(R Z782 u48 48),(R Z782 u48 48)⟩,(R Z1764 u100 100),(R u121 Z2952 121),(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5394,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1082,Z6856,Z1082,Z1082⟩,(R u57 Z2093 57),Z3491⟩,⟨⟨(R u65 Z418 65),(R (R Z5668 u100 100) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z7145,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u63 (R u43 Z2418 43) 63),Z4304⟩,⟨⟨(R u93 Z631 93),Z5974,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1604 u127 127),(R Z7591 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2678,(R Z4713 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z6594 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1826,(R (R Z3069 u107 107) u127 127),Z5212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5269,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z6728,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1923 u117 117),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z293,(R (R Z5450 u100 100) u117 117),Z293,Z293⟩,⟨(R u7 Z1139 7),Z6900,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2185,Z3651⟩,⟨⟨(R u76 Z480 76),Z5712,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z7290 u116 116),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R u57 Z2518 57),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R Z703 u94 94),(R Z6094 u116 116),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z7746 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2830 63),Z4947⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5310,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z6780,Z961,Z961⟩,(R u104 Z1966 104),Z3357⟩,⟨⟨(R u71 Z322 71),(R Z5503 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z6961 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u112 (R u76 Z2281 76) 112),Z4092⟩,⟨⟨(R u76 Z574 76),Z5774,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1431 84),(R Z7413 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2610 u116 116),Z4560⟩,⟨⟨(R u71 Z740 71),Z6358,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z7827,Z1743,Z1743⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z4999 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5363,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6823,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u71 Z2022 71),Z3425⟩,⟨⟨(R u7 Z342 7),Z5630,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z7070,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u126 (R u112 Z2377 112) 126),Z4246⟩,⟨⟨(R u76 Z592 76),Z5854,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7484 u116 116),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R Z2661 u116 116),Z4682⟩,⟨⟨(R u112 Z788 112),(R Z6494 u28 28),(R u112 Z788 112),(R u112 Z788 112)⟩,(R u43 Z1773 43),(R u121 Z2957 121),Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5405,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6861 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u121 Z2119 121),Z3519⟩,⟨⟨(R u65 Z427 65),(R Z5682 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z7155,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u112 (R u104 Z2482 104) 112),(R Z4323 u100 100)⟩,⟨⟨(R u93 Z644 93),(R Z5990 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7596 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2731,Z4721⟩,⟨⟨(R u65 Z847 65),Z6618,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1833,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z5235 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5274,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R Z6738 u28 28),Z909,Z909⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R u126 Z3303 126)⟩,⟨⟨Z297,Z5456,Z297,Z297⟩,⟨(R u7 Z1146 7),Z6923,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2194 43),Z3756⟩,⟨⟨Z484,(R Z5728 u117 117),Z484,Z484⟩,⟨Z1389,Z7300,Z1389,Z1389⟩,(R u121 Z2547 121),(R Z4506 u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z6162 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R Z7752 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2848,Z4955⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),Z6785,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1993 7),Z3375⟩,⟨⟨(R u71 Z327 71),(R Z5590 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,Z7009,Z1197,Z1197⟩,Z2306,Z4110⟩,⟨⟨(R u76 Z578 76),Z5780,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1436 76),(R Z7432 u116 116),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2619,(R Z4576 u117 117)⟩,⟨⟨(R u71 Z748 71),Z6390,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R Z7832 u116 116),Z1756,Z1756⟩,(R u104 Z2924 104),(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5369 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u29 29),(R Z6840 u28 28),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u112 (R u104 Z2070 104) 112),Z3443⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5650,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1227 84),Z7078,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u126 (R u112 Z2386 112) 126),Z4284⟩,⟨⟨(R u76 Z596 76),Z5860,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u63 Z1560 63),(R Z7550 u116 116),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2665,Z4687⟩,⟨⟨(R u76 Z796 76),(R Z6526 u116 116),(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R Z1813 u100 100) u107 107),(R (R u121 Z2964 121) u125 125),(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5410,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z6866,Z1112,Z1112⟩,Z2136,Z3545⟩,⟨⟨Z440,(R Z5693 u100 100),Z440,Z440⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7178 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u112 (R u104 Z2489 104) 112),(R Z4470 u100 100)⟩,⟨⟨Z654,Z6006,Z654,Z654⟩,⟨(R Z1654 u94 94),(R Z7696 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4921⟩,⟨⟨Z859,Z6642,Z859,Z859⟩,Z1871,Z3120,(R Z5248 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5255 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R Z6702 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1899,(R u126 Z3202 126)⟩,⟨⟨Z268,Z5437,Z268,Z268⟩,⟨(R Z1126 u94 94),(R Z6881 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3632⟩,⟨⟨(R u76 Z469 76),(R Z5699 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1337 u94 94),(R Z7254 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u112 (R u104 Z2498 104) 112),(R Z4484 u100 100)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6046,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),(R Z7734 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2815 126),Z4932⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5290,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z6746 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u104 Z1954 104),Z3321⟩,⟨⟨(R u7 Z315 7),Z5471,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z6936 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R u43 Z2215 43) u59 59) u171 171),Z3866⟩,⟨⟨(R u43 Z512 43),Z5745,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u76 Z1423 76),(R Z7355 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4531⟩,⟨⟨(R u7 Z720 7),Z6262,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z7778,Z1723,Z1723⟩,(R (R Z2875 u117 117) u127 127),Z4981⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5352 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),Z6798,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u104 (R u71 Z2010 71) 104),Z3386⟩,⟨⟨(R u71 Z332 71),Z5606,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u20 20),(R Z7034 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2330,Z4224⟩,⟨⟨(R u76 Z584 76),Z5826,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1484 93),(R (R Z7451 u28 28) u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2634 u59 59) u179 179),Z4628⟩,⟨⟨Z772,(R Z6442 u116 116),Z772,Z772⟩,(R Z1761 u100 100),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5019⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5379,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,(R Z6847 u28 28),Z1076,Z1076⟩,(R u57 (R u43 Z2086 43) 57),Z3471⟩,⟨⟨(R u1 Z392 1),(R Z5664 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z7122,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2394 126),(R Z4300 u117 117)⟩,⟨⟨Z621,Z5958,Z621,Z621⟩,⟨(R u93 Z1582 93),(R Z7588 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2672,Z4704⟩,⟨⟨(R u112 (R u76 Z802 76) 112),(R (R Z6562 u28 28) u116 116),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,Z1820,(R u121 Z3046 121),Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z6720,Z897,Z897⟩,(R Z1920 u117 117),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z288,(R Z5446 u100 100),Z288,Z288⟩,⟨(R u7 Z1132 7),Z6892,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2177,Z3642⟩,⟨⟨(R u76 Z477 76),(R Z5705 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,Z7275,Z1341,Z1341⟩,Z2507,(R Z4492 u100 100)⟩,⟨⟨(R Z699 u94 94),Z6070,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),(R Z7742 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,Z4941⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5305,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),(R Z6762 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u104 Z1962 104),Z3352⟩,⟨⟨(R u71 Z319 71),Z5486,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z6942,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 Z2250 43),Z3935⟩,⟨⟨Z531,(R Z5764 u117 117),Z531,Z531⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7379,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2605,Z4544⟩,⟨⟨(R u71 Z733 71),Z6322,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1730,(R Z7813 u116 116),Z1730,Z1730⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5359 u100 100) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6810,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2018 71),Z3415⟩,⟨⟨(R u7 Z337 7),Z5627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),Z7062,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2345 u125 125),(R Z4240 u117 117)⟩,⟨⟨(R u76 Z589 76),(R Z5832 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7466 u116 116),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2658,Z4644⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z6462,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,Z1765,(R u121 Z2953 121),Z5044⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5395,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1088,Z6857,Z1088,Z1088⟩,(R u57 (R u43 Z2095 43) 57),Z3500⟩,⟨⟨(R u65 Z421 65),(R Z5669 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z7148,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u112 Z2429 112),Z4306⟩,⟨⟨Z632,Z5978,Z632,Z632⟩,⟨Z1606,(R Z7593 u28 28),Z1606,Z1606⟩,Z2680,(R Z4714 u117 117)⟩,⟨⟨(R u1 Z823 1),Z6602,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1827,Z3071,Z5214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5271,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z6729 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1924,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z294,(R Z5451 u100 100),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z6915 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2186,Z3661⟩,⟨⟨(R u76 Z481 76),(R Z5713 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1372,Z7295,Z1372,Z1372⟩,(R u121 Z2535 121),(R (R Z4500 u100 100) u117 117)⟩,⟨⟨(R Z704 u94 94),(R Z6130 u28 28),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),(R Z7747 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 Z2836 63),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5315 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z6781,Z969,Z969⟩,Z1975,Z3359⟩,⟨⟨(R u71 Z324 71),(R Z5504 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z6994 u28 28),Z1182,Z1182⟩,(R u76 Z2284 76),Z4098⟩,⟨⟨(R u76 Z575 76),(R Z5775 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1432 76),Z7416,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2611,Z4566⟩,⟨⟨(R u71 Z742 71),Z6370,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R Z7828 u116 116),Z1744,Z1744⟩,(R u104 Z2907 104),(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5365,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z6831,Z1023,Z1023⟩,(R u71 Z2023 71),Z3427⟩,⟨⟨(R u71 Z361 71),Z5641,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,(R Z7072 u28 28),Z1223,Z1223⟩,(R u126 Z2380 126),Z4248⟩,⟨⟨(R u76 Z593 76),Z5855,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7491 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2662 u116 116),Z4683⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z6502,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,(R u43 Z1779 43),(R u121 Z2961 121),(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5406,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6862,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u121 Z2126 121),Z3521⟩,⟨⟨(R u65 Z428 65),(R (R Z5683 u100 100) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7156 u116 116),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u112 (R u104 Z2485 104) 112),(R Z4356 u117 117)⟩,⟨⟨Z647,Z5994,Z647,Z647⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7614,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2735,Z4722⟩,⟨⟨(R u65 Z849 65),(R Z6622 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1834,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5275,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,Z6740,Z915,Z915⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z298,(R Z5460 u117 117),Z298,Z298⟩,⟨(R u7 Z1148 7),Z6925,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u43 Z2196 43),Z3795⟩,⟨⟨Z485,Z5730,Z485,Z485⟩,⟨Z1391,Z7303,Z1391,Z1391⟩,(R u121 Z2548 121),Z4514⟩,⟨⟨(R u7 Z713 7),Z6166,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R Z7753 u28 28),Z1706,Z1706⟩,Z2858,Z4956⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5340 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z6786,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1995 7),Z3376⟩,⟨⟨(R u71 Z328 71),(R Z5592 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1198,Z7018,Z1198,Z1198⟩,Z2310,Z4112⟩,⟨⟨(R u76 Z579 76),Z5781,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7437,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2620,Z4578⟩,⟨⟨(R u71 Z749 71),(R Z6394 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z7849 u116 116),Z1757,Z1757⟩,(R Z2926 u116 116),Z5010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5371,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1051 93),(R Z6841 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u112 (R u104 Z2071 104) 112),Z3445⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5653 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1232,Z7081,Z1232,Z1232⟩,(R u126 (R u112 Z2388 112) 126),Z4290⟩,⟨⟨(R u76 Z597 76),(R Z5864 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u63 Z1562 63),(R Z7562 u116 116),(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2667,Z4688⟩,⟨⟨(R u112 (R u76 Z797 76) 112),(R Z6538 u28 28),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,(R Z1814 u100 100),(R u126 (R u121 Z2992 121) 126),Z5197⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5412 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z6867 u116 116),Z1114,Z1114⟩,Z2138,Z3546⟩,⟨⟨Z446,(R (R Z5694 u100 100) u117 117),Z446,Z446⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7195,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u112 Z2490 112),(R Z4472 u100 100)⟩,⟨⟨Z657,Z6014,Z657,Z657⟩,⟨(R Z1655 u94 94),Z7714,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4925 u100 100)⟩,⟨⟨Z864,(R Z6646 u116 116),Z864,Z864⟩,Z1874,(R Z3121 u116 116),(R Z5250 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5256 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R Z6710 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1902,(R u126 Z3204 126)⟩,⟨⟨Z269,Z5441,Z269,Z269⟩,⟨(R Z1127 u94 94),(R Z6883 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3633⟩,⟨⟨(R u76 Z470 76),(R Z5700 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1338,(R (R Z7255 u28 28) u116 116),Z1338,Z1338⟩,(R u112 Z2499 112),(R Z4489 u100 100)⟩,⟨⟨Z679,Z6054,Z679,Z679⟩,⟨(R u1 Z1666 1),(R Z7737 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2816 126),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5298,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),Z6756,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1957,Z3325⟩,⟨⟨(R u7 Z316 7),Z5483,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z6937,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2242,Z3868⟩,⟨⟨(R Z514 u12 12),(R Z5748 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1425 84),(R Z7359 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4539 u117 117)⟩,⟨⟨(R u7 Z722 7),Z6266,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z7799,Z1724,Z1724⟩,(R (R Z2877 u117 117) u127 127),Z4985⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5353 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z6804 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u104 (R u71 Z2012 71) 104),Z3388⟩,⟨⟨(R u71 Z333 71),Z5609,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1209 84),Z7056,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2336,Z4232⟩,⟨⟨(R u76 Z586 76),(R Z5828 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1485 93),Z7454,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2651,Z4632⟩,⟨⟨(R Z779 u12 12),Z6446,(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z1762 u100 100),(R u121 Z2949 121),Z5034⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5380,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1077,Z6848,Z1077,Z1077⟩,(R u57 Z2089 57),Z3472⟩,⟨⟨(R u1 Z398 1),(R Z5666 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z7127,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2401,Z4302⟩,⟨⟨(R u93 Z628 93),Z5962,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1590 93),(R Z7589 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2674,(R Z4710 u117 117)⟩,⟨⟨(R u112 (R u76 Z803 76) 112),(R Z6566 u28 28),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,Z1821,(R u121 Z3048 121),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5264 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),Z6723,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1921 u117 117),(R u63 Z3231 63)⟩,⟨⟨Z290,(R Z5448 u100 100),Z290,Z290⟩,⟨(R u7 Z1135 7),Z6895,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2180,Z3645⟩,⟨⟨(R u76 Z478 76),Z5709,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1358,(R Z7276 u116 116),Z1358,Z1358⟩,(R u57 Z2509 57),(R Z4494 u100 100)⟩,⟨⟨(R Z701 u94 94),Z6074,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),(R Z7744 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2826,Z4942⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5307 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z6764,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u104 Z1963 104),Z3353⟩,⟨⟨(R u71 Z320 71),Z5497,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z6943,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2256,Z3955⟩,⟨⟨(R Z545 u107 107),Z5765,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1429 84),Z7404,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2607 u116 116),Z4545⟩,⟨⟨(R u71 Z736 71),(R Z6342 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,(R Z7815 u116 116),Z1734,Z1734⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4996 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5360 u100 100),Z88,Z88⟩,⟨(R (R u84 Z1020 84) u116 116),Z6812,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u71 Z2019 71),Z3417⟩,⟨⟨(R u7 Z339 7),(R Z5628 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z7064,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2346 u125 125),Z4244⟩,⟨⟨(R u76 Z590 76),(R Z5833 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z7470,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2659,Z4674⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z6466,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,(R u43 Z1767 43),(R u121 Z2955 121),Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5403,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6859,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 Z2115 121),Z3505⟩,⟨⟨(R u65 Z422 65),(R Z5670 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7150 u116 116),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u112 Z2431 112),(R Z4321 u100 100)⟩,⟨⟨(R u93 Z635 93),Z5982,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1614,(R Z7594 u28 28),Z1614,Z1614⟩,Z2683,(R Z4715 u117 117)⟩,⟨⟨(R u65 Z843 65),Z6606,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1828,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z5219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5272,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),Z6731,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1931,(R u126 Z3301 126)⟩,⟨⟨Z295,(R Z5452 u100 100),Z295,Z295⟩,⟨(R u7 Z1143 7),Z6920,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2187,Z3665⟩,⟨⟨(R u76 Z482 76),Z5714,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1379,(R Z7297 u28 28),Z1379,Z1379⟩,(R u121 Z2541 121),(R Z4502 u100 100)⟩,⟨⟨Z705,Z6138,Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z7750 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 Z2839 63),Z4950⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5319,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),Z6782,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1990 7),Z3372⟩,⟨⟨(R u71 Z325 71),Z5506,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1191,(R (R Z6999 u28 28) u116 116),Z1191,Z1191⟩,(R u112 (R u76 Z2287 76) 112),Z4104⟩,⟨⟨(R u76 Z576 76),Z5776,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z7421 u116 116),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R Z2612 u116 116),Z4572⟩,⟨⟨(R u71 Z745 71),Z6374,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R Z7830 u116 116),Z1746,Z1746⟩,(R u104 Z2914 104),Z5006⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5367,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),Z6833,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u112 (R u104 Z2058 104) 112),Z3428⟩,⟨⟨(R u71 Z362 71),Z5645,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z7073,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2382 126),(R Z4266 u100 100)⟩,⟨⟨(R u76 Z594 76),(R Z5857 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,(R (R Z7529 u28 28) u116 116),Z1553,Z1553⟩,(R Z2663 u116 116),Z4684⟩,⟨⟨(R u112 Z794 112),Z6506,(R u112 Z794 112),(R u112 Z794 112)⟩,(R u43 Z1782 43),(R u121 Z2962 121),(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5408 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z6863,Z1105,Z1105⟩,(R u121 Z2128 121),Z3522⟩,⟨⟨(R u65 Z431 65),(R Z5684 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7168 u116 116),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u112 Z2487 112),(R Z4422 u100 100)⟩,⟨⟨Z652,Z5998,Z652,Z652⟩,⟨Z1650,(R Z7616 u116 116),Z1650,Z1650⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4723⟩,⟨⟨(R u65 Z854 65),Z6626,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1838,(R Z3118 u116 116),Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5287,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z6741,Z917,Z917⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R u126 Z3305 126)⟩,⟨⟨(R u7 Z304 7),Z5462,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z6928,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u43 Z2198 43),Z3823⟩,⟨⟨Z486,Z5738,Z486,Z486⟩,⟨Z1392,(R Z7305 u116 116),Z1392,Z1392⟩,Z2560,Z4516⟩,⟨⟨(R u7 Z714 7),(R Z6194 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z7764 u28 28) u116 116),Z1712,Z1712⟩,(R (R Z2872 u117 117) u127 127),Z4960⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5346,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),Z6787,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1996 7),Z3382⟩,⟨⟨(R u71 Z329 71),(R Z5593 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1202,(R Z7020 u116 116),Z1202,Z1202⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4116⟩,⟨⟨(R u76 Z581 76),(R Z5783 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 Z1438 84),(R Z7442 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2623,Z4580⟩,⟨⟨(R u71 Z751 71),(R Z6410 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z7851 u116 116),Z1758,Z1758⟩,(R u57 Z2945 57),Z5015⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5374,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1054 93),(R Z6844 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u112 (R u104 Z2076 104) 112),Z3446⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5657 u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1235,(R Z7097 u28 28),Z1235,Z1235⟩,(R u126 (R u112 Z2390 112) 126),Z4291⟩,⟨⟨(R u76 Z598 76),Z5866,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u63 Z1563 63),(R Z7568 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2668,(R Z4694 u117 117)⟩,⟨⟨(R u112 Z799 112),(R Z6542 u28 28),(R u112 Z799 112),(R u112 Z799 112)⟩,(R (R Z1815 u100 100) u107 107),(R u126 (R u121 Z2996 121) 126),Z5198⟩⟩,⟨⟨⟨Z247,(R Z5413 u117 117),Z247,Z247⟩,⟨Z1118,(R Z6872 u116 116),Z1118,Z1118⟩,Z2145,Z3548⟩,⟨⟨Z459,(R Z5695 u100 100),Z459,Z459⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7200 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u112 (R u104 Z2491 104) 112),(R Z4473 u100 100)⟩,⟨⟨Z663,Z6018,Z663,Z663⟩,⟨(R Z1656 u94 94),(R Z7716 u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u126 Z2809 126),Z4926⟩,⟨⟨Z873,Z6650,Z873,Z873⟩,Z1879,(R Z3123 u116 116),(R Z5252 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5258,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z6715,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1908,(R u126 Z3205 126)⟩,⟨⟨Z270,(R Z5443 u100 100),Z270,Z270⟩,⟨(R Z1128 u94 94),Z6889,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3635⟩,⟨⟨Z473,(R (R Z5702 u100 100) u117 117),Z473,Z473⟩,⟨(R Z1339 u94 94),(R Z7270 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u112 (R u104 Z2500 104) 112),(R Z4490 u100 100)⟩,⟨⟨Z683,Z6058,Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R Z7739 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2818 126),Z4935⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5299 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),Z6757,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1960,Z3326⟩,⟨⟨(R u7 Z317 7),(R Z5484 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6939,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2244 43),Z3898⟩,⟨⟨(R u76 Z522 76),Z5750,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R (R Z7360 u28 28) u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4542⟩,⟨⟨(R u7 Z723 7),(R Z6310 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z7801 u116 116),Z1726,Z1726⟩,Z2878,Z4989⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5357 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),Z6807,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u104 (R u71 Z2013 71) 104),Z3412⟩,⟨⟨(R u7 Z335 7),Z5611,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R Z7058 u28 28),Z1212,Z1212⟩,(R Z2342 u125 125),Z4233⟩,⟨⟨(R u76 Z587 76),Z5829,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1487 93),(R Z7459 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2655,(R Z4636 u117 117)⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6450,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1763,(R u121 Z2951 121),Z5042⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5391,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1079,(R Z6854 u116 116),Z1079,Z1079⟩,(R u57 Z2091 57),Z3488⟩,⟨⟨(R u65 Z415 65),(R Z5667 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z7133 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u63 (R u43 Z2413 43) 63),Z4303⟩,⟨⟨Z629,Z5970,Z629,Z629⟩,⟨(R u93 Z1591 93),(R Z7590 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2677,(R Z4712 u117 117)⟩,⟨⟨(R u1 Z814 1),Z6570,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1822,(R u121 Z3059 121),(R Z5210 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5266,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z6724,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1922 u117 117),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z291,(R Z5449 u100 100),Z291,Z291⟩,⟨(R u7 Z1137 7),Z6897,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2183,Z3649⟩,⟨⟨(R u76 Z479 76),Z5711,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z7288 u116 116),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R u57 Z2512 57),(R Z4496 u100 100)⟩,⟨⟨(R Z702 u94 94),Z6090,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),(R Z7745 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2827 63),Z4946⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5308 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z6773,Z958,Z958⟩,(R u104 Z1965 104),Z3355⟩,⟨⟨(R u71 Z321 71),Z5501,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z6944 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2268 u12 12) u48 48),(R Z4076 u100 100)⟩,⟨⟨(R u76 Z573 76),Z5766,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1430 76),(R Z7409 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2608 u116 116),Z4548⟩,⟨⟨(R u71 Z739 71),Z6354,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1738,(R Z7817 u116 116),Z1738,Z1738⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5361 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6816 u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u71 Z2021 71),Z3422⟩,⟨⟨(R u7 Z340 7),Z5629,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z7067,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2347 u125 125),Z4245⟩,⟨⟨(R u76 Z591 76),Z5835,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7472 u116 116),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2660 u116 116),(R Z4679 u117 117)⟩,⟨⟨(R u76 Z785 76),(R Z6486 u116 116),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u43 Z1770 43),(R u121 Z2956 121),(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5404 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6860,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 Z2117 121),Z3517⟩,⟨⟨(R u65 Z424 65),(R Z5681 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z7154,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2453 u107 107) u127 127),(R Z4322 u100 100)⟩,⟨⟨(R u93 Z641 93),Z5986,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7595 u28 28) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2690 u20 20),(R Z4716 u117 117)⟩,⟨⟨(R u65 Z845 65),Z6614,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1832,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5273 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),Z6733,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z296,Z5454,Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z6922 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2188,Z3729⟩,⟨⟨Z483,Z5715,Z483,Z483⟩,⟨Z1388,Z7298,Z1388,Z1388⟩,(R u121 Z2542 121),(R Z4504 u100 100)⟩,⟨⟨(R u7 Z707 7),Z6142,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z7751 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2840 63),(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5323 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z6784,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1992 7),Z3373⟩,⟨⟨(R u71 Z326 71),(R Z5588 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1196,(R Z7000 u28 28),Z1196,Z1196⟩,Z2295,(R Z4106 u117 117)⟩,⟨⟨(R u76 Z577 76),Z5777,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1435 84),Z7427,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2613,(R Z4574 u117 117)⟩,⟨⟨(R u71 Z746 71),Z6386,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z7831,Z1755,Z1755⟩,(R u104 Z2920 104),Z5007⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5368,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z6837 u116 116),Z1046,Z1046⟩,(R u112 (R u104 Z2064 104) 112),Z3441⟩,⟨⟨(R u71 Z363 71),(R Z5648 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),Z7076,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u126 Z2384 126),(R Z4268 u100 100)⟩,⟨⟨(R u76 Z595 76),(R Z5858 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1559,Z7548,Z1559,Z1559⟩,(R Z2664 u116 116),Z4686⟩,⟨⟨(R u76 Z795 76),Z6522,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1788,(R u121 Z2963 121),Z5054⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5409,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z6865,Z1108,Z1108⟩,(R Z2131 u107 107),Z3524⟩,⟨⟨Z436,(R Z5685 u100 100),Z436,Z436⟩,⟨Z1288,(R Z7170 u116 116),Z1288,Z1288⟩,(R u112 (R u104 Z2488 104) 112),(R Z4424 u100 100)⟩,⟨⟨Z653,Z6002,Z653,Z653⟩,⟨(R Z1653 u94 94),(R Z7693 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4724⟩,⟨⟨(R u65 Z856 65),Z6638,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1843 u40 40) u164 164),(R Z3119 u116 116),Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5288 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,Z6744,Z928,Z928⟩,(R u104 Z1951 104),(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u7 Z305 7),Z5465,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z6934,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u43 Z2202 43),Z3824⟩,⟨⟨Z491,(R Z5739 u117 117),Z491,Z491⟩,⟨Z1393,(R Z7322 u28 28),Z1393,Z1393⟩,Z2576,Z4524⟩,⟨⟨(R u7 Z716 7),Z6202,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1713,(R Z7765 u28 28),Z1713,Z1713⟩,(R (R Z2873 u117 117) u127 127),Z4964⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5348 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),Z6790,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1997 7),Z3384⟩,⟨⟨(R u71 Z330 71),(R Z5595 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R Z7025 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4208 u100 100)⟩,⟨⟨(R u76 Z582 76),(R Z5784 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),(R Z7446 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2626,Z4582⟩,⟨⟨Z758,Z6418,Z758,Z758⟩,(R Z1759 u100 100),(R u57 Z2946 57),Z5016⟩⟩,⟨⟨⟨Z141,Z5376,Z141,Z141⟩,⟨(R u93 Z1060 93),(R Z6845 u28 28),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u104 (R Z2079 u100 100) 104),Z3469⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5658 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1239 57),Z7107,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2391 126),(R Z4298 u117 117)⟩,⟨⟨Z599,(R Z5869 u117 117),Z599,Z599⟩,⟨(R u93 Z1580 93),(R Z7578 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2669,(R Z4696 u117 117)⟩,⟨⟨(R u112 Z800 112),(R Z6546 u28 28),(R u112 Z800 112),(R u112 Z800 112)⟩,(R (R Z1816 u100 100) u107 107),(R u126 (R u121 Z2997 121) 126),Z5202⟩⟩,⟨⟨⟨Z265,Z5415,Z265,Z265⟩,⟨Z1121,Z6878,Z1121,Z1121⟩,Z2151,Z3550⟩,⟨⟨(R Z462 u12 12),(R Z5696 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7217 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u112 (R u104 Z2495 104) 112),(R Z4474 u100 100)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6022 u116 116),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1658 u94 94),Z7717,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u126 Z2812 126),Z4927⟩,⟨⟨Z882,(R Z6666 u116 116),Z882,Z882⟩,Z1893,(R u126 Z3200 126),(R Z5253 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22162 ok22162)
