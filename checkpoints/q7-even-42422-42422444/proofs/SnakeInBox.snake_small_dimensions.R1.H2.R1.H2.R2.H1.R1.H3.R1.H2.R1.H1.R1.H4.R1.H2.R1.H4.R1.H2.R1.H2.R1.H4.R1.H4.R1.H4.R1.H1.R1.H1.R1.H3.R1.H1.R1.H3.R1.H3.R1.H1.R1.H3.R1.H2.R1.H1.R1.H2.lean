import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s20578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130507970141470742) (lf 155653) (lf 155653)) (node (lf 819754100241744018) (lf 1071965570347958342) (lf 819754100241744018) (lf 819754100241744018)) (lf 16577781959) (lf 15033171992)) (node (node (lf 95118293049477) (lf 138001997414448) (lf 95118293049477) (lf 95118293049477)) (lf 55531042086981) (lf 2056419) (lf 12080627764)) (node (node (lf 954848892909928580) (lf 82466593488904) (lf 954848892909928580) (lf 954848892909928580)) (lf 1695823) (lf 3195163) (lf 105561572851776)) (node (node (lf 2885984291) (lf 81369229459476) (lf 2885984291) (lf 2885984291)) (lf 52232909905995) (lf 11543830572) (lf 137999044263944))) (node (node (node (lf 1204359) (lf 1130511268944838682) (lf 1204359) (lf 1204359)) (lf 1581239) (lf 60480320979018) (lf 1035913684658733084)) (node (node (lf 1695889) (lf 1103490773510832196) (lf 1695889) (lf 1695889)) (lf 1630279) (lf 2056411) (lf 981884782781349942)) (node (node (lf 50031738740763) (lf 5369020424) (lf 50031738740763) (lf 50031738740763)) (lf 16040845519) (lf 3244331) (lf 126457528238156)) (node (node (lf 58827831877675) (lf 999880487445594132) (lf 58827831877675) (lf 58827831877675)) (lf 105785658228184424664121374) (lf 475143) (lf 16442327048))) (node (node (node (lf 4630618117) (lf 138002265882660) (lf 4630618117) (lf 4630618117)) (lf 69823216705567) (lf 61030076833871) (lf 112161729380396)) (node (node (lf 5435957257) (lf 138002265931850) (lf 5435957257) (lf 5435957257)) (lf 13490512069) (lf 141303352131776) (lf 112157300195386)) (node (node (lf 10537361549) (lf 1071964470836232200) (lf 10537361549) (lf 10537361549)) (lf 6107586627) (lf 3342663) (lf 126458467762266)) (node (node (lf 24741830492172) (lf 765696601867190298) (lf 24741830492172) (lf 24741830492172)) (lf 7181475939) (lf 14630871130) (lf 137998104920076))) (node (node (node (lf 9740205138888510980100) (lf 16844980262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1597507) (lf 62129789599792) (lf 819754095341912116)) (node (node (lf 1220629) (lf 891789696731021320) (lf 1220629) (lf 1220629)) (lf 981897982089117834) (lf 3195149) (lf 131948912394298)) (node (node (lf 12819095707) (lf 666609716033650700) (lf 12819095707) (lf 12819095707)) (lf 1827027) (lf 109960223064075) (lf 15301853284)) (node (node (lf 1369155863667154988) (lf 7305793452179133595690) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 15906676933) (lf 16107233392) (lf 1130507970007253012)))) (node (node (node (node (lf 286731) (lf 1130512368188047382) (lf 286731) (lf 286731)) (lf 29140413874196) (lf 16175128805) (lf 16107044888)) (node (node (lf 6346382602072256233604) (lf 134705073340464) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 125907840311491) (lf 1859763) (lf 100062672142390)) (node (node (lf 1237015) (lf 82468740972552) (lf 1237015) (lf 1237015)) (lf 7449747535) (lf 3178789) (lf 116561655005256)) (node (node (lf 12013887651) (lf 891794094777827348) (lf 12013887651) (lf 12013887651)) (lf 51683154083914) (lf 12080021515) (lf 16844636168))) (node (node (node (lf 1597579) (lf 137999044706330) (lf 1597579) (lf 1597579)) (lf 34638576050203) (lf 16175177957) (lf 1080949680932519964)) (node (node (lf 1302663) (lf 1103503967650562116) (lf 1302663) (lf 1302663)) (lf 98531217785703672605851654) (lf 2105581) (lf 125356540198966)) (node (node (lf 85232590957989897410068490) (lf 108856349163528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 53331750395977) (lf 3244337) (lf 13691240524)) (node (node (lf 10994736881380117200906) (lf 82468741087254) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 123710025195727) (lf 105562445267008) (lf 134706147213320))) (node (node (node (lf 13221666949) (lf 138003608223780) (lf 13221666949) (lf 13221666949)) (lf 105565935550638) (lf 13503584177088541573198) (lf 123156845821996)) (node (node (lf 1543675923) (lf 138003608223824) (lf 1543675923) (lf 1543675923)) (lf 50032947060803) (lf 3219847) (lf 14227767354)) (node (node (lf 1302559) (lf 122052099571720) (lf 1302559) (lf 1302559)) (lf 14295916739) (lf 3178833) (lf 119855224012890)) (node (node (lf 129753983303820) (lf 882790194729222170) (lf 129753983303820) (lf 129753983303820)) (lf 15504023779) (lf 15301927012) (lf 1130514566540247052))) (node (node (node (lf 352267) (lf 138000118186026) (lf 352267) (lf 352267)) (lf 5033746499) (lf 140753663541484) (lf 864790091615698996)) (node (node (lf 46731190542357) (lf 675621309442588680) (lf 46731190542357) (lf 46731190542357)) (lf 44535388872717) (lf 3162383) (lf 131949851967546)) (node (node (lf 15100797085) (lf 675616915288408076) (lf 15100797085) (lf 15100797085)) (lf 1826967) (lf 98965106622488) (lf 1080990362862747750)) (node (node (lf 1466419) (lf 108857020432432) (lf 1466419) (lf 1466419)) (lf 61029808365607) (lf 10469212184) (lf 1130514567077117972)))) (node (node (node (node (lf 548899) (lf 1130525562327777302) (lf 548899) (lf 548899)) (lf 1499191) (lf 1892553) (lf 10469457948)) (node (node (lf 7527046286980775231620) (lf 1103490773108179006) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 117111747289221) (lf 2007253) (lf 8043645207327418089526)) (node (node (lf 10256632915856606773254) (lf 104457765683208) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 6375989319) (lf 3162407) (lf 126457259802696)) (node (node (lf 10773348923200854310916) (lf 7305766418486741418004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1126021967331803290) (lf 1080963975187660854) (lf 134702925594632))) (node (node (node (lf 7158066364012550996100) (lf 16844636196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 34088820228122) (lf 15906676909) (lf 819749697295401004)) (node (node (lf 1695903) (lf 1103492972668338246) (lf 1695903) (lf 1695903)) (lf 15503777987) (lf 69826438225983) (lf 100064014712886)) (node (node (lf 981871590655615114) (lf 891817184522125320) (lf 981871590655615114) (lf 981871590655615114)) (lf 53331750363153) (lf 3277119) (lf 126458065109076)) (node (node (lf 95668988559498) (lf 82468741185558) (lf 95668988559498) (lf 95668988559498)) (lf 794718) (lf 954875280248963148) (lf 1103464381473275916))) (node (node (node (lf 188423) (lf 16844718118) (lf 188423) (lf 188423)) (lf 105015575691422) (lf 1080995317645164718) (lf 126455380754476)) (node (node (lf 5570224147) (lf 666609712007053320) (lf 5570224147) (lf 5570224147)) (lf 99740291179273090748661770) (lf 3318163) (lf 14630469690)) (node (node (lf 4228112407) (lf 666609713080860684) (lf 4228112407) (lf 4228112407)) (lf 1744981) (lf 3342687) (lf 125359358771296)) (node (node (lf 16040452267) (lf 107757508788260) (lf 16040452267) (lf 16040452267)) (lf 15504007331) (lf 15436144742) (lf 1130534357749841932))) (node (node (node (lf 1400971) (lf 1130514568553513002) (lf 1400971) (lf 1400971)) (lf 15235326147) (lf 811091) (lf 116560312827956)) (node (node (lf 99516339626131) (lf 855765297221763080) (lf 99516339626131) (lf 99516339626131)) (lf 112713566560397) (lf 3293455) (lf 116561118134336)) (node (node (lf 15101075601) (lf 7305793435686459179020) (lf 15101075601) (lf 15101075601)) (lf 14966907031) (lf 131950455947288) (lf 1032298)) (node (node (lf 3557187603) (lf 891817185193279550) (lf 3557187603) (lf 3557187603)) (lf 61029808136231) (lf 12214255640) (lf 1130534358286712852)))) (node (node (node (node (lf 1204357) (lf 137999044362266) (lf 1204357) (lf 1204357)) (lf 12819292311) (lf 131956832239816) (lf 123155772080156)) (node (node (lf 1187979) (lf 138001460625470) (lf 1187979) (lf 1187979)) (lf 8412634141899923931268) (lf 7986798647) (lf 112162400469046)) (node (node (lf 13745439023113) (lf 5369004040) (lf 13745439023113) (lf 13745439023113)) (lf 14966972619) (lf 3309863) (lf 116561923440716)) (node (node (lf 1324114368157466630) (lf 7453376399873705295892) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 53332690034767) (lf 119855827861562) (lf 134703462531080))) (node (node (node (lf 2483101701) (lf 138001460477988) (lf 2483101701) (lf 2483101701)) (lf 35738356244511) (lf 62129856929895) (lf 11543199788)) (node (node (lf 1140957193) (lf 1103503967784779846) (lf 1140957193) (lf 1140957193)) (lf 40136939708425) (lf 69826371108926) (lf 105560230330426)) (node (node (lf 15944730714125) (lf 891820483057057800) (lf 15944730714125) (lf 15944730714125)) (lf 101553901350691461298487312) (lf 3162439) (lf 123159932829786)) (node (node (lf 24741897609229) (lf 882787995705966614) (lf 24741897609229) (lf 24741897609229)) (lf 1843423) (lf 13691314252) (lf 134699569954828))) (node (node (node (lf 1630343) (lf 134703462531110) (lf 1630343) (lf 1630343)) (lf 532528) (lf 1974385) (lf 94566456573996)) (node (node (lf 12013723795) (lf 765688905285599240) (lf 12013723795) (lf 12013723795)) (lf 8043708269824413548682) (lf 3227913) (lf 126450951569466)) (node (node (lf 1302679) (lf 7010429357724455305228) (lf 1302679) (lf 1302679)) (lf 14295916741) (lf 3342703) (lf 15033417824)) (node (node (lf 62126769446957) (lf 891820483057057830) (lf 62126769446957) (lf 62126769446957)) (lf 6778798116) (lf 1138794) (lf 137998641709076))) (node (node (node (lf 80999653353768227677749252) (lf 134702925594672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 55530505150531) (lf 2007251) (lf 126455917625396)) (node (node (lf 117108525670533) (lf 81369229328392) (lf 117108525670533) (lf 117108525670533)) (lf 112713499443340) (lf 3227927) (lf 125357211287616)) (node (node (lf 123158188507280) (lf 675621313334919188) (lf 123158188507280) (lf 123158188507280)) (lf 1843401) (lf 10470088732) (lf 134700106678280)) (node (node (lf 12148170915) (lf 999906875724660804) (lf 12148170915) (lf 12148170915)) (lf 16040911075) (lf 13422362648) (lf 137998775926806))))) (node (node (node (node (node (lf 286725) (lf 1103489670912180246) (lf 286725) (lf 286725)) (node (lf 1482805) (lf 999910174259544138) (lf 1482805) (lf 1482805)) (lf 131407143526599) (lf 15301640216)) (node (node (lf 112710479093893) (lf 138002265882672) (lf 112710479093893) (lf 112710479093893)) (lf 97926090784102505085681668) (lf 2056403) (lf 900819985864540214)) (node (node (lf 954862087519248530) (lf 855766396733407240) (lf 954862087519248530) (lf 954862087519248530)) (lf 5436465227) (lf 3277083) (lf 131954281152576)) (node (node (lf 2886000675) (lf 891794094777745428) (lf 2886000675) (lf 2886000675)) (lf 52232909905947) (lf 11543863340) (lf 16441966600))) (node (node (node (lf 1335431) (lf 1130512368456482842) (lf 1335431) (lf 1335431)) (lf 1581237) (lf 60480320978986) (lf 10469851164)) (node (node (lf 1302667) (lf 1130512371275055172) (lf 1302667) (lf 1302667)) (lf 56629748359235) (lf 2105595) (lf 1008906379203444790)) (node (node (lf 50031738707987) (lf 882798990016725000) (lf 50031738707987) (lf 50031738707987)) (lf 1071978770998051014) (lf 3309867) (lf 13691076684)) (node (node (lf 10994520700901422022666) (lf 1071938082557263892) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 12913288357932668928030) (lf 475147) (lf 16844980232))) (node (node (node (lf 4630814725) (lf 16442327076) (lf 4630814725) (lf 4630814725)) (lf 11732696719620923899934) (lf 69826438324303) (lf 116559775957036)) (node (node (lf 5436219409) (lf 1130525565817438282) (lf 5436219409) (lf 5436219409)) (lf 1646791) (lf 3162371) (lf 1080976068271767610)) (node (node (lf 86322065875085) (lf 909835981346619400) (lf 86322065875085) (lf 86322065875085)) (lf 6107586579) (lf 3195211) (lf 1035947769519194202)) (node (node (lf 130303739125901) (lf 84665616859162) (lf 130303739125901) (lf 130303739125901)) (lf 6778806339) (lf 119855223881735) (lf 1130507969470382092))) (node (node (node (lf 9740205143287027277830) (lf 138003608223782) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 4765294659) (lf 7583957040) (lf 100067638165556)) (node (node (lf 29138736029715) (lf 909804095508938760) (lf 29138736029715) (lf 29138736029715)) (lf 1679437) (lf 3244301) (lf 868410)) (node (node (lf 14966579355) (lf 8191020978444014092300) (lf 14966579355) (lf 14966579355)) (lf 1728711) (lf 126452897726475) (lf 1080990361923174502)) (node (node (lf 1369155862660481040) (lf 891806190077001770) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1099008066820260036) (lf 16107266160) (lf 1103489670777962516)))) (node (node (node (node (lf 548875) (lf 1130514567211335702) (lf 548875) (lf 548875)) (lf 3557064724) (lf 1892581) (lf 1032216)) (node (node (lf 7526974222789667537028) (lf 138003608223792) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 125908377182403) (lf 1728691) (lf 1080963973643714614)) (node (node (lf 30238650343447) (lf 999881586956746760) (lf 30238650343447) (lf 30238650343447)) (lf 5302214727) (lf 3195173) (lf 119860189937736)) (node (node (lf 15235113123) (lf 909808493555744788) (lf 15235113123) (lf 15235113123)) (lf 122610245001371) (lf 12080734260) (lf 138000118136840))) (node (node (node (lf 1335443) (lf 1130525562596212762) (lf 1335443) (lf 1335443)) (lf 32439015923739) (lf 16175177933) (lf 10470015004)) (node (node (lf 1433735) (lf 1130525565414785092) (lf 1433735) (lf 1433735)) (lf 12027736542807803314182) (lf 2007277) (lf 126456051843126)) (node (node (lf 120407060603027) (lf 111055640854536) (lf 120407060603027) (lf 120407060603027)) (lf 62127843418185) (lf 3309873) (lf 119860995244116)) (node (node (lf 783720904639398026) (lf 891795194289373206) (lf 783720904639398026) (lf 783720904639398026)) (lf 1008928926708908190) (lf 918844284206678088) (lf 138004682096648))) (node (node (node (lf 107762072780933) (lf 134706147213348) (lf 107762072780933) (lf 107762072780933)) (lf 105565935550622) (lf 13503584177088541540430) (lf 125355869110316)) (node (node (lf 1812111379) (lf 138004682096720) (lf 1812111379) (lf 1812111379)) (lf 58829979623499) (lf 3252619) (lf 1035947767908483130)) (node (node (lf 2080595991) (lf 130849266335752) (lf 2080595991) (lf 2080595991)) (lf 1794259) (lf 3342673) (lf 131956025983066)) (node (node (lf 129753983303820) (lf 882809985133166628) (lf 129753983303820) (lf 129753983303820)) (lf 15369789635) (lf 126450951569415) (lf 134699570298892))) (node (node (node (lf 614411) (lf 1130507971483648042) (lf 614411) (lf 614411)) (lf 13356277955) (lf 974947) (lf 105565196386356)) (node (node (lf 29138736029701) (lf 81366276538376) (lf 29138736029701) (lf 29138736029701)) (lf 43985633099844) (lf 3211535) (lf 1032250)) (node (node (lf 15101075615) (lf 693631310845132812) (lf 15101075615) (lf 15101075615)) (lf 2023623) (lf 112159246352408) (lf 15436071014)) (node (node (lf 3691421747) (lf 7305793463174249873470) (lf 3691421747) (lf 3691421747)) (lf 56631493189671) (lf 11543085080) (lf 134700107169812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103512760656707606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638307680295) (lf 1974501) (lf 105563585773596)) (node (node (lf 253969) (lf 1130512370872401982) (lf 253969) (lf 253969)) (lf 125908377182341) (lf 2007221) (lf 864791191127326774)) (node (node (lf 12282159251) (lf 107756703219720) (lf 12282159251) (lf 12282159251)) (lf 7449731143) (lf 3211559) (lf 13422641224)) (node (node (lf 10773348927598900822020) (lf 855765298430066708) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1126020317460381850) (lf 12214919222) (lf 138001460477960))) (node (node (node (lf 1089541) (lf 138000118136868) (lf 1089541) (lf 1089541)) (lf 32438948806682) (lf 15906480301) (lf 100067101294636)) (node (node (lf 1695919) (lf 1130514570432561222) (lf 1695919) (lf 1695919)) (lf 8486430125394151096454) (lf 69826908110942) (lf 131953610063926)) (node (node (lf 981870491076804746) (lf 104458973855752) (lf 981870491076804746) (lf 981870491076804746)) (lf 62127843385361) (lf 3350935) (lf 14227947604)) (node (node (lf 1417261) (lf 7231979443291280621590) (lf 1417261) (lf 1417261)) (lf 6510329936) (lf 1008918475777507404) (lf 1130485979237498892))) (node (node (node (lf 319495) (lf 138001460477990) (lf 319495) (lf 319495)) (lf 1581121) (lf 131957436039342) (lf 1035922480751755308)) (node (node (lf 10134659219) (lf 675616911396012040) (lf 10134659219) (lf 10134659219)) (lf 99740291233317385788735498) (lf 3350935) (lf 119855223881786)) (node (node (lf 6375596055) (lf 666609713215078412) (lf 6375596055) (lf 6375596055)) (lf 5704925252) (lf 3244399) (lf 126458870415456)) (node (node (lf 16040583343) (lf 108857020432420) (lf 16040583343) (lf 16040583343)) (lf 1035953273856082082) (lf 15435874315) (lf 1130485979774369812))) (node (node (node (lf 1663115) (lf 138000118448170) (lf 1663115) (lf 1663115)) (lf 13624729795) (lf 811059) (lf 119858847760436)) (node (node (lf 117108525670547) (lf 882786895388639240) (lf 117108525670547) (lf 117108525670547)) (lf 130305886871693) (lf 3326223) (lf 119859653066816)) (node (node (lf 105563720745104) (lf 882782498147827724) (lf 105563720745104) (lf 105563720745104)) (lf 1108007568218308758) (lf 1105944) (lf 16107159664)) (node (node (lf 3959873587) (lf 1071961172301447230) (lf 3959873587) (lf 3959873587)) (lf 65427854647335) (lf 7114014744) (lf 1130488178931875862)))) (node (node (node (node (lf 1335429) (lf 1130496975293464602) (lf 1335429) (lf 1335429)) (lf 1107989974220161174) (lf 61030076801067) (lf 125354795368476)) (node (node (lf 1187975) (lf 1130525565012131902) (lf 1187975) (lf 1187975)) (lf 8412670170696942895236) (lf 2023655) (lf 116560447045686)) (node (node (lf 1269787) (lf 107756703236104) (lf 1269787) (lf 1269787)) (lf 16040714443) (lf 3326247) (lf 119860458373196)) (node (node (lf 1324114369164140550) (lf 891794095449096212) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 69825498701915) (lf 9060565050) (lf 138001997414408))) (node (node (node (lf 4630585349) (lf 134703328296996) (lf 4630585349) (lf 4630585349)) (lf 69823350956091) (lf 69826572574827) (lf 94566456180780)) (node (node (lf 3288473613) (lf 1130525565549002822) (lf 3288473613) (lf 3288473613)) (lf 44535120453641) (lf 17248952545) (lf 12885426234)) (node (node (lf 1946370068) (lf 909834881834975240) (lf 1946370068) (lf 1946370068)) (lf 101553901350691461298454544) (lf 3211591) (lf 125358956118106)) (node (node (lf 26941055082509) (lf 7453376400973216923670) (lf 26941055082509) (lf 26941055082509)) (lf 2105569) (lf 1026937272333533268) (lf 137998104838156))) (node (node (node (lf 40133852209157) (lf 138001997414438) (lf 40133852209157) (lf 40133852209157)) (lf 1581247) (lf 62129856716849) (lf 131952938975276)) (node (node (lf 14161207443) (lf 76969035268104) (lf 14161207443) (lf 14161207443)) (lf 927853687049044106) (lf 3293449) (lf 1080990361923141690)) (node (node (lf 1564831) (lf 7231790286609372577804) (lf 1564831) (lf 1564831)) (lf 14295916693) (lf 3252619) (lf 126459138850916)) (node (node (lf 62125695672337) (lf 107757508788262) (lf 62125695672337) (lf 62125695672337)) (lf 55531914428452) (lf 9060728938) (lf 1130496974890811412))) (node (node (node (lf 81000833945388945089052676) (lf 138001460478000) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 46734412161093) (lf 2056439) (lf 12080463924)) (node (node (lf 117110136348821) (lf 999880487445102600) (lf 117110136348821) (lf 117110136348821)) (lf 129756131049612) (lf 3277079) (lf 1035933474525855808)) (node (node (lf 123158188490896) (lf 7305604288900155785236) (lf 123158188490896) (lf 123158188490896)) (lf 15101239497) (lf 10470121500) (lf 137998641561608)) (node (node (lf 12148170899) (lf 909835981749305414) (lf 12148170899) (lf 12148170899)) (lf 15504007367) (lf 13690830872) (lf 1130496975025029142))))) (node (node (node (node (node (lf 548869) (lf 1130511268676403222) (lf 548869) (lf 548869)) (lf 3557179428) (lf 135805726941383) (lf 15435874328)) (node (node (lf 112711552835717) (lf 16442327088) (lf 112711552835717) (lf 112711552835717)) (lf 97926681079912863791333380) (lf 2056371) (lf 981884780365168694)) (node (node (lf 954862087049461892) (lf 882787994900283400) (lf 954862087049461892) (lf 954862087049461892)) (lf 5436465223) (lf 3293467) (lf 12885934144)) (node (node (lf 3422904355) (lf 81369229475860) (lf 3422904355) (lf 3422904355)) (lf 52232909840411) (lf 954862086109429812) (lf 16844619784))) (node (node (node (lf 1597575) (lf 1130514567479771162) (lf 1597575) (lf 1597575)) (lf 12886393012) (lf 60480320782378) (lf 85770363551772)) (node (node (lf 1433739) (lf 134703328395332) (lf 1433739) (lf 1433739)) (lf 56630151028807) (lf 2056429) (lf 123157516910646)) (node (node (lf 85231410240267290920763402) (lf 891806189405683720) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 53331750412361) (lf 3178801) (lf 131955086458956)) (node (node (lf 10994736873683535806474) (lf 7305604289999667413014) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 12913288357382577569822) (lf 1138746) (lf 134705073340424))) (node (node (node (lf 10000375941) (lf 16844980260) (lf 10000375941) (lf 10000375941)) (lf 11732696719070832541726) (lf 69826438291535) (lf 981879283881033772)) (node (node (lf 1187981) (lf 1130534361910591562) (lf 1187981) (lf 1187981)) (lf 1646789) (lf 3187075) (lf 13690830906)) (node (node (lf 10537312397) (lf 108857020432392) (lf 10537312397) (lf 10537312397)) (lf 1745107) (lf 3244363) (lf 1080983764853407834)) (node (node (lf 11611226252) (lf 765696602269892634) (lf 11611226252) (lf 11611226252)) (lf 7181492323) (lf 1080987064931844192) (lf 1103490769752735756))) (node (node (node (lf 106507) (lf 134706147213350) (lf 106507) (lf 106507)) (lf 5033730115) (lf 16175194349) (lf 98963160514612)) (node (node (lf 29139004465171) (lf 76971182751752) (lf 29139004465171) (lf 29139004465171)) (lf 44535388921925) (lf 3293453) (lf 8456585274)) (node (node (lf 12819095703) (lf 8781316788803793485836) (lf 12819095703) (lf 12819095703)) (lf 1827015) (lf 1105931) (lf 15435907174)) (node (node (lf 11216124835161333661712) (lf 1071961172301299760) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 1892455) (lf 131949851967499) (lf 1103490770289606676)))) (node (node (node (node (lf 286739) (lf 134700241387542) (lf 286739) (lf 286739)) (lf 12148170901) (lf 16175128777) (lf 98966515908636)) (node (node (lf 7527046280383705464964) (lf 138004682096688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 125907840344261) (lf 9224480056518695862450) (lf 12214288438)) (node (node (lf 84022336846697872777953286) (lf 891797393312530440) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6375989323) (lf 3227941) (lf 123158724870216)) (node (node (lf 55528894341157) (lf 81369229557780) (lf 55528894341157) (lf 55528894341157)) (lf 1126021967331868874) (lf 1008906381149601846) (lf 16442064904))) (node (node (node (lf 1597587) (lf 1130534358689366042) (lf 1597587) (lf 1597587)) (lf 34088820293674) (lf 16175177901) (lf 98967589650476)) (node (node (lf 1695879) (lf 1103512763743715396) (lf 1695879) (lf 1695879)) (lf 12027736546106405347334) (lf 140754267570412) (lf 1035927978309894198)) (node (node (lf 711654513434574986) (lf 5369102344) (lf 711654513434574986) (lf 711654513434574986)) (lf 62128917192781) (lf 3326257) (lf 123159530176596)) (node (node (lf 95669055742090) (lf 7305676347593705472022) (lf 95669055742090) (lf 95669055742090)) (lf 1843297) (lf 1026930675263766600) (lf 1103463281961631756))) (node (node (node (lf 1105927) (lf 138004682096676) (lf 1105927) (lf 1105927)) (lf 105565935485086) (lf 131957436235982) (lf 1035922479409578028)) (node (node (lf 1812127763) (lf 1103512765488545886) (lf 1812127763) (lf 1812127763)) (lf 58829979607107) (lf 3260675) (lf 119853881704506)) (node (node (lf 4228112411) (lf 5534689831825006821388) (lf 4228112411) (lf 4228112411)) (lf 1728707) (lf 3277151) (lf 1080983765792981082)) (node (node (lf 15839109260) (lf 1071961172301299748) (lf 15839109260) (lf 15839109260)) (lf 15369789603) (lf 126450951569419) (lf 137998105182220))) (node (node (node (lf 1155211) (lf 1130511270018580522) (lf 1155211) (lf 1155211)) (lf 13624713411) (lf 974931) (lf 109963242962996)) (node (node (lf 46732801155093) (lf 81366410756104) (lf 46732801155093) (lf 46732801155093)) (lf 43985633050636) (lf 3244303) (lf 109964048269376)) (node (node (lf 15100780689) (lf 6272586616372495335436) (lf 15100780689) (lf 15100780689)) (lf 1630359) (lf 116557292929048) (lf 16107044970)) (node (node (lf 3959857203) (lf 882809985938522174) (lf 3959857203) (lf 3959857203)) (lf 65428391780423) (lf 12080021528) (lf 137998642053140)))) (node (node (node (node (lf 1106053) (lf 1130534358420930582) (lf 1106053) (lf 1106053)) (lf 34638307581975) (lf 1876169) (lf 116558702215196)) (node (node (lf 253963) (lf 1130514569895690302) (lf 253963) (lf 253963)) (lf 8412670172896167502018) (lf 8523800679) (lf 105565330604086)) (node (node (lf 12282224791) (lf 108856349065224) (lf 12282224791) (lf 12282224791)) (lf 7449862223) (lf 3227943) (lf 131954818023496)) (node (node (lf 56628540137507) (lf 7305793440084505690132) (lf 56628540137507) (lf 56628540137507)) (lf 9224371956382669815962) (lf 12214951990) (lf 134703328296968))) (node (node (node (lf 872488965) (lf 16442064932) (lf 872488965) (lf 872488965)) (lf 1564735) (lf 1080994217999302828) (lf 819749698637578284)) (node (node (lf 7600842271574581133446) (lf 134703462613062) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1646665) (lf 69826908110910) (lf 12214845494)) (node (node (lf 981871590588432522) (lf 999903577189629960) (lf 981871590588432522) (lf 981871590588432522)) (lf 101553310987325458780586000) (lf 3178821) (lf 131955623329876)) (node (node (lf 26941055131685) (lf 7305766419586253045782) (lf 26941055131685) (lf 26941055131685)) (lf 794704) (lf 1026932874287022156) (lf 134699569938444))) (node (node (node (lf 581639) (lf 134703328296998) (lf 581639) (lf 581639)) (lf 4362584112) (lf 1080995317645164718) (lf 1080958476085968940)) (node (node (lf 10403094675) (lf 76968229961736) (lf 10403094675) (lf 10403094675)) (lf 120410416455883) (lf 3178761) (lf 15033172026)) (node (node (lf 6375858207) (lf 6272559594774731063308) (lf 6375858207) (lf 6375858207)) (lf 5704925204) (lf 3285391) (lf 15033253984)) (node (node (lf 130854635823274) (lf 882809985133166630) (lf 130854635823274) (lf 130854635823274)) (lf 1876069) (lf 126452293746699) (lf 1130488178797658132))) (node (node (node (lf 1155085) (lf 1130525563669954602) (lf 1155085) (lf 1155085)) (lf 14161600707) (lf 64877763379250) (lf 123157382692916)) (node (node (lf 117110136283283) (lf 891794094777597960) (lf 117110136283283) (lf 117110136283283)) (lf 130305886822541) (lf 3162391) (lf 981890280339488832)) (node (node (lf 123155906789520) (lf 891789697402585100) (lf 123155906789520) (lf 123155906789520)) (lf 1843413) (lf 810733703893778460) (lf 134699569741832)) (node (node (lf 3959840803) (lf 891820483728162884) (lf 3959840803) (lf 3959840803)) (lf 531485236082262086) (lf 475160) (lf 134700241027094)))) (node (node (node (node (lf 1597573) (lf 137999044444186) (lf 1597573) (lf 1597573)) (lf 12953510069) (lf 61030076604459) (lf 1035913683316555804)) (node (node (lf 1302673) (lf 1103512763341062206) (lf 1302673) (lf 1302673)) (lf 8412670172895966150788) (lf 16577781943) (lf 981884781439172662)) (node (node (lf 50031738724379) (lf 108856349081608) (lf 50031738724379) (lf 50031738724379)) (lf 14966972615) (lf 3162411) (lf 123158993305676)) (node (node (lf 10847144912192639614982) (lf 8191246162823429537812) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 69825364451407) (lf 7114014731) (lf 134703730999304))) (node (node (node (lf 1409392645) (lf 134703462531108) (lf 1409392645) (lf 1409392645)) (lf 69823350956087) (lf 69826572574823) (lf 105564659515436)) (node (node (lf 5435957261) (lf 1130534361642156102) (lf 5435957261) (lf 5435957261)) (lf 44535120437257) (lf 17248952513) (lf 981894675969933370)) (node (node (lf 15944663597068) (lf 107757508788232) (lf 15944663597068) (lf 15944663597068)) (lf 1728595) (lf 3227975) (lf 1035947768177016922)) (node (node (lf 26391299309604) (lf 891795194960723990) (lf 26391299309604) (lf 26391299309604)) (lf 1859683) (lf 14228185172) (lf 1130496974353940492))) (node (node (node (lf 40133852274697) (lf 138002265882662) (lf 40133852274697) (lf 40133852274697)) (lf 17248559295) (lf 7584202832) (lf 1080958477025542188)) (node (node (lf 12013756563) (lf 855760899175186440) (lf 12013756563) (lf 12013756563)) (lf 981897982156300426) (lf 3326217) (lf 15435874362)) (node (node (lf 1826975) (lf 7305577262904345001996) (lf 1826975) (lf 1826975)) (lf 14295802005) (lf 3187075) (lf 15301689444)) (node (node (lf 62126769446929) (lf 108857020432422) (lf 62126769446929) (lf 62126769446929)) (lf 15906676963) (lf 8456585227) (lf 134700106907668))) (node (node (node (lf 81000834017446539126980612) (lf 134703328297008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 55530505183301) (lf 2023651) (lf 98964503085108)) (node (node (lf 117110136283269) (lf 1071938082556772360) (lf 117110136283269) (lf 117110136283269)) (lf 1062962225558880396) (lf 3293463) (lf 126456722931776)) (node (node (lf 1335331) (lf 891794094777729044) (lf 1335331) (lf 1335331)) (lf 15034122440) (lf 981879282806915079) (lf 134700240912392)) (node (node (lf 12282388643) (lf 8191264204709729747014) (lf 12282388643) (lf 12282388643)) (lf 16577847527) (lf 14227767320) (lf 134700241125398))))) (node (node (node (node (node (lf 155659) (lf 1103490770423824406) (lf 155659) (lf 155659)) (lf 3557179412) (lf 1108016365720846534) (lf 868376)) (node (node (lf 112711552966797) (lf 16844980272) (lf 112711552966797) (lf 112711552966797)) (lf 117111747289283) (lf 1859795) (lf 1008906378532044854)) (node (node (lf 954862087519248516) (lf 891795194289242120) (lf 954862087519248516) (lf 954862087519248516)) (lf 6376005711) (lf 3326235) (lf 112163608428616)) (node (node (lf 6644129827) (lf 7453250299084138692628) (lf 6644129827) (lf 6644129827)) (lf 50033349713947) (lf 12080701492) (lf 16441982984))) (node (node (node (lf 1204363) (lf 134700509823002) (lf 1204363) (lf 1204363)) (lf 34638576115739) (lf 58830449360938) (lf 131951865233436)) (node (node (lf 1695883) (lf 138001863278660) (lf 1695883) (lf 1695883)) (lf 12027628456416746422278) (lf 2105589) (lf 1008906380545622070)) (node (node (lf 85232590831888008332066826) (lf 107756703318024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 62127843434569) (lf 3211569) (lf 1080976069211586636)) (node (node (lf 10994736881380184383498) (lf 891795194289356822) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 15101321435) (lf 105560230330379) (lf 138003608223752))) (node (node (node (lf 13221601413) (lf 134705073340452) (lf 13221601413) (lf 13221601413)) (lf 864796144030826654) (lf 13503521126143666995278) (lf 119858310889516)) (node (node (lf 1204243) (lf 134705073340496) (lf 1204243) (lf 1204243)) (lf 1663051) (lf 3195139) (lf 112158642372666)) (node (node (lf 86321998758028) (lf 999907975236206600) (lf 86321998758028) (lf 86321998758028)) (lf 14698586323) (lf 3342667) (lf 14630600794)) (node (node (lf 15839109290) (lf 7305793443383040573466) (lf 15839109290) (lf 15839109290)) (lf 6913024067) (lf 15033491552) (lf 1130512367516958732))) (node (node (node (lf 221195) (lf 138004682096678) (lf 221195) (lf 221195)) (lf 5570601027) (lf 17248952559) (lf 12080070708)) (node (node (lf 29139004497941) (lf 999876089398525960) (lf 29139004497941) (lf 29139004497941)) (lf 44535388921869) (lf 3326221) (lf 16107044922)) (node (node (lf 14966841503) (lf 7305586270103599759372) (lf 14966841503) (lf 14966841503)) (lf 2023647) (lf 85770966892568) (lf 131956831289446)) (node (node (lf 1369155863667154960) (lf 107757508788272) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 61029808365639) (lf 1138814) (lf 1130512368053829652)))) (node (node (node (node (lf 548883) (lf 137998776270870) (lf 548883) (lf 548883)) (lf 134152566751380) (lf 1974503) (lf 819740902544556060)) (node (node (lf 7527046286980976582794) (lf 1130511271360757822) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 125908377247941) (lf 2007269) (lf 100064014319670)) (node (node (lf 10256524826167014998022) (lf 93461307228168) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7449731147) (lf 3309861) (lf 125357748158536)) (node (node (lf 10773132750418740527108) (lf 7231979442191768993812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1126021967331868826) (lf 100062672109579) (lf 16844718088))) (node (node (node (lf 1597603) (lf 16441983012) (lf 1597603) (lf 1597603)) (lf 34088820293658) (lf 15906676941) (lf 819749694074175532)) (node (node (lf 1433759) (lf 1130534361507938372) (lf 1433759) (lf 1433759)) (lf 12027736546106338197510) (lf 69826975227967) (lf 12214681654)) (node (node (lf 8043492070650799079562) (lf 882809985133166600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 62128917192777) (lf 3244351) (lf 125358553464916)) (node (node (lf 94569476931722) (lf 891795194289455126) (lf 94569476931722) (lf 94569476931722)) (lf 6510329936) (lf 13422878792) (lf 1130484879725854732))) (node (node (node (lf 73735) (lf 138000118136870) (lf 73735) (lf 73735)) (lf 864796144030826654) (lf 131957436235950) (lf 8855473077860397006892)) (node (node (lf 3422740499) (lf 1130534363252768862) (lf 3422740499) (lf 3422740499)) (lf 99739700883462732043010058) (lf 3293443) (lf 1080983764853276730)) (node (node (lf 6375596059) (lf 5682263784414951669772) (lf 6375596059) (lf 6375596059)) (lf 14698569875) (lf 3318163) (lf 14630764634)) (node (node (lf 12819226795) (lf 891820483057057828) (lf 12819226795) (lf 12819226795)) (lf 15504007363) (lf 1080990363466727526) (lf 1130525561656688652))) (node (node (node (lf 1269899) (lf 1130512369530224682) (lf 1269899) (lf 1269899)) (lf 14161584323) (lf 974899) (lf 112162266251316)) (node (node (lf 46732801187861) (lf 81367081844744) (lf 46732801187861) (lf 46732801187861)) (lf 130305886871749) (lf 3260687) (lf 112163071557696)) (node (node (lf 15101075613) (lf 76971183046668) (lf 15101075613) (lf 15101075613)) (lf 14967005383) (lf 123154362794008) (lf 131949851967594)) (node (node (lf 3557187619) (lf 8781532989073698357310) (lf 3557187619) (lf 3557187619)) (lf 65428391780391) (lf 100059450884120) (lf 1130525562193559572)))) (node (node (node (node (lf 1138821) (lf 137999044345882) (lf 1138821) (lf 1138821)) (lf 65425170161703) (lf 1974473) (lf 119857237147676)) (node (node (lf 9961593097067841011718) (lf 134702925742142) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 7822338331541218279556) (lf 8523800631) (lf 109963377180726)) (node (node (lf 819742003734659206) (lf 111055640756232) (lf 819742003734659206) (lf 819742003734659206)) (lf 13893198023) (lf 3260711) (lf 13422805064)) (node (node (lf 1324087979878400006) (lf 882786896194338836) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 1826911) (lf 100064014286859) (lf 138001863180296))) (node (node (node (lf 1409359877) (lf 16844718116) (lf 1409359877) (lf 1409359877)) (lf 35738356244535) (lf 1957999) (lf 94565114003500)) (node (node (lf 1187857) (lf 138001997496390) (lf 1187857) (lf 1187857)) (lf 44535120453701) (lf 69826907979838) (lf 981890277923356730)) (node (node (lf 1286173) (lf 1071961172301299720) (lf 1286173) (lf 1286173)) (lf 101553901283135817486237712) (lf 3195205) (lf 14228111444)) (node (node (lf 26941055131661) (lf 7305793441184017317910) (lf 26941055131661) (lf 26941055131661)) (lf 17248821471) (lf 1080976069815566412) (lf 137998104821772))) (node (node (node (lf 1237127) (lf 138001863180326) (lf 1237127) (lf 1237127)) (lf 532542) (lf 131407076245678) (lf 11543593004)) (node (node (lf 10403111059) (lf 76968364179464) (lf 10403111059) (lf 10403111059)) (lf 981897982156300482) (lf 3211529) (lf 15301640250)) (node (node (lf 1302683) (lf 666609713886167052) (lf 1302683) (lf 1302683)) (lf 5704810516) (lf 3309935) (lf 131956428636256)) (node (node (lf 35737416605713) (lf 1071961172301299750) (lf 35737416605713) (lf 35737416605713)) (lf 6778798148) (lf 131948912394247) (lf 134700106809364))) (node (node (node (lf 42334217805837) (lf 1130534359763107882) (lf 42334217805837) (lf 42334217805837)) (lf 1613893) (lf 2023669) (lf 125356405981236)) (node (node (lf 99516339626117) (lf 909808493555515400) (lf 99516339626117) (lf 99516339626117)) (lf 129756131049668) (lf 3211543) (lf 123158187999296)) (node (node (lf 123158188507292) (lf 7305586274501646270484) (lf 123158188507292) (lf 123158188507292)) (lf 1745097) (lf 954848891969896476) (lf 137998104625160)) (node (node (lf 12282405043) (lf 8191246189211708604484) (lf 12282405043) (lf 12282405043)) (lf 531485236082262054) (lf 12885426200) (lf 137998775910422)))) (node (node (node (node (lf 1138823) (lf 1130507970409906202) (lf 1138823) (lf 1138823)) (lf 1499317) (lf 58830516477995) (lf 8855473069064303984668)) (node (node (lf 1433745) (lf 1130534361105285182) (lf 1433745) (lf 1433745)) (lf 8412670172896167501956) (lf 2023607) (lf 119858981978166)) (node (node (lf 50029859659795) (lf 111055640772616) (lf 50029859659795) (lf 50029859659795)) (lf 16040714439) (lf 3195179) (lf 125358016593996)) (node (node (lf 1400875) (lf 909808493958610964) (lf 1400875) (lf 1400875)) (lf 12913153249393756454942) (lf 9329000506) (lf 138002265882632))) (node (node (node (lf 2483134469) (lf 138001997414436) (lf 2483134469) (lf 2483134469)) (lf 69823216705591) (lf 69826438324327) (lf 109962706092076)) (node (node (lf 3288473609) (lf 134703731048522) (lf 3288473609) (lf 3288473609)) (lf 13490512069) (lf 17248821441) (lf 13422362682)) (node (node (lf 10537361557) (lf 999906875724562440) (lf 10537361557) (lf 10537361557)) (lf 6107603027) (lf 3293511) (lf 8855473103149164445786)) (node (node (lf 26391299309580) (lf 8191246163922941165590) (lf 26391299309580) (lf 26391299309580)) (lf 6913040483) (lf 119853881704455) (lf 134699570036748))) (node (node (node (lf 9739988966106397196292) (lf 16442327078) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 2105537) (lf 7584202800) (lf 11543756844)) (node (node (lf 7748434236364146507923) (lf 882782497342062600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 981896882577490058) (lf 3178765) (lf 126452293746746)) (node (node (lf 10671579287) (lf 7453151215494289850380) (lf 10671579287) (lf 10671579287)) (lf 1098995421161226388) (lf 3219847) (lf 131956697071716)) (node (node (lf 1369129474381414416) (lf 8781505956480817807402) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 15369789637) (lf 9329164394) (lf 137998641790996))) (node (node (node (lf 81000834017453136398098442) (lf 134703462531120) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 55531042054213) (lf 2023603) (lf 131953475846196)) (node (node (lf 810733704834072708) (lf 82465788182536) (lf 810733704834072708) (lf 810733704834072708)) (lf 129756131000460) (lf 3162395) (lf 12885770304)) (node (node (lf 2617548835) (lf 909808493555646484) (lf 2617548835) (lf 2617548835)) (lf 1794139) (lf 94567328989228) (lf 137998775795720)) (node (node (lf 12282388627) (lf 999907975236288582) (lf 12282388627) (lf 12282388627)) (lf 16040911047) (lf 14630469656) (lf 137998776008726))))))
set_option maxRecDepth 524288 in
private def p20578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a8618788c900d22a84265851515562182550c4ed012e053c41445cb86e228e4550830f083a111c2a984cb0a2a172c43185d780a62aaa2e5c4a10bae103c2e58acd0e79175e25085d70e8a2b365558ac7870a2062550c06906e2128450f8a39104a2174461805315560c540a78515099613b404b876381862302326c1651472024c16884a50946120423d8407158e193455084690ec52a86250845b0c9e076c0d0873d00d22adc43088b710522aac1898acd0a291d8e55087628c9b1294563819f038e193256bc43b0e85193623d8481080e024c25284a308d2193256ac4e90aba137a563cac50f162b1c4374ad3808e0232563cac715a30aec4394653817606ec0f1464f8dbe10ec36c461f89421cfc36d811d0c3d193632686530876193a567c30f062622ca566c4cb02422b22542c54109a7025c26984f289a3144428c84c509a2135429f8a84958f2b1455b847b0902101c0b28a3901262b1c1684acb89962b262768096958f12942518469157d2b160b28ac3839e2b0610c8250957f2a042508a83103621bc439878b0626116c39f86db02422af604b84e909da131426584d50a7a2a1654280609577156c29e4ab98ec61b6c0d081e2956f014c02a885a956b01a42508ab50612116c3b1873f0db606840f18525098a13a428880971556048440c4ab590c222dc55583130a32134429f82ac95630664557c17d03612aae0c1819885a32aac1684a7f87e229fa555c78f154b03044434aa3828a05ca550c1a10db529fe13482ae85a3056c168806d10a2024c5578ab110d2295405580b3154229fc5554aa183062a8402984a114722074551819907ca0fc44408a1f154a220c04b841d09d613242a1837111160e143a482d3087a09843a28ab3882e0aca551ca39103a2a840298515099613b404b814f1546222a558c1cf14a92abe0338069103a21a451081cf155b00ac0d84aab9542014c04b84ed099614545538aa980a6065c51f817d10d2073c0d84aa7842228ea53fca6d14fd2a9651c881d029e0dc444542d19476024c168888695431284187831314cb220c50f888085a321445328a4310d2060c0298211032e145426584ed0f82019405e8309012e05245508a39103a053c168888a947301bc51c42d180a601941848515099613b405e80970292144c264854315460c6418e888311021074173826905a12a8e2508a3c954305243ff822102a60934445809f0cbb0ee40bc46558c9e195421f865c953f287c45d4a9d818e0334525881a9537208c50f88249533017c000810c9513030c1848a8883cb079404b4a9780f2077c54ac4e11527157c2934a918ab613e2547c4f9151b156c2764a8b94320432544c09708b6079627881e50a5713442954a878296053c4084a85800a0aa2541c06700d2206a540c0c3017e1e8a53dca7b14fa06d453fc81d02961ffa53ec81b02961fea53dc7f70296205a516c06d028a28b253cc05f1463025c51884d48a0715542814093812629de25281c714eb073c52b4a7380a6025c51b84ed04a6132c12485150422065a538ca3f04a629be10882488afb15f42884a6d8282296a535c1df1436065a534c55d0a21299e2af850094cb12940e64a1585c6128450f82f1117a22bc4658055060a098c15b8a61119e0c641d583ad1429298e2ae853894c30c1402a814f14bf025c27684cb0a7a0a9a52ec0970a02157c2754a5b89422966037813094af056c52ac25b0499294e04b84ed099613e40874a4b82c22882069c0d3022d024e5218877012622340da884c948b13ec2aa8516944b043402f84f50afb157426a40938afa092410c815b0afa024c5218a2510ed15f61298a4310ee1284522857d012601a45254a25944a2052522ca43148a21da521c071148529160348a450126219c0298253149728bc4464a45948a292c049881514aa09340e78877144b294c06380cd1449295640a80510126094c52a81cf111a21dc0348a2f945e232a52aca4b14a9285e0398a1694ab08841284a5380a20924108811110ce294627e8183032e293e2688518949b0f042104a4b8942120c23d816702ca0584467882d070a2314524ca1f06e5291e28c809709a213c2522c219049128e62508a389487073c0d64093812620b40a588151483086451dc25b0491024e0a48095012612840378131027e04dc0a087f10fa200f403c84e10992149c0a480931476093412981df111928fe0c181969477052425080a5016628ec4678a3d87720eaa51dc4a102a6053c40a882d1473035c09a4a3783be28d604b8a338a4a28c62ae84e8945f128406181df0a4a1314274809706060c145144a2d808a0222515c4a106220c34514c8bd143e2312513c09d013e0942512ca211059288e24a84b494431284125c06f0269092612580af049111b60e98457016209321fbc497096d0e26070820686871194256426787120f5c1ec846d04ce010c1fb817f06850dbe217828f05ed0d0e19f83430506004c29a855d0985037e1b8836f01bd287e039831704e60b8250ec0d301fd286e288855d0a4928662aa84fa88030acc1fd84010919285e18c82e087670c0c19c417b87360eca0bbc17b013a05da50ac2a7066a284e29c855d0a9128463cf83850f4d283e25f84ac941b120c23c84ac941710cc256446383b2118a504c1f3046e08b2503c1d903792816195832f0e39) (ReplayFast.packedGroup 6 0x86408b483183da0812222ca8b00a613bc28b8097088a06722e6c5cd10621ef2538c4a110e2287c4374a2780e2073c0d681b1036605f45394833812e1ede5468a3e8df7156c28a46558ff61f6c3c58645823204322f2c0bf01761dda2e6c1bb036e20ca26cc55b09b1132e250879f143e1e6a262c0530c89110620e885c85a3217450f885a83c3014456e41d78126128416881e103ae110442e87f915b601cc50f805110b60c4c262884f00d2096c124821114ae02cc170802d149620640a580cd15b913260618096898b01cc25081cf036200bc17080b114a9110622081d703c2024c16884a10992287c40588410f3e05fc01c85cd017e014c25284a308d22304184845b03c6149429484c5099613a428884d90332065c02f843f0216179404b45cd836606d452188708993024c16884a50946120423d8407099220fc1f88469108a116c3b344c981260b440eb805302fe13243cf822b159e22cc05f819909a2154e15d88c08993024c16881e1099211ec240840708821294251855307e210e423484a514ae073c0e3886f036a19522a9c2d1150201cc0bf847b0902101c02984a50942066428884c509aa154c3cd803900be04643f3815b14ae096c04f80b302e60b8416e814504da0bfa2a9c0930626144426285250aa6024c16884a5094611a43d1845b03c62ae40d98a430f15154e03984a109a20aec15c88a714ae09b405982e08993014c3fb877f101205fc05f831307e2066426882bb101d11060eb81e101260b44250825b0aa611043fc880b143e20243fb83f1036a2b1a220c2d103c2075c12d855300d21104250809305a2075c12d8249042207842a980510b9a287c0cf8069030628fc28984c90a3e06940da81b702b61edc41f878514da0c4c05f8a7b14ed1736034885d030628fc28984c90a3e0f9c0d245539586289c02882490422024c250848108f601cc50f840714e202cc0e782e1109e21bc016831307e2292c37d85cd033629f428a84cb09da154c04b81dd088d29c62508a1f090611ec538824c9587128440587fb00e6073c0d8824d005e02c41704a7581620942538c16706e5289e53a88708b97128450f88b683af096c53885cb144e060c049841d00a601ac1688249042228fc28984c90a3e06940eb86fe94e3024c513841d1586172c187806b05a229dc0a4814b14e206d40db881714da1eda538c18300a6069428e851f098a1324292851314e2077a53bc053012e13a427684c50996149428a8aab147e0844124825303ce10f43b84a2781260b440f0806b061e172c5618a77144e2b145218a9d00a6056c12d824904222b7c53687bd037620ca56fc06b14fa2b7604b84ed099613e40884a279486289a562ca4315ba2b1453e4add94e605fc4194ac59486058451080d50fb6296c09b805304b629b412487bd042200f403c84df09c2131426485110a4e066c0f18439087a1962561c5cb012607841688ac314ea1fea561c06b094a067c20e81830efe1fdc0e380bf036a2b1c0d28659087a147c54981e2906306d43db4645806e017a2e5c09305a229d4427841d094a071c41881b50cad07860b28ac303c108ae42e83f1116507862e581651472024c16884a509461284541864504560b4c0f0885d143e2adc42d831315b6110421c843f08d22b1256cc55f09c12b16250874d0dd206840908a35946a078a220c2d115b6024c22082d10ec6078c29284c515b11d8e0da88308883116c43041e18126059451c85cb04560b4c3228a8305a212840f08a1f0ec60f9e0da884083c3024c1f8818300a60b441f38441034a147428f84c5099214942898a3f0422092412981e10b7f116c45b444181260fc42208439087e0b4425284a3094211a445b874d0dd2030c0908a7287cf024c1f882d1036a20fa169c4a1103220941f88a1f104508ae0b28a390b96024c115881907e20db4411422b812619140b285cb05a208d45628a3915061074169886306e2216c1f683e7083a08aa169c30f029e0e14169836d10b50b4e25085bf04d20b4c2a184c909d6025c56dc0bf0f112b6628e81a5030220c2562c0930c8a10742e5823507de0fa4562822b95b20e1c25b847504561b9256cc4a10e8d2b3645b837111912b160498645083a12841c287468c8b059451c8a830b96024c16884a1109e206c02983f110de287c1b88a2710e221d4187814f070a025c27484eb09da131426484cb0a4a150c28a8645032e0844124825303ce193621e84390e91191625083f110de287c438830f094a128c00882d3087210fc234874c8b97059451c809305a212843268a1f06e2172c562884f10ea206c438831500d6289c029837110ea053c3228097146e13b412984cb04921454108819a8c8b05941b88875070a053c03580530c8a025c513c0c310e519160d9806b00a613ac27684c9099614042a1851503360664108800d0022289c1288127059e029409b82e300ee023c3de45cb82ca19341b88a3901260b442e58763083a2b1c40c864510c52b1e034805303062aac550c1a50a26157c28f464581260b4432681650b961d8c20e819f094a12841c281c70c891d8e034816506e2128450f8a39104a2174461814f03060c543b18a728b9701a41b884a1143e28e42e5845b03b62a84412885d1186053c0298aab062a291a546ca8d0a292a86250841d11922a840298ac70b7d)) (q (ReplayFast.packedGroup 6 0x2b6a343c0b1015e115c22983e508b206641ccca1b03cd00ce0ab80af073205740198a57103d00ce05783990a42079431882c9019a019c0a480b1015e02a402784a111320304183809709d213ac276855d0abe156c26a84c70a02150c28a819907ca115c44f83f11126287c44a8385024e04dc0198261000a027615982b500c100ce04e80a3009e004c1678033006a0b8c04587c28d070b240668149009e183e30781968c6302bc52b460f8a32153c27e81108a43295c44d439983ca04240ab8149015e028c027848508f6129411a8215043618c429083990b2e019c0ae888b017e199408c87ef08861a3c114811d10ea183c0d681450399110e0a480b1015e1a0c0cd85190a9e13c404b844314e6233a341c0b1015e0f9421f8457119d165e0ae882a873308540848157016202bc23d8483072e0e642cb84b1105a1ac422b45978b2e0e5c08481570292013c250847b09060dcc50f8825061a1a0c04b81e109da00342ad8ae68d07055c0608828873304241cb86310292128423d848300ce03341c2839d0476047430781690d4e0e640f08373018217be50f88c0873b033403381490d1e0e741cd81e10d0e0de42f7805d0d0507960848157015e1284242847b0906206452b815d0436214c43181e50d820b462508631046e08f436941e582ba218c16880af02ae206403381490162028c02786b910ce114c22c8701109e06b40d98851017e0792348c4a10d221bd411f86b68e0302bc05886b910ce114c22c815d10c60b4442881571032019c0a4804f017e1d8c0f246b982ba218c057810914ae214c23d81571032128424184b10d72213c11486d30d830e14524885c8d73057443180af05a2055c40c80670292028c02781ad0366214405f8a368d630ffc1b9469d809e1a72294c4d90a510b2605780a302fa060c16446a386ca224a031c04f00c51a7601c805e8d270f9422b467d806a00dc3dd81430fb10b4625082d08ccb013c332854f0a32065c00680031449199602784db09fa2a6232cc315145518de546819a8c631284350823b0d0917ce04b824309de155429845df89420c34188880b143e20222eec87b042a1ffa2edc54f0a4516a6416822910ed169e29985408b3f2b5404b459d89d6025a2cdc869045221ea2c7c069034515fe11d825489cf152c29984e689a7134c2a5423989e2025a0fac81f14722002075c1ed040d038e0fa8a7d01d6038a098c31f06e503ae11c80eb10f612840ab8135026229b401580d5026e1f0c3f08065017600f403c84e109be157c2ae85270a3a15fc0d881d103c6227c22d88988aff1f0c032886b034a060c42942c9836221aa075ca39094a2b7c164815714da0732071ca7d103e03ac071852184a61a4c57286e481c707d453e881f01d60b2425281c714fa207c07585210446038c40e81f5033e074440c882d00a616742bf823f0482163c544882881d7038c53e881f03ea084440c80530442087c075819f03a220b440e859d0b361c0412088290b4e2a222cec82d103a128c252882908d2116c370459b847615fe33e816b83da08ca075c05310362a0c0c18aa1147d038e53e881f1032038c075822102d5148634986b8859318c431b40eb83ea08e40718253044203aa11cc4a500e201b40e4857e82d712840ac815d02d61fcc41582150d621a741cd86a281d720740fa80eb155e14442ae85250b52077a075c23914fa207c0fa84a5047e085432c85db01d508e653e881f03ea129431b859b0d120854075c7f3022e00ac0d881c681c720640298a7d103e07d425084a515d208e437286cd0c6e167c2ce86b9047a1a2455785190a2a087c2a7855b0cca17cc2678521034e206c0d8802f02fa07340628173028a021c3ea82df0d8203ac07188250592004a11cca7d1032207440f81f5047216a6061882884731a4c10880530b5208ec11c85df155e1464288854f0aba13c429281e308b22bac2ee809695d70c04229882d061220a2557c053155d16a602985a903be14a42ad8515155f28fc0cb8aaf10352ba653e81591032207c242847b0fe6086c10a86930d112b9e28a81968c63196411f86308d271a4c11b823f0e011a4e358823b0d252b9611e868883eb07d43714adb90d620e60da88388edf128c25284688cd3079c22c844c8cc3116422745cd80de06bc0d6802b015e2882118c17d035d07d611882350b9a08cc0fa81f303da1dbc51c8adb04761984334821f0d251dbe0d984a10946129440d8071035e06b401780b303a20b8440c881d105a2094029819700d60c3c28c854f09e220a423480c308b6025c120876e8b9b173440b81b5103917360ab819f14da17343e081b9106d2b8e1cd83b095bf121423d821a95b7121423d821b0d6108c6117823103e607b456f879315b61e0256fc4a115be207c0378a391002055c09a8a6d01aa1f0c3f080b902322b8a51cc15f14712b8e570804f00be13542ae8511147e214a0a1c06f0942050a570c06f094200d401b87c30fc2050e06a814302652b7e56e866102b60932330c2210446198256ec1d303ad2b6e0b08a5583ae074c52a4ac583e608fc1174a2d818a28b2561c81b083a2092508ca110f012b061ff8456953b014443a8a9d02a6044255cc26900250b46188830d05a12a2e0b28ac0949703545254a7d83ae29ee0e98a5514ef02c4539c457081e114a10cc05702ca) (q (ReplayFast.packedGroup 6 0x19c02780c1060a047c0e9889b029a1a9a08fc3050182114c22b845907ca0cdc5098520803f003c4618387003e019c02788c901820c0c08f81d303a2218c44d88750306053404b84eb09da157c2ad851f0a2a06a451f841f042d047e08f8a72834f0c0c0278269034d148602781a785760aa208fc00f1186232405380a1063e22ec13482bb0a42226c08f8875034e2a2c5434631947e144426885f38aba0f9429285f3089d069e15d800f118609a418180c1003e019c027863105520f9422784590606025c27484eb0aba157c2a4851f034d18c646183030182019c0278a84823f00cc128821111920304033804f0362218c0be88490072018426a855d0986004c08f88328a43003c18f88bb05760c0c0608067029a14820d3c33705c60b2c17282e7034e22ac3e7853583662b4a290c04f0d1e2122091c0bf01721f02007c00f03a602cc05283850942048c35b889511320b8413087b28247003c05980a507060e140a7801f00ce013c25081230a42287c16e82e105c60984136853507ca113422c8763110e22dc45380bf062218c23b1c14f00ce013c06083070f66025c45184e9057a15742a483368a6b053c0338535110e22dc45380bf06221b1e15c85de8a6b053c033804f01820c1c3d9852f10b5148602788c110ba03041838183012e0b2427584ed0abe156c28f85150352065c1e282168247003c0e880ab070a053c290400f94e6003c1c2847b09060c7c18d8a3306e5003e4028123001e0e140a7801f00ce013c36088c1019a0304183809709d213ac276855d0abe156c26a85490a02147c28a81250a6a115c1f2885d042a060c0ce45359182030405380a1063e22cc15d85350d8e068a091c385029e019c25081230ec601cc18d802505c1003e02b801f0ec620141c2814f00ce013c46080c1060e025c276855b0a2a003c22b83e5155621723e4c04f05760ab2007c067070a2304060814f009e0c1c04b84ed0ab614f4275855f0a3e1404274855d0a92135405380a1063e22cc15d853503461b1c092800f054d14d602785348d8f04dc25281b30d8e0224047804705ed1b1e4608307094a0bec3e480770d8e0e6c19a4763870a053c0338123145614863f78a7082472304438830700e206c4380817d1451007e0908123003e14840e98a471135148652385208be711640f3401f803e019c25085f300e60c6c17082611492074c44c87630d6d29262f98805863629ca2f9c01f070a29ec44a401f870a128411488050046007c01280ab015a06c42f948339192019c1818a49106621d2524c8c90606019c513888a948f019c114887500e2074451581b110c6230c0be88490072232402780c106060b2404b83e509d6115c2af831f098e2ae445d4a33912a074c5454a2f818a02d2402c3850242019c11488050d6201c40e881b102fa28a4515c07103a206c401784a106360b82514c04f1166230442e831f01820c1c22b8a2587ca0b22402c22902421fbe188838500ce00cc25084a50e0201cc18d82dd05c2098413682ff018a1ecc05a87d583a221ca380c04f1182030438047b380ce1d8e06082bb14c11c0615d88410d1f025c01c868e8deb205444f80cd045204a2279c4f3012d12be20e83870dca12bc0d446c190220e1440546b9894228a235bc4a11126226c50f838511291ac6538838510e90e9625883a48d4f025c347c4e90aba135403045dd8232043a257c4af0bb91a260718ac3105918c631880968d0f0a84341c47b09060dca318c4e90aba1354027860f80760ae403045f385c221c2166c229001e004409482cd0351177e0278abc8bbb061c0c284748b2f2b3c45e830b118914ee27480968a6b000c030403382b200ca297c1830591110e250830d06222a6a1ceca3303cd0d461ff888085072a7c461409d89aa0272121c3f1155508d625084b104521b4c12286e5070a0e0c20d885d042f085c0f2c21308e900ce0ae803302ae052405780a3009e1fcc3fc881100ce07942ef82350ff606c40178283102a090c05880a907ca0fc440482c305650a0e01981570fe6057440880b1015e1fe42ef81e500ce052402782828593291c0cc42358066057440885df0ff207940ab87f300ce052405880af009e08d440a828388ae0f94121c1990a32153c27880970182203a11ac0330ff2057440885df02ae1fcc05784a1046a202c1c2841d0e9212c452b8800846b07940ab87f300ce052405880a3009e128450f82dd05c22024171802d003a098413683f1100a00ec15c82a90a7214ec29e855d0abe156c29a84c709da0a0c009809706a2032c05c87d30f66051408041e5815e028c0be818303621fea019c1e500660b2411a8215048603340a4804f106e05fc307423583ca00cc16482150212121423d82350436090c02780bf0a5e0e740ae88cf00ce165c43a82290d1e110c3444597829202c405780a3094206c40d6802f03660b8451b830f11850e760278215017e14bc121806702ae052405780a3073a165c25883150be5165e51785a9036606b2297c0b1015e115c22983e508b20e661cc819a8487055c0a480b1015e028c2cb8aaf0a2214542ae855b0a4a14bc12184b1105a114c22c881d017e079a1cec4a1073a1a12164c1570c62207c0f28109015e057429080330d06055c40f80670592052405780a3009e177405f8687113e0c5451b81b3035a) (ReplayFast.packedGroup 6 0x534027809709d6157c28f8229059a2174441818307ce068a166c09d00ce0534027809709da156c29e84eb0abe147c280800f006612841668323147a183e19088ca8647013c307409d829a003c033809d058e0c8c30f8a2b0c421ae418485ca8c430c4c18288ca8c3f0b1c5388509860a21ca191c4a1063201cc170826d04c2009450f804f064628ac04b84e909da15742ad84d50a7a0fb430f850910b5187e02782a7055e0ae41f888568647128418c807305c20984163804f14e22a14191409d801e01fc04e83650b2d183e15d82a68647013c56882a6813b183c033814d001e0c8c30f85bf013a22cc1b8801f10150276007814d00ce16fc1c3809c8b7f0d9442d409d809e025c04e80ab06ca142603884ed0ab61454274855d0a4a00cc02788810a1206cc0d7802b02fa065c1088215022e2022284c5bf03c5027603881ad036206cc0be836509da156c28a84e90aba1424027883f0072063c0cc819703d6027230fc067029a013c04b84ed0ab6145429e82a103ca2174115819900220aba0f2c067009e025c276855b0a7a09a40f282a7057621820f2c269009e025c276855b0a7a07921f7c04f07dd0c8e033814d009e025c276855b0a7a21c4427861f10de0dc4191461f809e29fa307c00f00fe2314307861d8606232a307c867029a019c027809709da156c29e85df117a0dc400f88148bbf09a42ef82bb1195177e02782a680ff01fc1b28531883622cc18188b688370c2c18288c080ff0c840a68067009e025c276855b0a7a145403f841b10de089c0e8869288370c840a6806706e2090c4278323803e1fea121c1d11581089e027885b10de01c40e88ab080ff0c84027870104d20abc15383e505761f5422b401f819a08540f0400f8942003c00f807f143e22ec11382430646226c20d8a41150d106e46788630626019c027818307df0fc416443238486019c0a68229119e0c8c2508a1f11760c4c44585df11920fa625184a508b611a4374843f0dc1089e007801f119e128403f8a1f11760c4c033887510c60fc408f82271136053419184a1143e177c45d43238942287c45d82bb119101fe00f807f048702fc445407f803e230c03f889b001e075a113c033009e01c40e78a4310c606c4128824d036605f41088253032e14442ae852503be222a03fc00f003e233c1878067029a013c04b84eb0abe147c431807f10ea10741148183035101fe00f8863001e233c1878067029a013c1c3888b00fe116c46441e587e20aba03fc071012e13b42ad8515146a06cc0d7817d0592065c1f783e903c9007e08f807f001e089c250801f143e091432c8067029e0e0c027809709da156c28a824303ae214a122c1d7112508d61088250844f003c00f807f029e019c114822709621b9423d84a1143e120420386df08721dbc3744227844e0304465422790ce060c2508a1f00e61964027809709d213ac2ae855f09aa147c0d1888d07da06dc13687d105e20b7a03fc00f00fe0e0c00f80730cb2053c03384a10646089c05981cf05c21adc429887b04da0fc405f86c7111d089e191800f00fe0e0c00f811f094201cc0d8802f05be0b8c0d681b308f6287c24084070cb2053c033804f0946129404b84e90aba137c2a48245044e0bc40438469046a0e6c20d861f067221841f888b6883710ec21e864f023a18721c1c093113d0c8e03f800f0cb2053c033804f10d60c8c08f8acb07050c8e358801f00e6128405982e104c20c8a1c1c4f9006609441088a9d15161fea03fc01f00e6128403f80b305c200bc1c181af023e003c23d84a1003e287c240840700e60b8413682dd0cb2053c033804f012e13a42ae84d507da12c411ac4a3094a0bfc2348087046a047437286df08721ba21f6c04f117a183c4574383803e01cc250807f01660b8413086b106471ecc439407f823e01fa10bc3ed08e9047e05f8aa480ff003c23d84a1003e287c240840700e619640a78067009e128c252809709d2157426f811f0962085c0d681b1005e0b7c03f811d0dca1b7c21c84690dd1091601a807c80ff0b8c0d9804f012e13a42ae84df08f6120420384a3094a01fc113808708d208d6314862508721882113c7cd0f761f1c15d83f10bbd085e007865900ce053c027809709da156c29e86b1109e0fc43e48872823f01cc0338033094221dc0d681b1036600bc16f884d05c6285401c807d0fa1007e0078385070619640a78067009e2304060801f012e13bc2aa8531042e21c408f8add1129085e32c8067029e2304060804f012e13c42a78557118a128c25281cf112a217423488830962116c374844b044e02761f783e908e9007e1c288c10182003c46283830cb2053c033804f003e0274438809709d613b4277855f0ab6155428f85150a6200cc42e8217112a09441088234842f21740c1814f00ce08a425881a9048a106c10b409d809e01c40d8885d004600bc0be8841012e00e427482c90aba0f9404e822a803f0e1446080c1001e19640a780670066013c19182a1003e21c404b84ed09de156c2aa85150a62047c35b825104221a3e42e8235809e28fa08fc385118a053c11a401f815a029c00783850cb2053c0338033009e06c442e802b02fa025c276855b0a2a065c108811704a21b0410a8894801f1284007801f00e6287c18d82dd05c222ec171826104da22ac01d82b91192)))) (q (q (ReplayFast.packedGroup 6 0xb7442d8893012e13a4276855d0ab6149428a83f507ca113c22c8a3503ce06cc16881ad042228fc43743f590b6013c555822687df10dc0078067094221ec440814d143e0c7c121888310d2166c42881830d9a1b4c257841f0d960b5e24a83f48243003c250848108f6128c25282a105ae11a40908093080e0fb4115885107e2099e56b873c8243128c25282d708d20484150800f00ce013c240847b080e099c04b814d07060fb443d426789da156c29e826687db116c115439989620fc43a142d782420aec00784a105ae074c2298457081a1c2a16bc121006612841cc814d05ba0eac1d682d687330aec0338387809e085a0c3c067009e025c276855b0a2a13ac2af850109d2157429284d5001e213c435828500c20f940008003089a04a40cb8459046e079a0c2c895083a1d12090c2bb0542003c240847b094612940908469080e06140a683830456116c0c3887a845712843a68745087e1cfa0c3c04f10a20e641f884d0830b04840eb8121030a067c033804f012e0a8423d8481080e128c252846905760fb40c3886310a6219c18c8229070e08ac0f243ed833e003c0c388530676219a0c3c067009e025c275855f0a0213a42ae84d5001e046c142806107e200041c185a90251061625280b3014e046c15d8121030a06b40d881cd036600bc033804f012e13a4276855d0ab613542a4853d07de0fb40c385df11890fb615d82a109420b7c17182f1066e116c1f64185854211ec240840709461294234818510ed0fbe4288837111a05fc1f7412181660aec019804f064204840a782dd10c6222c126825104a6084428e863110e9147605980a7036206b41a8c17d036629aa090c351006602cc090825104220c6c033804f012e13b42ad85150d1e019c02783b286a30484033835087cf0f9433043518166029c15d8033049a094c1a881ad0366013c04b84ed0ab6145451b8399806602cc1288211014e2aa44284351809e21a44278097050a17cc2744245882e1af2090c31b014202cc05382bb00ce013c04b84e9024215741f28549089e116419b824505c6225443d82e705ca28d43e18535111d0cee250822909621b4a19ac32111910b760a6814f11350486276855b0a7a069c290812111290b3631b8096855b01cc16e4267809e0aec13342ab859a0b3a141c4a1060e0c0c1414285809e025c274855d09aa018400182c884cf0a8415382ad04c209a420d822b1189091602784ed0ab614f41538121829a019c1348700801f047c09081d7001d04861228121001e0276019804f03a60934128845308ae094c108845907ca0ffc1a8839910b5003e090800f013a1a8a090c121013a0f9c09084a1048a0cd418582670572154c03982e104da229a133c2450242027413381d31131099e019804f08a6115c22c83e51132221c133824d0556094c1424335824200cc122809d009e22640e9824d08a6115c129845907ca099c44382af050b15040f385330a59099e13082690836230210bc09709d213b42ae855b09aa14f410b82a682430aec18284a1001e00cc12283ab075a0274033804f05ae0e0c1338121012e0e1c142426788f60a84240840704ce0cd216bc2bb060a013c16b81d303a221ac429818306760a9c13082690836225219dc5390a7e15742a785490a320cec0cc845907ca113216bc30508a6115c22c83e505ad106e25083e980e60b8219ac3130c9e0b5e1568a1306750a1618982a1094213a4276855d0ab6152429e8335054e0ab4171826105ae08aa122c09d001e0c741908245013a003c190828507cf075c44c4285801e0c8425184a508d202741c1828505760c6418e830100ce046c027848108f6101c1f3841d070e025c09081e50dca10f437043e7809e220c1158ab4870f13b42ad853d0576013c1c343b3812e13b42ad853d05760e1e13482a6850b003c19084a3094a11a415d809d07060c6418e83010166029c08d848108f6101c0c281ad0366061c09081e504cf0fc41f4885083cb193c36d418780ce013c0f2888308b628d20c2c04f10d2213c1f88abe813b047c04e8229030a061c1c380730942003c18c82e104da287c451826105ba0b8c163839700ce216c1d98437116e060c01d804f057a018426a84d70aba157c288851d0a6e06640d48285078a099a1d9c4a1143e0b1c35c8309116d0e1e0c3800f030a0274182832380e6128418c82e104da0984016802500ce00cc0278861114e060c01d82b900c213542ae84c30a22004c51f80cd0422045c40741878942003c019818506320eac1d6807305c209b413082dd05c6287c0a68067009e025c27484ed0aba156c2a4853d030e228c2e582bd0669061e0278323054e0ae44534185801e061420d83b3001e061420d830306ca22da0c2c09d029a003c033804f012e13ac2af851f030a0e1c0c383b386ca22ca1c3c185001e16fc1c3801f11660dc440543878942003c019838707560eb404e8067029a013c04b84eb0abe147c274855d0a9208a41cb85bf030606a4165801f07ce12bc2268459076614be566880e895f013c51243e7917a0dc440a401f829a019c00f4387863a0c8445e42cd809e085e0028060830f08a403384ae830b0b34150809d00ce0534027809709d6157c28f818510ba08ac2974185886e11ec1508481080e08a40338387083a06a436c8187030a085a166c09d00ce) (ReplayFast.packedGroup 6 0x126410986d3070211d21d9c13107ea28e42068123094201bc019813501aa29cc0e883b3088b217440587e90883085408c8664881b003c01984a1147a0482091c03314da048a1d9c269061601ac250806f006604d406a80c71472013c04b84e909d613b42ae855f0ab6135426384f90a2a0ecc20687f90bba1f62206c4a100de00cc09a80d5018e28e40278183002600dc3e98215147d0ece250806f006604d406a8a390fb61fec1d9884e87eb04c40078825001e207401984a1147a003c40c8a7303a2206c0c1830b00d602fc071804f0942048404b82c909d213b41f2855d0ab6113429285490a2a11640f181e7032e20a40d0823d05760cdc16586d2823f047c430880f0fda0ece08c84c482630c841d98a3908f6120c09843b3801e0c84090811f063e0c0402788251052208c03583b287df09a452f43ed809e205443b886702a2085452882d6821b12840378033026a03540638a39001e038c027806b061e107442787db0ff6046410a810d09f615542778097017229b43de43a5801e1a221a8c06903c10b7605980a7001e038c01984a10c1e0c6441488c1026a107401581b110e508ae180800f01c6013c1158069012e13b42ad84f905ae107442e880b06461fa216bc04f102a1fc4191886684570c0405980a7009e08ac42787fb00d6085404b8a8f0ca9027605980a7094200cc09a802b036203540638a39001e038c242847b04360cd418c809d02a22054405841d0ff502760608301001e038c027809d05ba01a404b84ed0ab613e416b804f07e220543f88323842a191204ec2a108f6120420380c1060202cc053804f013a231442e822b10161fa40c1806906450cd651c86868647085408c84450d590b7643b83f1109d0b46007882d10320fc4150847b0902101c0608301009e048441584b10baa025c276855b0a7a1f22133c5dd0fd9094608c805e848b298c26a41a7801e00cc250881f10d601bc0d3422b801e00cc250882510e2069e5568134824305440aa8811147220aa04ec04f00d62a140d3400f823e003c0eb8121001e0c040e98a7280ff04dc0b9400f80fe048404e800f0942121423d88990452218411588b7143e2304186852f159a085410d86848457048404e830b0622230419188c8844f0b44348407f80fe048404e84a111960c4c18785ef116d01fe090818710d6142453882c7061a01fc43a4187860228ac12185308243061c0eb809d10c204841138033030e074c1288211049a094c04e8067009e28fc28c85110a9e15742788525012e079c0a78459066a114a113c18703a6048404e803304a208441268253009e21cc0388a4303620d444304187813a089c0908067009e061c04b84e909d613b42ae855f0ab614942808515048a08ac44c800f013a128411486cd0b96099c16bc44110cd099e04e822700ce003c1148129018e12842cc86d30066013c51f8aab04220b5c08b86f48457027444c8245013a089c033804f030e025c27785550a9a003c11588670b7e099a115c09d044e019c02781870242003c11542d7894210fc21e840d0d9908ae25084a3094a21cc23488cb05560f94326822a855701c404b84e90aba149416682c9042205f416881af0366077a122c09d030e003c1224283835e06cc51a4267874a218a122c47b09020a8420384a109461294430846911960fc4133873e8463013c04b84ed0ab61454274855d0a4a28fc257823d0cd1089e0a68898830f061c090809d10c222640c1814d07de06d44224187824202744308873113201c40e881b1035a05340be81b307dd0486443809d801e1284242847b02420c04182830906060a0c35c809d030e287c1b8889510ba089c03f4187830e0c2418283030d720c0400784a1112622cc03982e11456187c136822911460af4122418786120c1418186b905060c0400784a1090a11ec22981d114e2061c50f8371112a2174113c21b101608a410a8684830f0c0c18283090d720c0422981d114e2113400784a1112608a4367832708221af20c2c4a114c904860c381d70556128c252818708d2048400782d7030a05340a5822705b906160c382ab094612942348121001e019c02783f50706214c0c2845b07da01c41f28a35059206cc11843f5830e019c027809709d2157429282ab09461294234800f09420fd422d874d0d9e103611d81e687eb061c00781210946129423482ab05ae219c1b6801f102906162508383112621ac22d8a1f03090fbe033804f012e13b42ad8515001e28dc0cb821105a10b5e240847b117a101c1f642ab894612940c384690242003c250887b1102223450f888306ca222c25882d7029a019c027809709e2153c2ab84ef0aaa1534275855f0a8613a42ae84d5001e12c41d0844b065e0cb415542d78e9210e43a641878242061c16b809d0066074c128821100ce013c190831f10b622ec0a78a27012e1edc43742d791020c7c04e41878242061c0a6814b05ba224c113c3711001061e09083ef07ea019c02781871126214c121886b030612bc2268459107228d20c3c121086e003c033804f0942025c275855f0a02061c11486cd0da604a400682270d960f1416b422787fe12bc42d418780ce013c09083ef012e13b42ad851507ea089c437818700b20ffc15a82bd056609ac436422783a2090c22b83e5044d0fd60078067009e029c0598321063e)) (q (ReplayFast.packedGroup 6 0x164200405580aa13421d9c3050a410e960078a1080c3013c030405f809e017a092c0670249065e029819680fb019403e412780ce049a094c06702510aa602a82a880f3019403c42a780aa0a9a157c055055d0676029819c8337014c0cd411180a20442167c06b059d01ee032807a87430cb417541a980d206a21cec55b0a190e662ae853a8677157419d43958a6615621c9c5330aa10e46299854a871f153c2ab438d8a9e143a1afc55f06bd0e0e2af850a8027133c0094381899a004a1afc4c700250cee2618012866b014c51f42d980e60b62048c06d01210236036808c841f124c10742db80e60b6a16fc07305bd06c603881b0835701c40d541ad80e206b20d7c071035d0c8e250838e85c312841c842dd89420e4a16bc4a107190ace02c82b2822f015c08b408b80da022a047c06d011d0b4e24783e285a312441af412f80de04ba096c06f025904ce0378132855712841ca4283801e132a133c00f0f4d094600787a28487003c3cf4241801e1e6a118c00f0f2d08ae0078788844f003c3c241f5801e1dfa0f2c00f0ef5069e21784ac834b015c0ac8116830f0564069c05701a50226062806d011602240ba818702e5068e21981c680ff069428f85230abe153c29384e503be01e4129807e83332a4c28f4187897e282a0c2c43305ed05f61dd84ac826b05741dc8174824714cc2a3410f8aba13fa019c033001e043c3cf412180ca02ec0dd803f00f1043e007879300d6055c52d813f026e29b451c800f0f1e1dfc2f287770ef601440a8803d024201e4270855f09d6043c3d14121801e06cc0db85cd0f1500ce019810d801e1e02019c03301c7003c3c94033801e1e7c033814d021a00cc25184a508d2048c09a830f0242038c00787a308b605f4062815d0cb905f600787a3094a1ddc17d82e70d8608ec3934123829a019c1298135061e0484071c00f0f122a043d18053012f025c22d839c8067003c3cf8033021a003c09a812101c61e9c187814d090a11ec1c284b1044e086c0ac8067001e048c062817302f204dc0a283ad0ef60e840658551024e14cc28341238942170c09185e5013e025c0bc84ef075a15542a683a081c7043409a800f0f16284419d87a680670434071822106da00ca09ac00f0f5504c60298198824701c425281cd03590436091810d03a229da091c4a5021a01c40e881ad036207340628023029a019c0c380b506420c7c55b812103a201c40d681b3001e1e245088a8105560f9c51a4121801e1e3a086c00f021a1e7a08fc4ef012d043e18184c8821b0534033800f0f121e8c3c5878f00a6030c18182290306025c275855f0a3e068c0da87848067003c25087890efe1eac50887a7042a00ca071c47b0902101c00784a10f121eac3cd8a1107321e9a04ec59f00f900ce25886a0801f003c56e8a57001f003c019804f0942027440f887b03ea01bc51c8135024600b406380d5021a225450f82e105be224c059830106360c6417181a70706226c034815301c6025a086c09d10a601ac007809d03ea207c250806f006604d406a87e10232296c09b812315c2131426b855f09c2226453687c305ce01ea071c04f09d213b42ae855b0a9213e40718267101d038e15d845b066d027604e800f01c6048418c840c81c7128404e8a1f00e60b1c007803301c60614411885b017e28e409a80d50701038e04e84a1143e01cc019847b0906038c51c8135005a0b8418c837281c7038c163800f009e20b440e881905a60c4c05f810d083609b441082b9050a13440048198821b003c18c82d11051038e2508a1f001e00cc027831b1456106c016826d1442208440e8823150600ec15c80bf00c213542ae84e9012e0c14414409d813a043c007811f1472038c0a8812106ca2022071c10f013a047c250806f006604d406a812314721114087809d023e0434071830f0c39038e2e6806b094201bc019813501aa031c0918a39009e025c27484ed0aba156c26a84f905ae04c4071867d0ff209443ec40e380d6013c04b84ed0ab61454274855d0a4a06cc00780e303c610e4164819b02fe08543fb4131809e1ffc3ef832310a10436250806f006604d406a80c7147204341f6411f801e20b41d2881d104a208c40c806b061e047c0a8812106e21fca08fc0bf00e2003c071804f012e13b42ad851506da1fcc10a82cd032e10e40be8282813b043c007811f02620484206809d05b904c6087811f094201bc019813501aa031c0158a39024604c451e810f066a047a098c0b3036208aa08fc2a108f612042038597001e128c252882d103a209440c83f1023e11a441481e508b609043b4411f87e201ac007881d017e013c164817f102d043e098840d02620ecc118806f147200cc09184a1026a03541fa81d1018e013c121884f0ff21f6442e80690232043c27a84fb0aba155426a84ef023e025a121c131094200cc1d9823100de28e40918135004203540168243089a2acc1c042438262128401983b3046201bc51c8123026a03541fa81d1018e013c1f28243155601a40c18519095e153c26d84fd023e202c10a8110823f0c0c08f43f588ae0ffc42d840d0703202422087e684871f6c22087fa8463003c412882310320d9400788230486206c0c180e3083e01ac40e80bf009e1284090882b08860b2404b84af046213b4226855b08b2145451a8a3f0342) (q (ReplayFast.packedGroup 6 0x9400a842f0862023416d891311be24ec0dc82e700f90f760558023035610c421681c30b7e019446f43b786ba163a1b3c52d0b6209f42dd43618b8601644a383610b8601642c68947076e0c3c3cc8241056a008400a837506ce04142de84ad041a163c246893907ba09fc2e445c38b1a170c15c82bd00b20ee44ff45c3861e16341dc800f056a009400a85dd05760eec4fc835d0536170c14b45dd80b2009400a89f706ba0a6c14b83bb0b8710bc06845b3804a005414d81a7052d0fae2e189d0861f0c3c15a8059004a00541f5899b0b2a17742f285b305320cac2f045e58bba0fac02c899b0b2a1f940f280a9013605d40bc897d131204dc129825f07ce12b417a895c8bc3104c2e245dd87d601641dc899c8b1b0c3c2e343f3868a0b421f5c3eb061e0fcc15d80a90136015c4bc898502f2096c1108993042a16321f9c2b507d60ae415d83f28b37009400a854788160a6a1f9c9a106ea166c0f289970b1e0edc25643eb861e23ec3bc81e5056a171c1ba83b711f216542c784ac861f0eb418740d1804200542a38104819f01342ce82c906be0fcc1f580cf01a211d22e1c0a90136165c0ba814513ce094c09b83e712e513e627c8596861f0c3c1d7459b804a0054248848f05361f8a198c03514f10c3e2e182bd061e0c941948331065e0ad42ee859b0152026c02c8057004a00540ba8179027e097c12d842906fa124425685cd053226dc4ec85b793d6007c4e34429891e12b421784290b6d17762b985c3057a0c3c19782b50b3602a404d805900ae05e412f85e10232201c4db837d06b217722f0c30f0152026c0bc825f065e0ad42cd80590b2a26743f2836106fa17762ee85df87c212b22eec4910b3602a404d8025002a05e412f82d10bab12b414c85cd88561782280c3450a01172e1c583aa8b870164187891d00ae241c19283310152026c0ba817904b624c40a88215003e24340a0813f11c223d403280c903c11706219808705fd0c3e197830f0bc116fe20c83e5122616d60bf82c88b530fc42e8430f861e12f42cbc0a9013605e2187c2b705760c9419480ad015216a449f85ad07561e5449f859b068e0c3c16e84ad0a8b02b40128596861f0dfc3ca891b071624ec13482cf0a8a2aec1878343128116b615a837c8b570cfc1a945a9804a005415a85a908260a6a2d4c2b50b321244256859b815a02a425083ab04cd16062c08587031a17222ccc025002a10ac1f082988b2f10ac16d45918b221632122c011000609122b8c2bd136d15ae2b78571065210ac2b5459580b2165415d82bd1329165602c88f5056e23ca2c8c32f0b21163e012801507c20a6a2c5c4310959161607683568ae315bc19785708aef28c434e45758a52078a1fac3f50339159e2ba856680ab0154098456d82fe04c22b4c31f05650b66178826d05b1111e1c2812887db052c1f6439580a2054c11c411182a204420edc3f100d610740c182c902622b1c28d81db072a111a2b3c5670ada03bc2b445758b0a15d407685768b0b03a407385848af70d1424f848c8abf09fc2aec3c107ad024e04981d3089d156e1df83d68ab307ec07a820e839310cc04381c88aaf07cc222c23f03150be6195845c802f01cc0368029002e111414d82f8888b01cc03684448aab0a041eb455381ce081a2a6c1eb040d0e262d28553071215ec08e854d0b810e262ca81f300da01bc111858b0712051a2a9c5530b0601b4038806f0aaa17640d0896d037627122aac06d00e201bc4b589c1036e270a2a9c06d00e207121fcc3f9091915460d084228a9f0f041ec454d80e601bc2a5c34b05b9151e24984ac8a8701b403781468a830cfc1aa418b834208b20c4c1890316123229ec06904710cee029817f0675128e13584a2861f0c3c13483f1055d14ee27783e88a7301ac18683988a6f0554564453582fe063a299c2ef095914c63b9865f0a461c12297c3c107b514b629685ab04fe16d2296c28104f616b2291c1d904a9148606289608a3f01c40e780b48a3b01445294519830206e42c7419983be06642c7450f862e143a28ac161039e091a288c1a10876277a083c3bf07b1035606a812c8207041c00c81028a1f09cc159429f894212b214ac295003a0a7a286c04705e209b414b450b83d60812284c34705a1140614782d089ff127c1b944bb897612b227ec28f05a513ee0e7824c834f123c0d344f9897a12b227ac3cd079600c2278c34705ad13be1a5832289db03ec10744eb81de04f2274c491095913961e0842689c3014c29f8abb149e2b24004813089a301b451742a9818202e405f896e848b0aa41228060899f133c48181551215133e0a881531269133621982fc8997028404f84528993037409644c786960e9c16b44c589aa0182261c03900c110162028307062227ea202ca03060a27f2201c403080a1232257c5a7054d128e16082b282cb015c0b280b4883f060c034805315921bec20f412584520534092444186421102225c2e900f5111621782fa84bb0974256444383e608ba220c1d308a9107e0cb8211048d01fe05f8069036e00d403f40d382ca034a206c26b05820a6a200c253048d09c6135829a84df09c4137848c87cf02ec01f81bb07cd0bae13e832b05d50fd628b8a1902210226022814501110fb6066811087cf019454b409d80ca0272164c05305910b3602982cc87c7) (ReplayFast.packedGroup 6 0x6ec092813701ce04d429a89bf073a0c1c29b4125837605fc1f3807904a6138c1ce86fb0a6a065c10182110449008e02b8059056a090413389bd0136013400a80cf0282008c4d285050a06019c0a6852b023e0c9c18181e3137606cc178808c819f02a404d801502e605d404582f5141d008e02b8059048202b4055804d004604dc0a089a500ce05340928127135a0dfc16c81ab137606cc0e18303146e094c06741e580ae01644d58241134e05fc13380a90136009400a825b03ca05cc1088137032e144c56c807912ce033c1f0824785ea0a6203cc1bb00f1079605580a904b6091a0cac09d001e06540edc1190ae506e60ec8258832b016402b8571137903461118566819f05f42cb409d801e016402b89070192033c4a2859700b2015c483825b1262054448e8929042a027406180d103c2007c032890d02822382068c0590f3209041928303064e250c2e285450329033e02c8057120e0ee44a38153128a0c1c1dd80c9013a05bc48e8375019e243403389290186007c0f08a6f1261033e02c8945026e1e6412082b5009a050447084ad00ca00f405e858f1272167c225409d80b2247402b89070152026c010813502e6251c12d8929126225140618307003e04b44864089890e0b4203fc3f306f9003e068839700ae003c06781e5015201fc04d817904b6133c0ba8145026e094c0448311032602740dbc8e5056e237a0c9c927056e24b204ec065009a02ec1878a368113016449488e107ce245203fc00f019e034405580a900b2015c026802300fe064c0dc82411272241c47a8153128a022418388e1008202f41748929013a06cc0db81ab124906e60c982b50152015c0ed826311e624140a9817d127a022446f80bd037200fc489426384c60adc0ed8311032602b405580a9009a0794154815302fa0224472892d05e6169c15783e507e2252c232845485e7019405d84f28553015c48282b712110a8e15a836683cb165447c41db872e016402b86828327008400a8493092204143bc407f801e033c02c891d00b7246c15b8920801f016402d8193057a277403f8193057a016c00780cf01a20e5c15a805900ae266c26f81db06fa0d6c296837305a6126c27c841883b7003c0be4195897613e203fc193057a016c02c807f02fe274a03fc193057a016c02c89d313d2064c15e805700b6016415a89bd007603441cb80ad004a02fc03f819507ca04c42898a4f15b215941ca830d080a0b6c17182f312ea01f60dd807c80ff02ac054809b00b20054011842b085a11942a2807e832b02b405580a901360164012801500461064217843105b6114403fc1ab011a27ec50089e300fe25d20c9c05b001e033c068805900ae265445089b713b2054c4fa80c1060e064c1dd84ad03b606540cb8211042a28ec4f541db80b227640bf89ce832b016402686fb149e2b2429e806513c225c40e18a2c80ff107403f419380b227d418380c100b2276402b89b70152026c0bc817504b604fc2db405b85760ae4067899705760ae406783eb05760ae406789db004200541ba810113a205fc06882bb0572033c02b89b902a6276c188813f028a272415489e700ce016c15182c8819f005415a8025019e0a6414b835d06b2064c0688397015a02ac02c805706e6126c209845503b623e447788fd032a116c2e741db8622015c15d8979130a26044c689a302a605fc05f83f10ac60b220cac8ed07e223f2067c0d1072e016402b8683056a033c1ae81da819f079406881930622015c47c8979130a054c199896105e2267c134898d00d6016e05f804d00022b2402d8abb019e0abc006819503c10cce171898d017200d44c2804d054a26020f2c0d103260c4415a82bb03ca0a3c19983ad06f90cce1cf88eb00ae23a40a982e3009a0ccc1c880c311dd0e46269833886670ccc1c8439f80ca01ac46882f111ed0e46476817f00ae23a40a9804d09e60e4c1d182c908b202b405583e5087a115447e41e583260aec068805711d2054c4768311056a009400a829b0722079422c833308320f9427088eb055e05fc00582c883cb0794133839f0b320dd427c439f86ea17121c8c025002a0ad414d81e50152026c1d6832f0b9a05e412f84e883270ad413380d10152026c02c8025002a090428e899b03260eb4197832902f2097c21485d48327016447a805712ee054c18380c113060ad40268025002a0e7c2d88ac909e60e7437d839103260a64171833908b210641f2813102fe25f20c9c3d512fa00e40bf8193032e080c1088215044a096c4c8439f86fe016447a805712ee054c18380c1009a16ec2798393073d16fe0bf81968b77026c02c801500ca01ac033895d133225ec0a082f1011516c6056805900ca01ac4ae82d9133116360d08a088a5b016402b848708fa0dca28ec35d04ee0d5c2de41db83b60eec1be4001817e0e6428e84d50002017a293c0ad0156009420d8a570065137e45a82bd11410f760c182c8876f063410543618706149a152c17f0376027403e82a509c61bec098430f8156008c0d981ab061e23540da88d8861f06dc0dd890e84cf009400a8491091e0a6a0edc35d03b503462e1858d061e0ad41b083dd04ce252415b893f06ba0edc1dd80d087bb0ee42c641db876e03420dcc305009a0f7449180690732137c0dc85bf08ca15144a0893b03b6249a0dcc0ad0136))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9a2cec30b04d20a9a097c0d7025d131605f8060845f07b4117433b80720cec262459b8a0a16660cf81c6811310c404482d2899b021c26644fd885e13f203ec0bb00f9049605c81248aef014c2bb4597867e03a41aa42fd815e02c4229407380da01cc17e45958a1e0bda17ac09f05e9092e0ab824a8ad715ac38244ef834205aa0dec1a103790e9e1d384ee8b230a3c17f4255836a09522c7c23d047618ba2bdca7d00650d3e1cb84ee825704ac1a741c38082070a0afc15f01ae045a2b9c2df079609b41694571839e06c22b1c5630c59106e20d80328adf074c22b454f8a9e197a2b5c6eb046e1ad22b3c23b04ad14ee23082dc87170e2c15644ff89fe14ea2b2c26b0a8d158e33381a10cf5153e3b881a10dd5151e0fc81fb006115160fe81ff006111b623680328003014c000415d82ba115229dc6bb047e1a5227fc23d04761a3208ac11509fd14de11d822c8a6b02840588178869f0d3c19144d38502134a299c65b031a19fa297c23d0a45134e13f870687b70f14211435989a60d621e7c49b091a02361e7808c850f0a1c1684205831a082c10280e108e60f6c168452d865a0ed21edc27707b5149e21d85048a3b06341ecc20508e60f62282c3c1084513e6137829889c710d425644d386320ab2267c047028d12ee076820688bf076421d845e88c30c6416d42e785ce118224ec497096911ae20984c0879b0f3416940a3878a10e421140998132028c0bc446586560bb21acca1f055a0d641b94455828e03140bc4451865a1172227c43b08b9113621d842108d612d2225c1d908bd111e13682de88530e6c25b43e7831a0f9a202c649073e1a921e8c49d07a212321f5c54d0d490f9e10483db04ee038416843d58ce21ccc32183ab0e5d0eee0578172875706342a7439f831a142a1cec3c5087e10821c8c3c10aa90e2e18d846886cf0ca41da427384e60c5c16d435b89220a7a1acc0b1022d0d5e08d816a866700b400e8104864f125c11e84b4864b126c203430f81de03aa17ac0af02f10bce077854c85df11cc10342d98c4e03bc39a42cf887a288a166c0ef040d0aa6077820a854b20c437142a381de0d5a007c00f0b5d0a5e19783b48327105c0c94267863614ea131c27d0ab50966029853680fb00fc03e424f829e111a123c4910af5091601c8534838702f42254079860601e201ec163007904be0b1812e82c3019c250806b104a287c411806910362064515882d090211ec0e14133894204cc0168a5901620fa40b0803284830ab416d834704da0b420f2c3f100a9076e033806902d5070e1f884070ba507060c681c0836f02fc02a4193863607442284055848a0152068c3210193059c1d540ad850214ba055c347064502760b180d4811b0f44018407984ca0b94167405d87fe15a202dc189036101360ac80c5154500f618c85ca804b1134059844e80470e0c289401587e204c2007c057001e07d401182b50152026c0128015009a016c3be82630b2e05d401e8253026e240447f84ad07ce0f8412388d280b7015c0fa82b5004a005415c805b00ba00f414c82630bbd017615a82b900ba016c02b81f5007a0bd414b405d8576015c054809b12d2165c0ba89a904a604dc1f389b080b7015c1338802809b003c01182b5007a017402b800f056a07d4011803d04ce05f201ec05705520ae415d89b8801f003c0ed800f03ca090402c80570772065401181e5001e09041dc803d127e0adc4a4403d801e008c0f2825904820eec02d80c906ea149c054809b009a054c18884ad013a064c24f808d036e019401e80bb0b3a078456c821500f203440b94079817602ac054813702de01e41278910813b02b401181e500b6003c12083b90a5a016404e84070b5102b605680ab08ca114a046c2b5013600540468431038610b41518419127a248c48983e5018601a42da425984820ee42968527056a02b4055805902fa10ac21784190936114c203424181c20ad403f41e584b2079415a800f054a04642cd837504810a9615a852704b207940128015054a0dd42a342a584ce2464054809b004a0054131859702ea12b4129813707c224b41f3829905ea239212cc527056a099c12c8263095a16641f0841884b30dd41dd82b50b6509061da856e83cb008c18282bb056a07941208267004a0054293859704c609642ef829884b3096c2938267095a166417a82ef085e235c46d88dd11c610640618151042a01ac1f282cc8483079401182bb056a0eec1dc8241060a099c12c859905ea0bbc1f0841911ae239c46a88db11c60f940a9817f018601ac16442598a4e12b2120c3bb056a009400a82990a4e099c2ef41e58046003c01e81e504820dd405e830505760ad413380a90136013401280150a4e165c0ba8263026e12b42cc856b07c20a64171807b09c62aec20c83e504420abc2c882690216247c49582a5122d090615a825904820094056841b04ce0a5e256826384be165a12cc0ad004a0bbc16d424186ea079603a82b504ce009400a829703ca16b401280ad08360eec29941e5856a163c012801505f60a5a097c38b025d065623c847706e5033e1088514813b252c15b894080bb0dd42c74023856a0654133800f013a00dc02c824100ae15cc08c805d137a26bc4d381e5136a09644b380cf0046050406589a484b3015c02c8119135600dc04d804d00ca) (ReplayFast.packedGroup 6 0x255c46881b707ca035c4a68051003e175c00a821702920c8405a859d007a257a015c961018225744a985d703c9007e4a980c112ba035c4a685d7003e25941f8819d12b2255c0e78960803f254c06b894d018e074c0e8895912aa054410a83508017254c2eb800a802b00ac03485ae8017035c4a6815301822574015800b07e2259400a80690b9a255200ac0d7129a054c00a894f01ba031c0f08211042a256412d820f0449002e270800b055d00560138957025200840a480bf002a02d4060895d003e0c14290401f803e25644ab8129029208d406d401f803e255a00ac01512ca035c4a6814b00ce03044ae805106020c6c279895f12c2169c1348621054d036e4ab80bf01b5007e09480bf12a6035c4a6801f01822574010802702920c041828644825302fc00a896512a6035c4a680c112ba074c4ac821501b6037e1828960802b175c060895d0626254c1f880d7129a052c0338051047213cc52785a70029036e06b894d00ce052c06381e08183030410880d7129a254c10a858e8183035c4a680c701b60c0418e831712c6257c4b0815300d603040f040db92c218a4060802d05860acc1f280d7129a031c0a9830703c2078c4a94003898a000c0cb40d9842a065a06bc0c7005a035c4a7806701be056406c896503a607444ab895912aa254c05f822900a6036c4ae837112c6099c4af824f061a297206dc0df01b225944a980db03a225544ab81d312b20cd410880d7129e08a405f8951038a06d42b5819881b7037c06c896512a6014c06b894f03a625640e889550452255c05f81590166019c063802d0a261bec5338129159103664ab8953017e0da44b1831511a2056402980d7129e019c5648abb0472293c06c895d07e20056185801481b3056406b894f00ce037c05980db01b200b43d787ad050a0ad41f14285850a167c1f2803b0c75056606b814f929e053c08f40df8c6a037c4b28027004205240ac80b50556254a185c011055d0aae05b852103cb18840f288d081bf056406f895901b603643d787ad07f215ba0acc15912aa035c4a780db0616257418e8317063e258c155895f12ca0e1420e8746861725844a985d702b22554180805301ae253c033830b12ca0c8418d896312be053c31083ee8617060c18080d7129e00541f8851b07ba169c0a7830b12c609a418c895e86170ecc468411f86d2258a06fc0d7129e031c01580df023e140c1858321063619344b1430b823e140c06f85d701ae253c4a980db01b200ac3d787ad0c9e0f94201895d0b5e0534063802d04520f74094c12906160dfc1f4895e8c9f115c06f464d92be093c11485ae823f175c06b894f029a254c0298067023e18dc4b1864d060a0dc44ae464d81ae253c0a6806712a6014c2eb811f004e00840a483010c8b148405a4637860e258206fc0df0baf03044b045af8362255206fc96501ae253c0a6895300a6019c06f8ac915760db44ae83f10b5e0aba06fc0d901ae0c54189896301be25720acc02b03610526468814912c205644ae80b1057a256c25183ff0bae25920a4c96102920c1c4b1815902b70d944ae414992c203040ad89530292055c468894f00ce0a12060c0c111a1056e46883e502b225740a480b10c6e0acc287826b12be256c035815a8c77128c4ad463782b20b0c4ae415b8076167a0acc15912c20c144a9815702b623444a789590182007a317c2150b7d05660ac894c817f02fc46845d78c5e05640ab815b129a253c4ac89530bae007a31ac36d12b9175e05f895687eb259418480c307ca0db44a68953033b0544028821503c62b240f086fb001a06720f1c00700120fd20e7c45b0186073c4a9895512a2175c50d81e28c63067452283ec8c5f0c4c18a895d0c530d944b1457d8afa0182200c117129909e60da840104f1066e2be819a8c3f18844ab80c30072018426a8a630c3e259418d859d12bd189606080608c430aec46841e3836a078a1eec06907b904be06182bb03c900f63108959029a05444a7894d025e05b401e4621863215ba30fc95701860aec0f289528b9f069406b894f029a163e51d895887fb0ee41b943f987fa0fe2160c2c100b90dae1a285ce86c70dac1b1848c8ad7163c31a82370c7513fe27f856a8bc31bc430980ef0cd5139e023848f092209b42f0433789ce0cda138c04704e1187607d854280e710bc14780728c2b10c40e6460f86ba0a6a2dbc26906160aba1c4c22107110bee28782fa87530b742db82d685ab0b541d482d683e310c414982d281cb07c407282068c0b180419685fa8bdf17bc33845d58922124c33f85d50e6917ce15d883c8bdf0a0433745e5818202fc44245e185e20a72138c48f092209c22efc5ed031a180a2eec61501da18322eac0ed0c11174e30280ed0cf1025e06180968b9f0dcc1bb85688a53125c11f84b487871664504409d85ba027416b4361808a02420f7c1ef040d060605f8181007206d40ef8361031d09e6294869c832306ec00880050a262b641c1807d03220f0c13c83d683cb0c4c0f245cd83a206c22e5c491141d171601580fe8b87033409345298a52077a2ddc0770bd504b609685b3803216ca2dbc163025906660c081b5033116ce01682988b6300bc016820104dd002e00585af80220b22230c26d08c116b625481c68b5310b40e34575817e15d4030438184ca010c1c0459f809e)) (q (ReplayFast.packedGroup 6 0x1ac1c041e38656118a06ac49b091209340f1406789160834033409d813a0b6c05880d504cd04b6024829c8047008c0984083816204b2004c493001213e2025c08300950936158840680cf0a1c0fc824d00ce078a12ac39704a908ce08e8232842b124410a42758206000a139c431141d09a61a2837284cf02ac18c809c825b142409680aa813b0d1c04e424d81fa093212ac2c709e1093607a8030847303cc0184237869a079a114c2290d2e1c5c35f82370e1608d611f83f7072e08d422142378d7e08fc24b837508521c3211ac11b015508a611487170d2e1afc11f8497158a046c1a784b6845f10ec2cd42298e2e1c2438786970d7e1c2c24b81f3067e11d41e08712835f06240d7421790621afa10ac34503cd05ce05080b102e508261258146811b16c414c400f801e02320f3c00f079d079600784f483c7003c2a341e1801e15120e9c00f09a102d600780b48063003c01841d18926282a04dc70909a61c3a007c00f013607442c382210b2607842e481d30b0210442e883bf03c60ddc2de85550b721704179857883c7172420885d104ee156a0f0c415001d074e0e8809b0442164c285858683a3088c04d41cf885613a20e0c1c1041d065e07d81c109d902a653484d50989026e00781970152026c1d681788383122c16841b7886213a20d4c2c7098d067611b8255141106660438062832f0de42e341938092133a0c8c0770005063e14082ec80cb046403240d9831a20c205cc0d9017100861978020830701f454a865282cb047456240e982ca177407480e70ce105962fe85e901de17b202ac0550c11056e0f684ba82b303ac2a6868a82a308ec1174095897a0252045c1450115053e0fe83d0829309ac13a82d08273011c13682f1053104be13984f0825310b4274412184fe0d4c23883d6823f10cc2744111879213f2085c48f0b15037e2168a0e81bb046c1d340db8862071a06cc0d90ece10fc3b640d9887610f43b240b98ed61dcc21c877080cb019402780b9066100fe0bf8053037600fc032851303222b641c1835f024203940c740d7887a1172067c0490c1d031e11f8638818b10fc1ed405980b2159205fc04906660a6a05bc09f0775025e0d080a2812b10b41ad408b818a01be022808a80d310b40e6406785220b42031c4330399015e016801d01fd015631380e70cfd00f60f6818d09de06840e081390411008621c845c80232b74126400d88620b4a005c277058e1332004c0fd041d001e18381550731001617884468007008400180df12ba148418386288007254c002825b11a205244a8817f004202dc04f8005001613545348197042200244ab827912aa000c4a680070a2a15dc0a5894e801325440bf800b09aa29a40cb8005004202dc468804f00aa0e6412d8008801725440bf88d100720014001894d004202dc0508521018200f44ad895d00de128c1f282c9154e078a004c06900ce00244aa894f019e065a003c003129a008405b88d100d2019c04a8955129e033c3324005804202dc468804f000625344ac8151000a2b2437d8a9112a6085406c800d022100164a88007000625344ac8953042a16fc28b8a190221000e31a800309aa298c002895314d2002c4b08305054e00440cb82110349001646882bb12c1000e0058149022e255c4a98211023e234401083110a42188401e8003000a12bc28d402180ae00844ae8063004218d202bc96100ae00844ae805912ae254c46880bf0016052404b8955018e256c01d82bd0182167c26a806b001229a44af8197062e084428f8959042a1002063c09712aa01c44b080570042257402c895711a202fc027814904d6031c564806b12be0c5c28f80b512b207441fa802112ba01ac4af83170945031e04b895500e22584010895d00b2255c0a480c701ae0acc28f80b512b207441fa40d791a2013c4ab80bf0042257418b895f063a258c29c852512c20c7c4b2845b03ce094c04b89550292035c27d895881af255c05f88d1009e015c010895d062e257c03584f307260c744b185390a4a258418f896508b6079c12984b107460eb429a409792c2015c010895d12ae254c46880bf009e0524034818307ba14f456483e50bb60e3c26c80c112b609ac063850f0ad20acc4af89650166107422d809703521124129823b083e2562063c8d112c21364060895b00420afc4ae40c180760af4312406f86da018e1b2894d02a6258a02bc0570c6e258a02bc02102b50156108800b0292042c200402192c20a844ab895311a202fc0a4812f00420aec182896500aa0f94031895500e2074405a8057129a01bc1c3806b0ac2064c4af406f82a2031c4ac406392a623444ab8305017e0aec02a83e5025e2594150802100c625640e980c1018e25340b2806f029d031e3d787ad02a6258c220846706850306034830511a20aec4ab80bf070d018e4a9818300d20c1446882bb12ae02fc0278217060a234415d895712a6018c0cb851b14d213542628005095d018e0a8894d0422173a01ec2bb0c4900ae1c684da804f00e42be402192ba254430f88d0803f09ac160401584d20aba005c0c112ba037c01080270292002c4b1801f0056259419080b50a42007c00a85d712a603044ae80d7129a014431088d112ae085c01e853f0b4e293c26e80030216018a01ec0c112ba254c3108027004200ac4b2800b12c6) (q (ReplayFast.packedGroup 6 0x9ca08bc087022e072208fc30505d20adc05e404d808a05140268223143902f605e833700f5002e1e0800a816706b4059841a822f051c0cf8356820308ec08b40058862120c23d8481090a12842058413004a05f40eb8033000a0732037c10100de1bf436e823b0ed5040603782570df901be36e81010ece104c037410188b20402037c1010eca01bc39884170eb6157c388406f80de04060c086ab02021daa037c181032612f4216809500de0e2c08f81970ea5047e2488a0f0066072c2b781d680df064c25e81810d56047c3b5823f0ede01bc52a80e2832f060435581930ed608fc24b809508521d020c9c65103021aac3b286dd03e6062c11f876a830306040c980eb0db9064e3b581930ea6065c5718740832f064c0cb8721043a174c398875306ee0d9c388419781c208742e987310a1209dc14782dd0eb5064e10e85d306ea1cc20c8c2ef08450606004867882fb123c16984a5091905e6004867a82db006c2e240c7818e18ca02fc27900bd05a63888717087e1c4a08bc43b089a12e41c2815081fb0d5c2a540f9831a002433140f78bd606842fa401980320a6a07ac5df0bd503c63028608811f17ac2fd810301d2023c0c885e881ab1dc42a783db0ed502d61ef80b481a710ec17c400b8aba002c21040b181f2064c16840af85221d5c0f28714813b0cbc06b406f815e02c422b405780de0732025c34706f6015c025809c819f10f417c40b5890e074c16840a7803203e410440a584be096c01981b6813b142402bc057013901be0e3806f013e06c204dc5ff059617ea004c21f0011020e02382d080e3011c0e6404b810616cc1d4402b84f6026a014c2af0e49008e32b855d0c95005e1bb841880130024209822309fe095c00482230d2a1aec0f98023002e16a2011c2230df218f435d870500121bfc1e081a1084610fc20786fc8013008c11180090e061dcc35980b9064d00261118009004600ac2188029044613fc025402b89fe00ac0524063833e028a02cc19f07b5012e011802b859e0b0a011c40b0011005e0cf822c8013088c00b80b909fe00243b38a230ee5002600b82230172092427f80250012008c4e681b3056a080c02589e513ae24dc0ee803900560182025c22304061bfc37c850513ca060449b40298dd61c141e186b4804713fc29884ff00c6008c167865b0e061acc373819d020d008e37e87670d5614bc32840178822002620c8009002e00a4011819906ea0a52014c0230012005c1118029041e0dd423f8485091609242498295035e07ec244847f0916150c0258059080e0bf408b83fc8097150c0c9804702be08240b4816d05aa02d40ea83ff07f900a6249820d01f603dc0788049005209b42bd82368047005c111804b0366065c1f282030332092411484ff04f624bc4e589d5048a05fc011404b802e002403882230926083c24284ff045209242a1828707fe029c02580d4814f10d40be40718446083424980f480c7192c03186f90d5208f43b040638ebe148c37c4017802e0dd4004401784460024067820f091208a400b8325086e018c1d382fd0991018e27f8063014e01c2031c6030e5e1cec2cb861a802f088c067820f03f607e40f4822909fe0ffc1b682b1002e0a54206804700c6034a00bc22909fe092416482db00ce034c00b827b125e04644d940178866005c17f80850061034e1598121057d029e05380d2819f00241118375041a124c06780f5849208a427f80e303c5029e25a8121092e1a6a038c60b093a17c2033c6070c1210ec30540098832088c004837d0982092403382ed03a1019e0388067041e0d141248493041a03d407e807109fe038c0f3400986fa088c2ac80a7001203ec0cb861d09da11fc244817900b204bc040820882f3101c0b2c4cb05fa05e2004c223049208a427f8559068a00240e0827701060592004c49b01c6124c106800903c70a7414340a78446029c27684850926130427140a7898210d41ad8229050a078c2ae827d05bd029632f87710dd61c142c686b480e30294053807082cb0ea4142855d02c9078e38f875f0c96078c37c4083888e1184041824085bf0b7c362407188a601c2176c4ff01c501c603882490bb2160c2d285e70bc613fc28842df8dde1a64320858d0e450b762ae876485b7264c47882bd131d0b2649b89ef057a27ca160c73508761cda13dc2c104f61cba161c0b90ed61bf419386aa857f1b5c354875d03e60afa13dc27b04fe1c7a160c27d04fe1c6215fc6d70316192a159c2b30c850a46502829085671ccc0c586c881a71d3c39b85970c55032606981cb01920dca157c2810e6905960b2876085570b0c1b9405b80b607120b2c61b0e761b5c0b286a8850b0a14357400f8936003c203412f86ca04ba153c359005a0b7a14ec3fb06c50a1e14e828705720af44f8429d93da24bc15d89ea853700b414d42918e2a1c1c196870c850f24c415b8932850b1dc431186e302ca1d1a015c02b04890126024829a82eb027c057817484f300dc01a8002807f05fc01f813084cf10bc27441e586521c920e5c0b314e9040605c8528819f0124067802d020102ae1a380ab04da0b72036c07100da072a006c1e5001902ae1a3853b015508e628084fd03a703e407981e480ef01dc23240b7816e074a044c431001a02241e683cb01f208e2126c349050d049601a812480d7) (ReplayFast.packedGroup 6 0x19b4041863f01121c4c045c09700a10226044863e81071c4c02c871500c6088411440638816036c031806e80b3020c02c863e81070024041866c81130364387408388261c3c0c6821680b31c4c216840f038e01bc0b4805880ef02ec0dd81de80db06b433a40678dae06343334053885e1642023c04700a5001e023800680b7011c19d404b808e16d2000c047000100f602383948067011c12c4013808e004a018c2cd0e5500863138623087618aa00dc01b0062182401080f10c0e113c305403181060086018860700b617dc3058021097a00cc301840900de0f1421f815701ee108a019c0090bda00c402d85f7004217d40f6842b097a181c1e08033141a0f9c0cc85ea8067181c00485ed0062016c2fb80210bea07b42f4803d0bd602542ff81c90345008630380090bda019c01086030756157452680a50bd5008630486070036180401883770bf20084088806e8063002401880090bda006c303804b0bea03dc300816b00660b1c08d854b0bfe0e141d8404b8066012c0cc809b01b6067c2fa8033058e002407e85ec8097180c2fe8607072206642fd40338096067c303806d0c12104c019406d8096067c30384e501460144301404b809617f400d85a900da180c0d181c50bf603c403a818e80db036c025c60701ee181c004808901ea109c1e2805080671394301401b801200cc045804b013601b42f5819706ea03a4081808f0302027c0508091055a006c4c5897f035606d44c3406d8066012c04d85ff0bf6022c2f4805b0bee01b403b8603014e10b4304837705d617e2053c5cb026617d408e810c80ef10c40be8573048501b60458009006317b407480308097022c019805b0bee0024250806d0c12104c02580f5012a037c20b80e902060a5401587e2809701b430484130c06002404580330bf6181c056804b0bf901b630584a10c0e016c2fb84bf087601dc085806d0c0501de06e808b0066065c2f585fb0bd200242f684eb027a17f4070834705a20dec13b80770bf1022e02d816f0bed00ce00485ed006606642f580a70116180a053c05b0bee12fc24781a7085e0a7c24085ff09fa0b4c2fe82770b550296163808d84ee0612045c0d90be9022600481cb0bd902160f681d08107104c30185fb081e01bc20b82630bf100ce004803300120dd4074405b80b6182a03fc0e1022d01e6219822e80e3293412a84b280db06a4526405b8ace17d2028c40b00dd01360df82e70849011e004858903b6168a019c5ed006303ac2fa402f86ea05da00bc3eb0ce9003e00281c106ee088c017849b002e003c0a38087068a0b440588005092228ec205813900660232017c017001e051c0438377068a0b4400280ab088e004451d825f014a00cc0948418801f0d741bb8017068a02c401880fb01e600440078145071200bc00283450922126c10a820103120712018c017000a0d141ba835d094211ec01880c900661704153403184620434250813705420db41b28a1f050607d41d2814b0a0e09440918078805f022420c4017827e004400b802d005e0254125402f868a0b4400b826b0516093400e802d06ee004411180050832057c248849b04d2058c510808c802f0ddc1a282d10332005c14c81410c29005e0cc837706ea0204034808a802300140e0400f897a04a2002c377006200bc0028345001e129416881cd002e04e4019801103ae103c17e4017894a073409c825b0065003e0238433005e0d14168800f000a09dc12383bd06ea0f5c00b4047838e01b4018800f068a12440a78047042a00bc1a280830399011e24f81130ae2086a018c00f005e00141a28419085a071c0e6803105a2088409c803308da075a018c49f068a1244123818907a609bc168402f805e10cc1ba842d011500be018849f001e086c0238247005e0dd40028345092212b412e84c1009a06242d6404d881e0f4a017c00f008e00c424f8491005e12b410d85710b59011e018835d06ea0844113823103ea010c028804704c207340a18161021a0fb406684f706be05fc115404789420d14023804d142e00cc0b38a54809b128424f834506e60dac50f81d70065011e0fa84a1093e08441f2804706e6287c0198a4b045604340bf8630808f1284240849f06ca285c01980d1080d00c602681cc800b00141ba810b044211aa00bc70f0ea20d9c38f400f802e003c1bb8375085a01c4034804500fd005e0078047006212240f88016808f10cc04281cc80630ddc0078375091200c4023805b014e04bc11081650649022e05783b50eaa1d6438e875701a61c3202dc00f0062011c1ba8485093e0d14248817500b500c61ba81f703d20d1416880e1015e0ed41038674801f0dd411082f50442022c21680b706ee14d42188453083207f40ff80310562003a045c485011613a205bc37504420262045c375095207fc0fe834504be02640188177039a066404580b70292057408a845483a303a410341cb906217d20e4c19f0465014e029839882e7002433f40b7816e05040b941c1801208920abc00504cd02de0ab80b68297052c2e1411f8082047a054c039015216fa0dbc09700dd06c62b386ec835f293422e82e507ad02de0a080b681f303e431941ad81ce186204dc09b0c0d067633d843f0d01065e2fd85bb0bd1064e31c865f047618f207cc0f90d51002e21d800a830303a413a417d891e)))) (q (q (ReplayFast.packedGroup 6 0x104c33f80630005016e2b1800300c2000c2b1840b00b50196205802c80c300641ed806e80bf0814016405d84fa016202dc5050059013e0f681eb0d19012e02080108093104c01640478aba000a020c4bd085a11a421b8413005a166c001c77100061bfc2b386e2807f14740164003800600fc3aa400380061dc4571800a8007000c39986e30036056c0bc400380061b8c3b88005046a1aba001c0090cf6195c001802d031a0a92001c003007f05bc01f400388261d543b8876d081601bc04e8002807f188c37180090cf607b42a9801a807b196c32b843b0cbd006634080190cfd00e6095800a806f0b84005403585ae002a019c12100b100c633d862d0cce022c33f402d806a1be4019802d0036186c0738030806b1b5c2b38760806700240198009003619dc007872f01da00c2019c6d704421aa433b81ed0c961d84222875c806303ac36b402d801219da013c07f01d5000600084ac804b0004246401f8cf619dc2b184e4803b0a2c14981e0803310ec33d400b803e002c38d80190e76007401382810049009e00c873b0aba1d1a012c00f0e550066209874b0e9e002c003871a80171d3c36880190d3e002c3a5801d0e8e00942ab8646804b021c03440198442009a005c01d00161cec0cc802d05121d3c217828d0e8e10ec32384590da2068400c840b004a024c059887680330164000843b0032283c379823b031611bc25a402d8e9e1d1c21d801d0332191c01683bd0aa21b42016c00b0e7610bc1694019852e1ce2005c74f003a0064005874680570cac02c401584fe0052013c6f30e9e159c368401d803e007400486730c2e1b440f680050061007e00f874b0da2009c209873a804f191c00480d90ce5007e32380090ce6007c39d8747081601bc04b86d0803f063441886d0803b1a7c30b8009010619ca00cc0090ce614743234007882a016406780508007105402c40018002105c001400180020ee4248837c8003001c000877d06da1e643d0800300321e5415b80148033001c000877d0f421e941838027000611642478491058a0df414a8019075a0b8c10c83390f2215243c38155008d001e0008003094e12ac2348459091e124402785e5005600b400a82b505760af400e82950032007c17188b906fa086418383ad1122001c19c402d86da22d400a88c7062217942478491056a0ae445280190432069442f8897042200cc37d85bf108500761b6801c805711dc23c880d0556065402c801f057a200a003c0070a91007645088a505761e52000c4910956000c20b840f0212065428784a708d2007c17b848f0056000c20b84a7095611a4084819500ba0074016801f114a1e5443e88a9060e054c01a800110a900d62488493023204143f140278bca030c3c64015882e0162001c015006a1244249803910be000c3f58103026e051442181250f95000e01a803910be00542f280030922124c01b806109aa136c087852b1086009c054821109320704074825304b604dc03b88970f96084c0a088270196053402d8127078e0d0423a403b8822016201cc00300b2104401a803b08b600542f2804f0006016401c806109aa29a40128865109602a410881c104b62274003862f119a0da4409403b802a000c02c8035007615d401cc2c5007100ee2478493036600f43af8533007500f6249867f091e026c417403b892619fc247875f007a00fc1cf803a807f00dc1db403d891e041c3af401580821e8400a8795007a00fc3bc84910926040c09b8799023e05143ba404180061e8400a8795007a00fc3bc84910926040c02083650f49010609b8307028a1dd41748041017900fe2ea803d8006016401a87a10822116c01287a8802b000c1628058800700d424782b500061e843c3803d0f2a1e0c20c817f07ca04c401f851b0eea169c13884e70f321e741828014807b000c3d082b70f32123c15a841907fe1ea418483e5006a030c3c384910f060db4025877d02a61e941dc837c80070ad401a848f0922124c2f2800310be00f445282b9116a10641f2836d108620342b6803f14d21f2c26a869d0232027c3f5403d80060ad4247841907ca00f445a885f006a210c2b6803f0a361f2c2d384e70b6e22fa01ec48f09220a5442f8035095609c417d87cb10860f9401f4003856a00d42478491057a0aec001885510b20a54138801f05c61ee4417886508b6060a001c035057a0ad424784910832000c04a883b04d609c400f836506da01243da884b108e1fd43eb830902a60192001c3e505760af42f282b50ada144c37d8a69149e2b6426a869d0006137c1ff836d115a0d944018309007a22a2001c48f0922124c14a8019017e0b8c03e80030fca1f1408c84e7100e22c41b48219060622e4019889080071244249848f017e09c4001836d02321ec201ac8850f1a179400d805f09ae2b6426a804f006a1f7408c87fd148221e40038369111100d6247849109260ccc081813701421efc01a81c300f621f4171812c81431244249809e80bf017c261883480bf030443e848f09220ad415d887f04d609c402487dd00be0db408c87fc804f1e8442f88430bca009c2b6409f828a040a04dc18d0ebd02562f9884281230b04399403b8336131201cc03b007220ea047c6eb0dce10ec371408988760f040d740598d7e1c5c02c81b081071534073801a80b31afc02c87150446) (q (ReplayFast.packedGroup 5 0x1cdc2b386c8802b104c00a802c80570c3c31340258bc203aa00ec08b0059005e20a802a80230634032400f872e00da002c3d90059000600480110016000400780090076007400b8377000a006c012805502b1009602c806d07d500061bb8017003a0024008800b0002008e32d80590c910006000800906ee005c00e8011001600fc33a80590cfd00460088001003a005c0168377000a0dd401280590a6619fc41886e6803b00240008031000a007425e804104b6073c022802301c5011611381ce803b0004025802d06ee007402e8076804703e4016807b031a019c11f8680802f008c07080090062002c0028016806300140e04025880a19d2011c001068a0b4413b801f808e00b200bc3b5002d00762078022800300140e0801d068a0b441f0837706ea140420980af04a2097c000401d8826007c1bb801d085e0a3c1ba811109fa01bc23e8595000609a41cb836f058e01f200ec375004a00740bb402f833e0232012c005044600740b680e1004a0d842188056804b18540278030803b03ec070800f000a000c205806f078a013c00e401f800a061a00ec0030c5a199c0ce8550800b088400f8005003a0dd40128045010e00bc0298094805f104c02f4025803e007414983f2803b007c24f8345010e01cc1ba8501005e104c1688099015e007412880b5004901ce03980f3005d025620980ae80fb0e741d8875880e7007c00480ff00fa01cc11c407d803e104c0708375000a002403e80950cea14b433f409581d618e435d81b90dcd021e20a801f8012007a03ec07d0cdd008e04a806e803f008c1ba8005068a007c070862d01d618e202fc3b5010e1922011c005068a0dd4011801f813a017c34083b115c60e5c01a82c7003d0276016867501b21b52011c005068a0b4413b8022813701641da409781b200b2046c08d00dd02562ad802c8127161400d408d800602e41ed40878dee06e43ab4083801219aa003c007005901fe004803a80fb03ac362400b82de01f4004800b044201fc027407d82de05c409a4019803200f40c6807c809f013c103407f80120dd40b780e880fb000c01e81bd011d01ee063865e80f30e5c01a40778cde1474320400b86ea183433880e906aa150409d833d0015016e00c805a80d301a4333407180c200d2034c5670d01002e08d800a80b30cbc02c400b8646002a030c34b001500ee3338681007619fc02085670cd500ee030802d0d0211640348003003200ec03784950ab601e403885ee807701dc01d40798866166a03bc459003201840168003149a0b1c17c855d011a19ba034c0030d020184005802d0876293416580790cdd0036286800c80c3) (ReplayFast.packedGroup 4 0x1b9a008c0330059003e003800f00120112007c015000e0044007800900d1003e001800f002e10ec0094017861e1baa009c0ef0416005c11d85a1059a0a8c07281ef032211cc021842104ca01ac00985030bb6146423784eb049e12ca00bc4b508de0b32007c0030c561844010823b02a2040422684b902360b1c00740118e6e1b242b386f0800f005400f8011000e1cdc39486eb0e0a005c32f800303b200c402680090032007200bc0030722018c01640078012000c01b8011000e159c3624007800e00b4044801e800f007c01b80070022005c33786c50c8207b421885990a6d005e21d801708b900de37886bb001219ac012c15b0035001e01280110dde007c04186bb1062063400340258006117c00f4011801200940088027007500460018009004a007c00a80370342016c01e803f0e0a0044503403f807e0f04032403f804a007c21d8550807b06dc00140378006005401e801f004a197c31e80090c5a04040c98061089a0b1c03c84b88063000c0d0854f0afe18f2012c015003e066431c808f08961aea00fc0150ee6005438185670dcd005600a8413003d005600480150cd61aec0128015007e18f43788031006e1bba01fc015001219ac01f86ba808b19ac3788613061e1aea01fc413012d00de1408048806309dc2e04015802a))) (q (ReplayFast.packedGroup 3 0x6614083a0802b06640024013800a009c003816f001e116400d815b0e5a02442288718800b001c0058005002e000c00a8013001e1164002808b0045005e205800f08b201bc05c80d701a90056009800f01361b52009c4150009004636a832d0d890016002802d031a18e40128642801f003c2098011001e001c020800907a90046007841708260042007c1730dce1cd401586e70026003c0138172801f003c01686e7001219fc2998830801f004c3b98199081601bc007800280271cd4009802d00520024049867e8027000c00980db081600ba009c77300a2003e32d80c503421b9a003c015000e003c0b982d901d6) (q (ReplayFast.packedGroup 2 0x1b2400282a90c21002e00980070daa003c10180670366105400640078016001a009c00504060212006c059002d00160078007000a05bc00986d50b4a1bac00a81990c2a0044040817b075e01841cb803500721054006401580261b24375800702de1b54007802d002a1b1400883af072e00641cd82c700e1) (ReplayFast.packedGroup 1 0x20024001800f08b2016c03f8003800a004c31c8007001e1b240018063005a1bac293819f038a068c03a86c50022063a002c00b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20578 : (runProg 6 (evenMask 217) (s20578,get4 s20578 0) p20578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h92 h93 h94 h104 h107 h108 h110 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u108 (R u92 (R u80 Z591 80) 92) 108)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u116 (R u108 (R u92 Z3117 92) 108) 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s20578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1282 u93 93),(R Z7826 u104 104),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u116 Z2647 116),(R (R (R Z4887 u60 60) u76 76) u124 124)⟩,⟨⟨Z290,(R Z6508 u88 88),Z290,Z290⟩,Z1729,(R u121 Z2958 121),(R (R (R Z5417 u60 60) u124 124) u127 127)⟩,⟨⟨(R Z488 u76 76),(R (R Z6753 u68 68) u88 88),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1977,Z3443,(R (R Z5649 u117 117) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z7090 u82 82) u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2306,(R (R Z4246 u60 60) u124 124),(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6264,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u84 Z1425 84) 92),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5050 u127 127)⟩,⟨⟨(R u71 Z322 71),Z6602,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1765,(R u126 (R u121 Z3156 121) 126),(R Z5487 u127 127)⟩,⟨⟨Z615,(R (R (R Z6813 u68 68) u83 83) u104 104),Z615,Z615⟩,(R u71 Z2023 71),Z3521,(R (R Z5745 u60 60) u124 124)⟩,⟨⟨Z1032,(R Z7164 u104 104),Z1032,Z1032⟩,Z2425,(R (R (R Z4413 u60 60) u93 93) u124 124),(R (R Z6010 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6380 u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1569,Z2837,(R (R Z5266 u60 60) u124 124)⟩,⟨⟨(R u7 Z341 7),(R Z6656 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u116 Z1847 116),(R (R Z3315 u124 124) u127 127),(R (R Z5538 u93 93) u117 117)⟩,⟨⟨(R u80 Z680 80),(R Z6862 u68 68),(R u80 Z680 80),(R u80 Z680 80)⟩,(R u57 Z2100 57),Z3651,(R (R Z5830 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7308 u82 82),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u57 Z2512 57),(R (R Z4644 u60 60) u124 124),(R Z6060 u88 88)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6432 u83 83) u104 104),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1659,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5323 u117 117)⟩,⟨⟨Z440,(R Z6724 u68 68),Z440,Z440⟩,(R Z1923 u117 117),Z3373,(R (R Z5581 u93 93) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6896 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u108 (R u107 Z2216 107) 108),Z3927,(R (R (R Z5862 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R Z1204 u20 20) u23 23),Z7660,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,(R u116 Z2598 116),(R (R Z4722 u60 60) u124 124),Z6136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6208,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u116 Z2693 116),(R (R (R Z4901 u60 60) u76 76) u124 124)⟩,⟨⟨Z294,(R Z6522 u88 88),Z294,Z294⟩,Z1744,(R u121 Z2962 121),(R (R Z5427 u93 93) u117 117)⟩,⟨⟨Z493,(R (R Z6759 u68 68) u104 104),Z493,Z493⟩,(R u7 Z1987 7),Z3488,(R (R Z5670 u60 60) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z7121 u88 88),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4307 u60 60) u124 124),(R (R Z5980 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6276 u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1461,(R u126 Z2809 126),(R Z5055 u127 127)⟩,⟨⟨(R u71 Z327 71),Z6618,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1788,(R u126 Z3201 126),(R (R Z5497 u60 60) u124 124)⟩,⟨⟨Z625,(R (R Z6832 u68 68) u88 88),Z625,Z625⟩,Z2041,Z3547,(R (R (R Z5752 u60 60) u124 124) u127 127)⟩,⟨⟨(R Z1049 u23 23),(R (R Z7210 u82 82) u104 104),(R Z1049 u23 23),(R Z1049 u23 23)⟩,Z2429,(R Z4456 u117 117),(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6392 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1601 u93 93) u127 127),(R Z2849 u23 23),(R (R Z5296 u60 60) u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z6680 u104 104),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1876,Z3320,(R (R (R Z5549 u60 60) u93 93) u124 124)⟩,⟨⟨Z705,(R (R Z6875 u68 68) u104 104),Z705,Z705⟩,(R u121 Z2117 121),Z3689,(R (R Z5834 u117 117) u127 127)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z7372 u104 104),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u121 Z2535 121),(R (R Z4686 u60 60) u124 124),Z6080⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6452 u88 88),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u1 Z1672 1),(R (R Z2928 u88 88) u104 104),(R Z5348 u117 117)⟩,⟨⟨Z453,(R Z6731 u68 68),Z453,Z453⟩,Z1937,Z3382,(R (R Z5585 u93 93) u127 127)⟩,⟨⟨(R u80 Z788 80),(R Z6912 u104 104),(R u80 Z788 80),(R u80 Z788 80)⟩,(R u108 (R u107 Z2222 107) 108),(R Z3986 u76 76),(R Z5867 u127 127)⟩,⟨⟨Z1235,(R (R Z7713 u88 88) u104 104),Z1235,Z1235⟩,Z2626,(R (R (R Z4749 u60 60) u76 76) u124 124),Z6148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6224,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1341,(R u116 (R u84 Z2702 84) 116),(R (R (R Z4977 u60 60) u93 93) u124 124)⟩,⟨⟨Z298,Z6574,Z298,Z298⟩,Z1756,(R u126 (R u121 Z2997 121) 126),Z5435⟩,⟨⟨(R Z519 u43 43),(R (R Z6797 u68 68) u82 82),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u7 Z1995 7),Z3498,(R (R Z5700 u60 60) u124 124)⟩,⟨⟨(R Z887 u20 20),Z7138,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2345 u110 110),Z4358,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6352 u82 82) u83 83),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),(R u126 Z2816 126),(R Z5218 u117 117)⟩,⟨⟨(R u71 Z331 71),Z6630,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u107 Z1805 107),Z3231,(R (R Z5505 u117 117) u127 127)⟩,⟨⟨(R Z649 u93 93),(R Z6849 u68 68),(R Z649 u93 93),(R Z649 u93 93)⟩,Z2048,Z3610,(R (R Z5781 u60 60) u124 124)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z7243 u88 88) u104 104),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),Z4514,Z6034⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6408 u83 83) u88 88),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1605 u93 93) u127 127),(R Z2874 u117 117),(R (R Z5305 u60 60) u124 124)⟩,⟨⟨(R u1 Z402 1),(R Z6713 u68 68),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1894,Z3326,(R (R (R Z5564 u60 60) u93 93) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z6887 u82 82),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2136,Z3757,(R (R Z5841 u60 60) u124 124)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7541 u82 82) u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2548 121),(R (R Z4702 u60 60) u124 124),Z6100⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6472,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1695 65),(R u57 Z2945 57),(R (R Z5380 u60 60) u124 124)⟩,⟨⟨Z472,(R Z6739 u68 68),Z472,Z472⟩,Z1957,Z3388,(R (R Z5615 u60 60) u124 124)⟩,⟨⟨(R u80 Z804 80),Z7009,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u107 Z2233 107),(R Z4038 u76 76),(R (R (R (R Z5871 u60 60) u117 117) u124 124) u127 127)⟩,⟨⟨(R u57 Z1245 57),(R Z7777 u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2632,(R (R (R Z4811 u60 60) u76 76) u124 124),Z6168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6244 u83 83),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1373 92),(R (R u116 Z2713 116) u124 124),(R (R Z5040 u60 60) u124 124)⟩,⟨⟨(R u71 Z318 71),(R Z6584 u104 104),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1761,(R u57 Z3033 57),(R (R Z5462 u60 60) u124 124)⟩,⟨⟨Z548,(R (R (R Z6801 u68 68) u82 82) u104 104),Z548,Z548⟩,(R u71 Z2018 71),Z3505,(R (R Z5715 u60 60) u124 124)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z7152,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,Z2403,(R Z4390 u93 93),(R Z6002 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6368 u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1556,Z2826,(R (R (R Z5233 u60 60) u93 93) u124 124)⟩,⟨⟨(R u7 Z335 7),Z6642,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1822,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5517 u93 93) u117 117)⟩,⟨⟨Z657,(R Z6856 u68 68),Z657,Z657⟩,Z2054,Z3642,(R (R Z5821 u60 60) u124 124)⟩,⟨⟨Z1082,(R Z7267 u104 104),Z1082,Z1082⟩,(R u108 (R u80 Z2487 80) 108),(R (R Z4546 u60 60) u124 124),(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6422 u83 83),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z2878,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z6719 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1919,Z3353,(R (R Z5577 u93 93) u117 117)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6892,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u108 Z2164 108),Z3825,(R (R (R Z5852 u60 60) u124 124) u127 127)⟩,⟨⟨Z1197,(R Z7605 u83 83),Z1197,Z1197⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R Z4716 u60 60) u117 117) u124 124),(R Z6120 u83 83)⟩⟩,⟨⟨⟨Z268,(R Z6498 u88 88),Z268,Z268⟩,Z1718,(R u121 Z2952 121),(R (R Z5410 u60 60) u124 124)⟩,⟨⟨Z484,(R (R Z6743 u68 68) u104 104),Z484,Z484⟩,(R (R Z1972 u104 104) u110 110),Z3425,(R (R Z5641 u60 60) u124 124)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z7048 u104 104),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,(R u108 (R u107 Z2273 107) 108),(R (R Z4114 u60 60) u124 124),(R Z5958 u68 68)⟩,⟨⟨(R u121 Z1270 121),(R Z7809 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u116 Z2640 116),(R (R (R Z4847 u60 60) u76 76) u124 124),(R Z6184 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6202,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1288,(R Z7834 u104 104),Z1288,Z1288⟩,Z2651,(R (R (R Z4892 u60 60) u76 76) u124 124)⟩,⟨⟨Z291,(R Z6512 u88 88),Z291,Z291⟩,Z1734,(R u121 Z2959 121),(R Z5419 u93 93)⟩,⟨⟨(R Z489 u76 76),(R Z6755 u68 68),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u7 Z1981 7),Z3446,(R (R Z5650 u60 60) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z7100 u83 83),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2308,(R (R Z4248 u60 60) u124 124),(R (R Z5974 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6268,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1431 84) 92),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z5052 u60 60) u117 117) u124 124)⟩,⟨⟨(R u71 Z324 71),Z6604,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1768,(R u126 Z3195 126),(R Z5490 u117 117)⟩,⟨⟨Z618,(R Z6821 u68 68),Z618,Z618⟩,(R Z2024 u104 104),Z3524,(R (R (R Z5748 u60 60) u117 117) u124 124)⟩,⟨⟨(R Z1044 u23 23),(R Z7166 u104 104),(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R Z2426 u43 43),(R (R (R Z4415 u60 60) u93 93) u124 124),(R (R Z6012 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6382 u82 82) u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1578 u23 23),Z2839,(R (R Z5275 u60 60) u124 124)⟩,⟨⟨(R u7 Z344 7),Z6664,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u116 (R u108 Z1852 108) 116),Z3317,(R Z5539 u93 93)⟩,⟨⟨Z683,(R Z6863 u68 68),Z683,Z683⟩,(R u57 Z2102 57),Z3663,(R Z5831 u127 127)⟩,⟨⟨Z1112,(R (R Z7309 u82 82) u88 88),Z1112,Z1112⟩,(R u57 Z2515 57),(R Z4645 u127 127),Z6068⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z6440 u83 83),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u1 Z1663 1),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z5325 u60 60) u124 124)⟩,⟨⟨Z443,(R Z6725 u68 68),Z443,Z443⟩,Z1924,Z3375,(R (R (R (R Z5582 u60 60) u93 93) u117 117) u124 124)⟩,⟨⟨(R u71 Z746 71),Z6898,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u108 (R u107 Z2217 107) 108),Z3955,(R Z5863 u117 117)⟩,⟨⟨(R (R Z1205 u20 20) u23 23),(R Z7668 u104 104),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R Z2611 u82 82),(R (R Z4724 u60 60) u124 124),Z6138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6212,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u116 (R u84 Z2696 84) 116),(R (R (R (R Z4903 u60 60) u76 76) u124 124) u127 127)⟩,⟨⟨Z295,(R Z6524 u88 88),Z295,Z295⟩,Z1746,(R u121 Z2963 121),(R Z5428 u93 93)⟩,⟨⟨Z499,(R Z6761 u68 68),Z499,Z499⟩,(R u7 Z1990 7),Z3489,(R (R Z5685 u60 60) u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z7122 u88 88),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2336,(R (R Z4308 u60 60) u124 124),(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6284,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1464,(R u126 Z2812 126),(R (R (R Z5056 u60 60) u124 124) u127 127)⟩,⟨⟨(R u71 Z328 71),Z6620,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1789 u43 43),(R u126 Z3204 126),(R (R Z5501 u60 60) u124 124)⟩,⟨⟨Z632,(R (R Z6833 u68 68) u88 88),Z632,Z632⟩,Z2042,Z3550,(R (R Z5766 u60 60) u124 124)⟩,⟨⟨(R Z1072 u117 117),(R Z7220 u83 83),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2451 u127 127),Z4470,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z6398 u82 82),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,(R (R Z1602 u93 93) u127 127),(R Z2850 u23 23),(R (R Z5301 u60 60) u124 124)⟩,⟨⟨(R u1 Z392 1),(R Z6688 u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1879,Z3322,(R Z5561 u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R Z6877 u68 68) u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 (R u107 Z2121 107) 121),Z3696,(R (R Z5835 u60 60) u124 124)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z7531 u82 82),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,(R u121 Z2541 121),(R Z4693 u117 117),(R Z6082 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6460,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u65 Z1689 65),(R u57 Z2939 57),(R (R Z5350 u60 60) u124 124)⟩,⟨⟨Z454,(R (R Z6734 u68 68) u82 82),Z454,Z454⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3384,(R (R (R (R Z5586 u60 60) u93 93) u124 124) u127 127)⟩,⟨⟨(R u80 Z794 80),(R Z6918 u82 82),(R u80 Z794 80),(R u80 Z794 80)⟩,(R u108 (R u107 Z2223 107) 108),(R Z4006 u76 76),(R (R (R Z5868 u60 60) u124 124) u127 127)⟩,⟨⟨(R u57 Z1239 57),Z7769,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2629,(R (R (R Z4782 u60 60) u76 76) u124 124),(R Z6150 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6230,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1352,(R u116 (R u84 Z2705 84) 116),(R (R Z4989 u60 60) u124 124)⟩,⟨⟨(R u7 Z304 7),Z6576,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1758,(R u126 (R u121 Z2998 121) 126),(R Z5439 u117 117)⟩,⟨⟨(R u107 Z535 107),(R (R Z6798 u68 68) u82 82),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u7 Z1996 7),Z3500,(R (R (R Z5703 u60 60) u117 117) u124 124)⟩,⟨⟨(R Z888 u20 20),(R Z7140 u104 104),(R Z888 u20 20),(R Z888 u20 20)⟩,(R Z2346 u110 110),(R (R Z4362 u60 60) u124 124),(R Z5996 u68 68)⟩⟩,⟨⟨⟨Z35,(R Z6356 u82 82),Z35,Z35⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R u126 Z2818 126),(R (R Z5220 u60 60) u124 124)⟩,⟨⟨(R u71 Z332 71),Z6632,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1814,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5506 u60 60) u124 124)⟩,⟨⟨(R Z650 u93 93),(R (R Z6851 u68 68) u104 104),(R Z650 u93 93),(R Z650 u93 93)⟩,Z2049,Z3613,(R (R (R Z5784 u60 60) u117 117) u124 124)⟩,⟨⟨Z1076,Z7257,Z1076,Z1076⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z4526,Z6036⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6416 u83 83),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1606,(R (R Z2875 u117 117) u127 127),(R Z5306 u127 127)⟩,⟨⟨(R u65 Z415 65),(R Z6714 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1897,Z3328,(R (R Z5565 u93 93) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z6888 u83 83),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z3821,(R (R Z5845 u60 60) u124 124)⟩,⟨⟨(R u71 Z1175 71),(R (R Z7547 u82 82) u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2556 u117 117),(R (R Z4703 u60 60) u124 124),Z6104⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6476 u104 104),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1698 65),(R u57 Z2946 57),(R (R Z5395 u60 60) u124 124)⟩,⟨⟨Z473,(R Z6740 u68 68),Z473,Z473⟩,Z1960,Z3390,(R (R Z5630 u60 60) u124 124)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z7011 u104 104),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,(R u107 Z2241 107),(R (R (R Z4042 u60 60) u76 76) u124 124),(R (R (R Z5872 u60 60) u124 124) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z7790 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2633,(R (R (R Z4822 u76 76) u93 93) u117 117),Z6172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6248,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1393 u83 83),Z2732,(R (R Z5045 u60 60) u124 124)⟩,⟨⟨(R u71 Z319 71),Z6592,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1762,(R u121 (R u107 Z3058 107) 121),(R (R Z5471 u60 60) u124 124)⟩,⟨⟨Z599,(R (R Z6810 u68 68) u83 83),Z599,Z599⟩,(R u71 Z2019 71),Z3506,(R (R Z5730 u60 60) u124 124)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z7153 u104 104),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,Z2404,(R (R Z4406 u93 93) u117 117),(R Z6004 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6370 u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1557,Z2827,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u7 Z337 7),Z6644,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1825,(R u126 Z3304 126),(R (R (R Z5519 u60 60) u93 93) u124 124)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z6857 u68 68),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,Z2055,Z3644,(R (R Z5826 u60 60) u124 124)⟩,⟨⟨Z1088,Z7272,Z1088,Z1088⟩,(R u108 (R u80 Z2499 80) 108),Z4566,(R Z6052 u83 83)⟩⟩,⟨⟨⟨Z156,(R Z6424 u83 83),Z156,Z156⟩,(R u92 (R u80 Z1638 80) 92),Z2888,(R (R Z5310 u60 60) u124 124)⟩,⟨⟨(R u65 Z428 65),(R (R Z6720 u68 68) u88 88),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1920 u117 117),Z3357,(R Z5578 u93 93)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6893,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u108 Z2166 108),Z3854,(R (R Z5855 u60 60) u124 124)⟩,⟨⟨Z1198,(R (R Z7607 u83 83) u104 104),Z1198,Z1198⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4718 u117 117) u127 127),Z6124⟩⟩,⟨⟨⟨Z269,(R Z6500 u88 88),Z269,Z269⟩,Z1723,(R u121 Z2954 121),(R (R (R Z5413 u60 60) u117 117) u124 124)⟩,⟨⟨Z485,(R Z6745 u68 68),Z485,Z485⟩,(R (R Z1974 u104 104) u110 110),Z3427,(R Z5643 u117 117)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z7061,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,(R u108 Z2279 108),(R (R Z4116 u60 60) u124 124),(R Z5960 u68 68)⟩,⟨⟨(R u121 Z1271 121),(R Z7818 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u116 Z2642 116),(R (R (R Z4857 u60 60) u76 76) u124 124),Z6188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6204,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2656,(R (R (R Z4896 u60 60) u76 76) u124 124)⟩,⟨⟨Z292,(R (R Z6514 u88 88) u104 104),Z292,Z292⟩,Z1735,(R u121 Z2960 121),(R Z5423 u93 93)⟩,⟨⟨(R Z490 u76 76),(R Z6756 u68 68),(R Z490 u76 76),(R Z490 u76 76)⟩,(R u7 Z1984 7),Z3447,(R (R (R Z5652 u60 60) u124 124) u127 127)⟩,⟨⟨(R u1 Z828 1),(R (R Z7102 u83 83) u104 104),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2310,Z4274,(R (R Z5976 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6272,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R u92 (R Z1443 u76 76) 92) u124 124),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u71 Z325 71),(R Z6610 u104 104),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1771,(R u126 Z3197 126),(R (R Z5492 u60 60) u124 124)⟩,⟨⟨Z620,(R Z6822 u68 68),Z620,Z620⟩,Z2035,Z3545,(R (R Z5750 u60 60) u124 124)⟩,⟨⟨(R Z1046 u23 23),Z7181,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R Z2427 u43 43),(R (R (R Z4416 u60 60) u93 93) u124 124),(R Z6018 u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6384 u82 82) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1579 u23 23),Z2842,(R Z5288 u117 117)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6672,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u116 (R u108 Z1858 108) 116),Z3318,(R (R (R Z5540 u60 60) u93 93) u124 124)⟩,⟨⟨(R u80 Z689 80),(R (R Z6864 u68 68) u104 104),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u121 (R u107 Z2112 107) 121),Z3665,(R Z5832 u117 117)⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z7332 u88 88),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,(R u57 Z2518 57),Z4662,Z6074⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6446 u83 83),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u1 Z1666 1),(R u116 Z2905 116),(R (R Z5336 u93 93) u117 117)⟩,⟨⟨Z446,(R (R Z6726 u68 68) u104 104),Z446,Z446⟩,Z1925,Z3378,(R (R (R Z5583 u93 93) u117 117) u127 127)⟩,⟨⟨(R u71 Z748 71),Z6900,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u108 (R u107 Z2220 107) 108),(R (R Z3967 u60 60) u124 124),(R (R (R Z5864 u60 60) u117 117) u124 124)⟩,⟨⟨(R Z1206 u23 23),(R Z7704 u88 88),(R Z1206 u23 23),(R Z1206 u23 23)⟩,Z2613,(R Z4727 u127 127),Z6142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6214 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 Z1317 92),(R u116 Z2698 116),(R (R Z4950 u60 60) u124 124)⟩,⟨⟨Z296,(R Z6532 u88 88),Z296,Z296⟩,Z1750,(R u121 Z2964 121),(R (R (R Z5429 u60 60) u93 93) u124 124)⟩,⟨⟨Z514,(R Z6772 u68 68),Z514,Z514⟩,(R u7 Z1992 7),Z3491,(R (R Z5691 u60 60) u124 124)⟩,⟨⟨Z882,(R (R Z7123 u88 88) u104 104),Z882,Z882⟩,(R Z2342 u110 110),Z4342,(R (R Z5986 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6292,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u126 Z2813 126),(R (R Z5206 u60 60) u124 124)⟩,⟨⟨(R u71 Z329 71),Z6626,(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1790 u43 43),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z5502 u127 127)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z6834 u68 68) u88 88) u104 104),(R Z646 u93 93),(R Z646 u93 93)⟩,Z2044,Z3551,(R (R Z5772 u60 60) u124 124)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z7231,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2454,Z4490,Z6030⟩⟩,⟨⟨⟨Z88,(R Z6400 u82 82),Z88,Z88⟩,(R (R Z1603 u93 93) u127 127),(R (R Z2872 u117 117) u127 127),(R Z5303 u117 117)⟩,⟨⟨(R u1 Z398 1),Z6706,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1888,Z3323,(R (R Z5562 u93 93) u117 117)⟩,⟨⟨(R u7 Z719 7),Z6884,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 (R u107 Z2123 107) 121),Z3754,(R Z5836 u127 127)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z7538 u82 82),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,(R u121 Z2542 121),(R Z4695 u117 117),(R Z6084 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6464,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1692 65),(R u57 Z2940 57),(R (R Z5361 u60 60) u124 124)⟩,⟨⟨Z456,(R (R Z6735 u68 68) u83 83),Z456,Z456⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3385,(R (R Z5596 u60 60) u124 124)⟩,⟨⟨(R u80 Z799 80),Z6920,(R u80 Z799 80),(R u80 Z799 80)⟩,(R u108 (R u107 Z2224 107) 108),(R Z4010 u76 76),(R (R (R Z5869 u60 60) u117 117) u124 124)⟩,⟨⟨(R u57 Z1242 57),(R Z7771 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2630,(R (R (R Z4797 u60 60) u76 76) u124 124),(R Z6152 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6232,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1358,(R u116 (R u84 Z2708 84) 116),(R (R Z5019 u60 60) u124 124)⟩,⟨⟨(R u7 Z308 7),Z6580,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1759,(R u57 Z3029 57),(R (R Z5441 u60 60) u124 124)⟩,⟨⟨(R u107 Z538 107),(R (R Z6799 u68 68) u82 82),(R u107 Z538 107),(R u107 Z538 107)⟩,(R u7 Z1997 7),Z3501,(R (R Z5705 u60 60) u124 124)⟩,⟨⟨Z932,Z7145,Z932,Z932⟩,Z2347,(R (R Z4364 u60 60) u124 124),(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6358 u82 82) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1553,(R Z2821 u117 117),(R Z5221 u127 127)⟩,⟨⟨(R u71 Z333 71),(R Z6634 u104 104),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1818,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z5508 u60 60) u124 124) u127 127)⟩,⟨⟨(R Z651 u93 93),(R Z6853 u68 68),(R Z651 u93 93),(R Z651 u93 93)⟩,Z2052,Z3632,(R (R Z5786 u60 60) u124 124)⟩,⟨⟨Z1077,Z7258,Z1077,Z1077⟩,(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),Z4530,(R Z6046 u82 82)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6418 u83 83),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2876 u127 127),(R Z5307 u117 117)⟩,⟨⟨(R u65 Z418 65),(R (R Z6717 u68 68) u82 82),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1899,Z3351,(R (R (R Z5570 u60 60) u93 93) u124 124)⟩,⟨⟨(R u7 Z725 7),Z6889,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z3823,(R (R (R Z5848 u60 60) u117 117) u124 124)⟩,⟨⟨(R (R Z1177 u83 83) u88 88),(R Z7597 u83 83),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,Z2560,(R Z4707 u127 127),Z6108⟩⟩,⟨⟨⟨Z247,Z6484,Z247,Z247⟩,(R u65 Z1700 65),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5401 u60 60) u124 124)⟩,⟨⟨Z476,(R Z6741 u68 68),Z476,Z476⟩,Z1969,Z3422,(R Z5631 u127 127)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z7017 u104 104),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,(R u108 (R u107 Z2269 107) 108),Z4058,(R Z5954 u68 68)⟩,⟨⟨(R u57 Z1253 57),(R Z7798 u104 104),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2634 u52 52) u179 179),(R (R (R (R Z4824 u60 60) u76 76) u93 93) u124 124),(R Z6178 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6252 u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1421 92),Z2735,(R Z5047 u117 117)⟩,⟨⟨(R u71 Z320 71),Z6598,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1763,(R u121 Z3059 121),(R Z5484 u117 117)⟩,⟨⟨Z609,(R (R Z6811 u68 68) u83 83),Z609,Z609⟩,(R u71 Z2021 71),Z3517,(R (R Z5736 u60 60) u124 124)⟩,⟨⟨(R Z943 u23 23),Z7155,(R Z943 u23 23),(R Z943 u23 23)⟩,Z2415,(R (R Z4407 u93 93) u117 117),(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6374 u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1560,Z2830,(R (R Z5245 u60 60) u124 124)⟩,⟨⟨(R u7 Z338 7),Z6652,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1831,(R u126 Z3305 126),(R Z5524 u93 93)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z6858 u68 68) u104 104),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z2083,Z3645,(R Z5828 u117 117)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7273 u104 104),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2507,(R (R Z4582 u60 60) u124 124),Z6056⟩⟩,⟨⟨⟨Z159,(R Z6428 u83 83),Z159,Z159⟩,(R u92 Z1639 92),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z5311 u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z6722 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1921 u117 117),Z3359,(R (R (R Z5579 u60 60) u93 93) u124 124)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6894,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u108 Z2177 108),Z3866,(R (R (R Z5858 u60 60) u117 117) u124 124)⟩,⟨⟨Z1202,(R (R Z7613 u83 83) u104 104),Z1202,Z1202⟩,(R u116 Z2587 116),(R (R Z4719 u117 117) u127 127),(R Z6126 u88 88)⟩⟩,⟨⟨⟨Z270,(R Z6502 u88 88),Z270,Z270⟩,Z1724,(R u121 Z2955 121),(R (R Z5414 u117 117) u127 127)⟩,⟨⟨Z486,(R Z6747 u68 68),Z486,Z486⟩,(R Z1975 u110 110),Z3428,(R (R Z5645 u60 60) u124 124)⟩,⟨⟨Z811,(R Z7088 u82 82),Z811,Z811⟩,(R (R u108 (R Z2294 u76 76) 108) u124 124),Z4221,(R Z5962 u68 68)⟩,⟨⟨(R u121 Z1276 121),Z7820,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 Z2644 116),(R (R (R Z4866 u60 60) u76 76) u124 124),(R Z6190 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6206,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2665 u83 83),(R (R (R (R Z4899 u60 60) u76 76) u117 117) u124 124)⟩,⟨⟨Z293,(R (R Z6516 u88 88) u104 104),Z293,Z293⟩,Z1743,(R u121 Z2961 121),(R Z5424 u93 93)⟩,⟨⟨(R Z492 u76 76),(R Z6757 u68 68),(R Z492 u76 76),(R Z492 u76 76)⟩,(R u7 Z1986 7),Z3449,(R (R Z5661 u60 60) u124 124)⟩,⟨⟨(R u1 Z830 1),Z7112,(R u1 Z830 1),(R u1 Z830 1)⟩,Z2313,(R (R Z4306 u60 60) u124 124),(R (R Z5978 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6274 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1459,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5054 u60 60) u124 124)⟩,⟨⟨(R u71 Z326 71),(R Z6612 u104 104),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1787 u43 43),(R u126 Z3200 126),(R Z5493 u127 127)⟩,⟨⟨Z621,(R (R Z6831 u68 68) u88 88),Z621,Z621⟩,Z2036,Z3546,(R Z5751 u127 127)⟩,⟨⟨(R Z1047 u23 23),(R Z7208 u82 82),(R Z1047 u23 23),(R Z1047 u23 23)⟩,(R u107 Z2428 107),(R Z4455 u117 117),(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6390 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1600 u93 93),(R Z2848 u23 23),(R (R Z5290 u60 60) u124 124)⟩,⟨⟨Z387,(R Z6678 u104 104),Z387,Z387⟩,Z1871,Z3319,(R (R Z5541 u93 93) u127 127)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6866 u68 68),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u121 Z2115 121),Z3670,(R (R (R Z5833 u60 60) u117 117) u124 124)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z7370,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,(R u57 Z2521 57),(R (R Z4666 u60 60) u124 124),Z6076⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6448 u83 83),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u1 Z1668 1),(R u116 Z2909 116),(R (R (R Z5338 u60 60) u93 93) u124 124)⟩,⟨⟨Z452,(R Z6728 u68 68),Z452,Z452⟩,Z1928,Z3380,(R (R (R Z5584 u60 60) u93 93) u124 124)⟩,⟨⟨(R u71 Z751 71),Z6910,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u108 (R u107 Z2221 107) 108),(R Z3974 u76 76),(R (R Z5866 u60 60) u124 124)⟩,⟨⟨(R (R Z1207 u20 20) u23 23),(R (R Z7707 u88 88) u104 104),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,Z2625,(R (R (R Z4732 u60 60) u124 124) u127 127),Z6144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6216 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1339 u82 82) u94 94),(R u116 (R u84 Z2699 84) 116),(R Z4965 u127 127)⟩,⟨⟨Z297,Z6572,Z297,Z297⟩,Z1755,(R u126 (R u121 Z2996 121) 126),(R (R Z5430 u93 93) u127 127)⟩,⟨⟨(R Z515 u43 43),(R (R Z6794 u68 68) u82 82),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u7 Z1993 7),Z3495,(R (R Z5696 u60 60) u124 124)⟩,⟨⟨(R Z885 u20 20),Z7137,(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z2344 u110 110),(R Z4355 u117 117),(R (R Z5988 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6350 u82 82) u83 83),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u126 Z2815 126),(R Z5208 u93 93)⟩,⟨⟨(R u71 Z330 71),Z6628,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1791 u43 43),Z3229,(R (R (R Z5504 u60 60) u117 117) u124 124)⟩,⟨⟨Z647,(R Z6848 u68 68),Z647,Z647⟩,Z2047,Z3609,(R (R Z5777 u60 60) u124 124)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z7241 u88 88),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R Z4506 u60 60) u124 124),Z6032⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6404 u83 83),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1604 u127 127),(R (R Z2873 u117 117) u127 127),Z5304⟩,⟨⟨(R u1 Z401 1),Z6708,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1893,Z3325,(R Z5563 u93 93)⟩,⟨⟨(R u7 Z720 7),Z6885,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2128 121),Z3756,(R (R (R Z5837 u60 60) u124 124) u127 127)⟩,⟨⟨(R u71 Z1169 71),(R Z7539 u82 82),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2547 121),Z4698,Z6092⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6468,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1694 65),(R u57 Z2941 57),(R (R Z5371 u60 60) u124 124)⟩,⟨⟨Z459,(R (R Z6737 u68 68) u88 88),Z459,Z459⟩,Z1956,Z3386,(R (R Z5606 u60 60) u124 124)⟩,⟨⟨(R u80 Z800 80),(R (R Z6987 u88 88) u104 104),(R u80 Z800 80),(R u80 Z800 80)⟩,(R u107 Z2226 107),(R Z4022 u76 76),(R (R Z5870 u117 117) u127 127)⟩,⟨⟨(R u57 Z1244 57),Z7775,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2631,(R (R Z4799 u76 76) u93 93),Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6240 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1359,(R u116 (R u84 Z2711 84) 116),(R (R Z5034 u60 60) u124 124)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z6582 u104 104),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1760,(R u57 Z3031 57),(R (R Z5452 u60 60) u124 124)⟩,⟨⟨(R Z540 u76 76),(R (R Z6800 u68 68) u82 82),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u71 Z2016 71),Z3503,(R (R (R Z5707 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z7147 u104 104),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,Z2401,(R Z4367 u127 127),(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6360 u82 82) u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1554,Z2825,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z334,(R Z6636 u104 104),Z334,Z334⟩,Z1819,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5513 u93 93)⟩,⟨⟨Z652,(R Z6855 u68 68),Z652,Z652⟩,Z2053,Z3633,(R (R (R Z5788 u60 60) u124 124) u127 127)⟩,⟨⟨Z1079,Z7265,Z1079,Z1079⟩,(R u108 Z2486 108),Z4542,(R Z6048 u82 82)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6420 u83 83),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R Z2877 u117 117) u127 127),(R (R (R Z5308 u60 60) u117 117) u124 124)⟩,⟨⟨(R u65 Z424 65),(R (R Z6718 u68 68) u83 83),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1918 u117 117),Z3352,(R (R (R Z5575 u60 60) u93 93) u124 124)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6890 u88 88),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z3824,(R (R Z5850 u60 60) u124 124)⟩,⟨⟨Z1196,(R Z7604 u83 83),Z1196,Z1196⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4709 u117 117),(R Z6114 u82 82)⟩⟩,⟨⟨⟨Z267,Z6492,Z267,Z267⟩,Z1712,(R u121 Z2949 121),(R (R Z5406 u60 60) u124 124)⟩,⟨⟨Z483,(R Z6742 u68 68),Z483,Z483⟩,(R (R Z1971 u104 104) u110 110),Z3424,(R (R Z5636 u60 60) u124 124)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z7046,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,(R u108 (R u107 Z2270 107) 108),Z4082,(R Z5956 u68 68)⟩,⟨⟨(R u121 Z1265 121),Z7800,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2635 u52 52) u179 179),(R (R (R Z4836 u60 60) u76 76) u124 124),(R Z6180 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6260,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u92 (R u84 Z1422 84) 92),Z2738,Z5048⟩,⟨⟨(R u71 Z321 71),Z6600,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1764,(R u121 (R u107 Z3060 107) 121),(R (R Z5486 u60 60) u124 124)⟩,⟨⟨Z612,(R (R Z6812 u68 68) u83 83),Z612,Z612⟩,(R u71 Z2022 71),Z3519,(R (R Z5741 u60 60) u124 124)⟩,⟨⟨Z1023,(R Z7158 u104 104),Z1023,Z1023⟩,(R Z2423 u43 43),(R (R Z4408 u93 93) u117 117),(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6376 u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1566,Z2836,(R (R Z5256 u60 60) u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z6654 u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u108 Z1846 108),(R u126 Z3306 126),(R (R (R Z5530 u60 60) u93 93) u124 124)⟩,⟨⟨(R u80 Z679 80),(R Z6860 u68 68),(R u80 Z679 80),(R u80 Z679 80)⟩,(R u57 Z2089 57),Z3649,Z5829⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z7275,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u57 Z2509 57),(R Z4633 u117 117),(R Z6058 u88 88)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6430 u83 83) u104 104),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u92 (R u80 Z1651 80) 92),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R Z5312 u60 60) u124 124) u127 127)⟩,⟨⟨Z436,(R Z6723 u68 68),Z436,Z436⟩,(R Z1922 u117 117),Z3372,(R (R Z5580 u93 93) u127 127)⟩,⟨⟨(R u71 Z742 71),Z6895,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2187 u110 110),Z3868,(R (R Z5860 u60 60) u124 124)⟩,⟨⟨(R (R Z1203 u20 20) u23 23),Z7659,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R u116 Z2589 116),(R (R Z4720 u117 117) u127 127),(R Z6128 u88 88)⟩⟩,⟨⟨⟨Z271,(R Z6506 u88 88),Z271,Z271⟩,Z1726,(R u121 Z2957 121),(R (R Z5415 u60 60) u124 124)⟩,⟨⟨(R Z487 u76 76),(R (R Z6750 u68 68) u82 82),(R Z487 u76 76),(R Z487 u76 76)⟩,(R (R Z1976 u104 104) u110 110),Z3441,(R (R (R Z5648 u60 60) u117 117) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z7089 u82 82),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2295,(R Z4240 u117 117),(R Z5964 u68 68)⟩,⟨⟨(R u121 Z1277 121),(R Z7824 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2645 116),(R (R (R Z4881 u60 60) u76 76) u124 124),(R Z6192 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20578 ok20578)
