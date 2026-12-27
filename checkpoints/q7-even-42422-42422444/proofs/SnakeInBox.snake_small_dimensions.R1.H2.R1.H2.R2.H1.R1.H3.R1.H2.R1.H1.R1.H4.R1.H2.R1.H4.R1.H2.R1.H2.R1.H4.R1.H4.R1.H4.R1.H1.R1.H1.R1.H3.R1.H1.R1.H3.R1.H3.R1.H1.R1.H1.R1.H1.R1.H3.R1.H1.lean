import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31772 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 9150539918246993887276) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 1103486371437723656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545428901930) (lf 7305766411889671651336) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 24740152582149) (lf 1026906486007955484) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288719403) (lf 102266795671606) (lf 3288719403) (lf 3288719403)) (node (lf 15906480325) (lf 1130488178931875862) (lf 15906480325) (lf 15906480325)) (node (lf 2056437) (lf 8191246163922941165590) (lf 2056437) (lf 2056437))) (node (node (lf 46732801122323) (lf 7379508360984463310872) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716796102272647188) (lf 8486511185782886891584) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16376307908) (lf 1103486373316771876) (lf 16376307908) (lf 16376307908)) (node (lf 3260675) (lf 1071961172301512766) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 126458065109076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 1103489673596534846) (lf 15772459235) (lf 15772459235)) (lf 3309867))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 136350985551916) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 1130485979237498892) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 101164465160204) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 12483354682) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071961176731410598) (lf 9150539923744552026166) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13893198023) (lf 1130534358420930582) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 891809487940616224) (lf 991349) (lf 991349))) (node (node (lf 12282175639) (lf 109961363914776) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 8412670170690432434248) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332377) (lf 134702523793446) (lf 53332287332377) (lf 53332287332377)) (lf 3326217)) (node (node (lf 6375596059) (lf 8634031075386093895708) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 8486529217773582450784) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074083391570215076) (lf 1103503967650562116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 7822338320538517733428) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 1103490769752735756) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090799) (lf 101164465717260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433735) (lf 1053962166686400519) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 7527136375461634375738) (lf 16174686383) (lf 16174686383)) (node (lf 16174915729) (lf 137999044771866) (lf 16174915729) (lf 16174915729)) (node (lf 16577781943) (lf 855775194571587622) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268885128) (lf 126454038577176) (lf 10268885128) (lf 10268885128)) (node (lf 101717107974297) (lf 9150639012831959007304) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275482) (lf 138001863180330) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211543)) (node (node (lf 53330676293649) (lf 128653330300956) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624713411) (lf 128658296356966) (lf 13624713411) (lf 13624713411)) (node (lf 16577781959) (lf 134705073340504) (lf 16577781959) (lf 16577781959)) (lf 3506497))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 8634085131775761973300) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 16844668948) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974511) (lf 104465953177620) (lf 1974511) (lf 1974511))) (node (node (lf 11879456905) (lf 15435874315) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 125356808634426) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 108859503460384) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 891809489148756016) (lf 2105581) (lf 2105581))) (node (node (lf 102815008792731) (lf 9150359765465805717532) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 9150639015030982262860) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 134701986283568) (lf 14967070879) (lf 14967070879)) (lf 3211553)) (node (node (lf 1351717) (lf 8633913990591875072044) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1103464381204840456) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081637) (lf 7231799291609604079624) (lf 16712081637) (lf 16712081637)) (lf 3342667)))) (node (node (node (node (lf 286727) (lf 3440993) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1103490769484300296) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234498250) (lf 7453367386077380771848) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 81000833945388945089052676) (lf 1053936877918584843) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8043681236124437119030) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 137998775959574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 891797393312579610) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 9150395792063801491480) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152768102578) (lf 9150611986836148224064) (lf 134152768102578) (lf 134152768102578)) (node (lf 16577716423) (lf 1103490771363348516) (lf 16577716423) (lf 16577716423)) (node (lf 3350935) (lf 1071967769371279434) (lf 3350935) (lf 3350935))) (node (node (lf 10537353356) (lf 105563585773596) (lf 10537353356) (lf 10537353356)) (node (lf 105015911309487) (lf 131955623329876) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 1103492972131467326) (lf 15504007363) (lf 15504007363)) (lf 3506477))) (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 8043600170231632674868) (lf 12416589991) (lf 12416589991)) (node (lf 48933166948361) (lf 137998104789004) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 909804095509004300) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 12885426187) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 8486511180285328752694) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 1130493676758532122) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 12348751904) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 8486457120597125791768) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505339063) (lf 116561655005256) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 1130511269750145062) (lf 66526963769417) (lf 66526963769417)) (lf 3260685)) (node (node (lf 10671579287) (lf 8412724189696705167388) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 9150621011627589025888) (lf 141300197744817) (lf 141300197744817)) (node (lf 65428391780423) (lf 1103492972668338246) (lf 65428391780423) (lf 65428391780423)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 9150503893848021368884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 134699570364428) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317913796782) (lf 7305793435686459179020) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695919) (lf 1026943869403299936) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 8043681238323460374586) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069697327304) (lf 137999715434528) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 206716307161204) (lf 12348751914) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12349284488) (lf 131951596797976) (lf 12349284488) (lf 12349284488)) (node (lf 16711622839) (lf 8634031101774372962380) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 16845045802) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 87046201075363972919787536) (lf 7822230229749414133804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 136355146301546) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 630578715964833800) (lf 135805726941351) (lf 135805726941351)) (lf 3195205))) (node (node (node (lf 9740205138888510980100) (lf 819738698689216523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458404) (lf 9150611980239078457396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053962173263995074) (lf 134702925594644) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1974509) (lf 107758045659156) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 16107044875) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 128655343566906) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 138002265882656) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 891817192172601406) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 8486313007608072929308) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 136353133035596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 193520556818520) (lf 1103512762401538096) (lf 193520556818520) (lf 193520556818520)) (lf 3227941)) (node (node (lf 10773132750418740527108) (lf 105564659515436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 134699301470216) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876169) (lf 7305604282303086018568) (lf 1876169) (lf 1876169)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 123156845821996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736546106405347334) (lf 134699301928968) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1126030764498763978) (lf 909801897425715208) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 112710479126669) (lf 1080962874132037643) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1103489670912180246) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 7305793443383040573466) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371656237060) (lf 102264782405656) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307680295) (lf 126456722931776) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254830104774) (lf 134701180977188) (lf 135254830104774) (lf 135254830104774)) (lf 3514795)) (node (node (lf 1286284) (lf 8633977032190565351452) (lf 1286284) (lf 1286284)) (node (lf 864796144299327646) (lf 125358956118106) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876069) (lf 1130525565012131902) (lf 1876069) (lf 1876069)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (node (lf 1515687) (lf 9150449850652492824628) (lf 1515687) (lf 1515687)) (node (lf 13490512069) (lf 1103478675124649996) (lf 13490512069) (lf 13490512069)) (node (lf 62129856897103) (lf 675616915825278988) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647199) (lf 13422878792) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 8634103147273783115830) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174932173) (lf 1130500273828397082) (lf 16174932173) (lf 16174932173)) (node (lf 2023543) (lf 90165859401764) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 8634085116382599184408) (lf 48930482233367) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 8634085142770878251080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 134701315194918) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244303)) (node (node (lf 14966579351) (lf 8486529180390187106332) (lf 14966579351) (lf 14966579351)) (node (lf 140750441922736) (lf 136354475212896) (lf 140750441922736) (lf 140750441922736)) (node (lf 13208364209366475784230) (lf 1103503967784779846) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3162431))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 8486457135990288580660) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 137998775795732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 891795194289242132) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 15033171979) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 112162668904506) (lf 12953460881) (lf 12953460881)) (node (lf 1080987069697294480) (lf 134701985955872) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1153058410315284664) (lf 108857557303338) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50029725442067) (lf 7379472334386467536924) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622745) (lf 9150593979034708475980) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (lf 3277083)) (node (node (lf 2886000675) (lf 98967589650476) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 138001460928574) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 675614712372822024) (lf 16711999717) (lf 16711999717)) (lf 3227975))) (node (node (node (lf 10268844169) (lf 1008889888475185176) (lf 10268844169) (lf 10268844169)) (node (lf 97318390243469) (lf 128654940913716) (lf 97318390243469) (lf 97318390243469)) (node (lf 182524098199620) (lf 134703462531092) (lf 182524098199620) (lf 182524098199620)) (node (lf 974947) (lf 101165136347158) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 8855139800492854706200) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 109964048269376) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 134706147213344) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248821441) (lf 1071961177267748926) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590655615122) (lf 100066027552796) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 137451504287898) (lf 9150593983432754987092) (lf 137451504287898) (lf 137451504287898)) (node (lf 17181712606) (lf 134703463465030) (lf 17181712606) (lf 17181712606)) (lf 3227943)) (node (node (lf 12148056227) (lf 9150485875051465343020) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 1103473177297993736) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040009) (lf 74772696530952) (lf 2040009) (lf 2040009)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 12282290339) (lf 126455380754476) (lf 12282290339) (lf 12282290339)) (node (lf 13893165251) (lf 1130534357481406472) (lf 13893165251) (lf 13893165251)) (node (lf 15906726061) (lf 738667307118788620) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552835717) (lf 900819990092513334) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 8265096208204882935862) (lf 16040468655) (lf 16040468655)) (node (lf 1695947) (lf 1130514567211335702) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 891803990382395424) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 105563317338136) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437260579116744491030) (lf 8633995070778330677320) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135254830006422) (lf 1130534359360454692) (lf 135254830006422) (lf 135254830006422)) (lf 3211529)) (node (node (lf 4228128799) (lf 8633995046589074866204) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 9150639022727563657306) (lf 1581121) (lf 1581121)) (node (lf 1603345245796859940) (lf 1103492972534120516) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3375413))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (node (lf 1450149) (lf 8265042163909842763828) (lf 1450149) (lf 1450149)) (node (lf 1646789) (lf 1103486371706159116) (lf 1646789) (lf 1646789)) (node (lf 13503521126143398363182) (lf 891789696731185164) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302673) (lf 1008922873824018516) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 128655075131446) (lf 11879702701) (lf 11879702701)) (node (lf 16174915785) (lf 1130511268944838682) (lf 16174915785) (lf 16174915785)) (node (lf 1684412239321022518) (lf 8781505953182282924068) (lf 1684412239321022518) (lf 1684412239321022518))) (node (node (lf 48929945329673) (lf 8486529178191163850776) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 125357748158536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 138000520839210) (lf 52232909905947) (lf 52232909905947)) (lf 3178773)) (node (node (lf 35736342732817) (lf 125354795368476) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033730115) (lf 128658162139236) (lf 5033730115) (lf 5033730115)) (node (lf 15504007335) (lf 134703731114058) (lf 15504007335) (lf 15504007335)) (lf 3375425))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8486484157588052852788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 134701180551188) (lf 129206375243971) (lf 129206375243971)) (node (lf 24696987696) (lf 12348293140) (lf 24696987696) (lf 24696987696))) (node (node (lf 3288604689) (lf 15301640203) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8634058113476532584506) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 134702925594656) (lf 1745107) (lf 1745107)) (node (lf 3113076) (lf 1071957878195994672) (lf 3113076) (lf 3113076))) (node (node (lf 85231410240267290920763402) (lf 8412490002516081475612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 125358016593996) (lf 16711688377) (lf 16711688377)) (node (lf 15101321435) (lf 1130511270421233712) (lf 15101321435) (lf 15101321435)) (lf 3473693)) (node (node (lf 15235063971) (lf 100067101294636) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 1103458883646619656) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175128777) (lf 74772696432648) (lf 16175128777) (lf 16175128777)) (lf 3457353))) (node (node (node (lf 221195) (lf 10201653272) (lf 221195) (lf 221195)) (node (lf 129754184654988) (lf 7084387493895012302902) (lf 129754184654988) (lf 129754184654988)) (node (lf 13758980293) (lf 16442392596) (lf 13758980293) (lf 13758980293)) (node (lf 811059) (lf 747680007421476886) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 7822194189957278826520) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 9150539929242110165056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308436063486509076) (lf 1103478676735262756) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195139) (lf 7305793463174249873470) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 125358553464916) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806339) (lf 12348989528) (lf 6778806339) (lf 6778806339)) (lf 3162411)) (node (node (lf 125906229436579) (lf 112161729380396) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1103478674856214536) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 855785093397463048) (lf 61030076604459) (lf 61030076604459)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 116559775957036) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 1130507969201946632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630361895557480490) (lf 855758701897170952) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42333143932933) (lf 10469212171) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719399) (lf 7379562420672666271798) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 137998775877654) (lf 13758931085) (lf 13758931085)) (node (lf 2007267) (lf 999881586957287446) (lf 2007267) (lf 2007267))) (node (node (lf 29139004497941) (lf 8412526029114077249560) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460461588500) (lf 8855446067257749012544) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 1130507971080994852) (lf 14967005383) (lf 14967005383)) (node (lf 3285391) (lf 909834882774548548) (lf 3285391) (lf 3285391))) (node (node (lf 1279039888305635348) (lf 8633941003393546321948) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405495) (lf 9150639019429028773972) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 1130511271360757822) (lf 15369789635) (lf 15369789635)) (lf 3391789))) (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 7379517383576880857140) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 1103466580496564236) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 855760899175251980) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828892453732493) (lf 12482723851) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 134700509429786) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 104465953177632) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 112160387203096) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 8634031099575349706824) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 138001058676774) (lf 66526426865737) (lf 66526426865737)) (lf 3178765)) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 9150612004428334268512) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1130525565414785092) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 1515697) (lf 8043699249423435006004) (lf 1515697) (lf 1515697)) (node (lf 50032947060803) (lf 1130512367516958732) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994831) (lf 7231979437793722482700) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 1053962168632688730) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 8043645209526441345082) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101141137) (lf 1130525562596212762) (lf 15101141137) (lf 15101141137)) (node (lf 2023607) (lf 8781505954281794551846) (lf 2023607) (lf 2023607))) (node (node (lf 12349284502) (lf 9150638986443679940632) (lf 12349284502) (lf 12349284502)) (node (lf 12953526455) (lf 128656283091016) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 138001997414442) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927)) (node (node (lf 87045020344130017658339344) (lf 9150666010240467468316) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161584323) (lf 131956831289446) (lf 14161584323) (lf 14161584323)) (node (lf 15503777959) (lf 134706147213400) (lf 15503777959) (lf 15503777959)) (lf 3522881))) (node (node (node (lf 1122313) (lf 83571943604235) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 9150593965840568942644) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300482) (lf 134701985955860) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175194289) (lf 882809985133166612) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187977) (lf 1080992560946429959) (lf 1187977) (lf 1187977)) (node (lf 3959873587) (lf 8634112156672061128762) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 134703462531104) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 909823887658270768) (lf 2007277) (lf 2007277))) (node (node (lf 120407194837147) (lf 94568469331996) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 128656551526476) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 138000521166896) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244321)) (node (node (lf 29140078338083) (lf 9150422824656682041388) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926090784102505085681668) (lf 1130485978969063432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175112393) (lf 7305586267904576503816) (lf 16175112393) (lf 16175112393)) (lf 3375437)))) (node (node (node (node (lf 286731) (lf 3490145) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 8486511174787770613804) (lf 30239724199971) (lf 30239724199971)) (node (lf 12027628456416746422278) (lf 1130512367248523272) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1126030764565946594) (lf 882780299661443080) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 81000834017446539126980612) (lf 11543085067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 8265042165009354391606) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 1130500273559961622) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 84668301180954) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 98966247473176) (lf 46732801122309) (lf 46732801122309)) (node (lf 134152566751396) (lf 125357211287616) (lf 134152566751396) (lf 134152566751396)) (node (lf 14966907031) (lf 1130512369127571492) (lf 14966907031) (lf 14966907031)) (lf 3416479)) (node (node (lf 1286298) (lf 7822320292945868685340) (lf 1286298) (lf 1286298)) (node (lf 105015911309471) (lf 136353669906516) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 1130514569895690302) (lf 15504007331) (lf 15504007331)) (lf 3522861))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 8633895980591412068404) (lf 11879637129) (lf 11879637129)) (node (lf 1477229061188665412) (lf 1130493675819008012) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 62129856929895) (lf 76971719688204) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 954873081225707592) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 8634085132875273601078) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 1130494776270176282) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 104459510726688) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 9150539907251877609496) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 8265123239698251857992) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 1103490771497566246) (lf 53332287234073) (lf 53332287234073)) (lf 3293453)) (node (node (lf 12819095707) (lf 8486511165991677591580) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 126458870415456) (lf 106115624272048) (lf 106115624272048)) (node (lf 65428391780391) (lf 1130514570432561222) (lf 65428391780391) (lf 65428391780391)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 112162266251316) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 1103503963892465676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317913600174) (lf 891789697939456012) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837191354318982) (lf 1035951068658057312) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751766673) (lf 8855337977568157040698) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008919579920498832) (lf 134701314785312) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1693419988264583256) (lf 882809985133166634) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 9150539935839179931724) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126021967331868874) (lf 138003608223786) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162395)) (node (node (lf 1335331) (lf 8412526040109193527340) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 136355548954736) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 828739306377019400) (lf 131407143297191) (lf 131407143297191)) (lf 3227973))) (node (node (node (lf 9740205143286557491204) (lf 900803497418096664) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351106279510458380) (lf 125356405981236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173398212802) (lf 138001460477972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2105585) (lf 108857557303316) (lf 2105585) (lf 2105585))) (node (node (lf 1812111379) (lf 16643981319) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 131953878499386) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 16442392608) (lf 1744981) (lf 1744981)) (node (lf 17249018049) (lf 909831590682116158) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073901723) (lf 8633886960198017777692) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 119860995244116) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818464) (lf 1130534360165761072) (lf 193520556818464) (lf 193520556818464)) (lf 3309861)) (node (node (lf 10773348923200854310916) (lf 7822320301741961707564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 137997836353544) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712081609) (lf 101164196823048) (lf 16712081609) (lf 16712081609)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 8634103141776224976940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106338197510) (lf 137997836812296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 675616911396077580) (lf 16175177963) (lf 16175177963))) (node (node (lf 112711552868493) (lf 12080021511) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 8486421108292781178934) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1130511268676403222) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 882790195266093082) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 8043645190834743672856) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 128655746220096) (lf 30239992635415) (lf 30239992635415)) (node (lf 122059885166742) (lf 1103503965503078436) (lf 122059885166742) (lf 122059885166742)) (lf 3547567)) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 8634112174264247173210) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1603345245797105732) (lf 1130534361105285182) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3260721))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 1368201) (lf 105565196386356) (lf 1368201) (lf 1368201)) (node (lf 1646791) (lf 1130500272888872972) (lf 1646791) (lf 1646791)) (node (lf 62129856897071) (lf 7010456379322219577356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647215) (lf 13422362635) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 9150611981338590085174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101190345) (lf 138001058578458) (lf 15101190345) (lf 15101190345)) (node (lf 8121147495) (lf 792723700276658212) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 8855446045267516456984) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 9150593976835685220424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601361141784) (lf 137999850078246) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3260687)) (node (node (lf 14966841503) (lf 8634103132980131954716) (lf 14966841503) (lf 14966841503)) (node (lf 140750441873584) (lf 8634112179761805312100) (lf 140750441873584) (lf 140750441873584)) (node (lf 13208400242012120989734) (lf 1130525565549002822) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244351))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (node (lf 32438747488291) (lf 8634031088580233429044) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410416455883) (lf 137999044263956) (lf 120410416455883) (lf 120410416455883)) (node (lf 24696987758) (lf 82469277843476) (lf 24696987758) (lf 24696987758))) (node (node (lf 3288473613) (lf 1080989262411497483) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 8412670162993851039802) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069563076752) (lf 138000520839200) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2056427) (lf 882806693846089776) (lf 2056427) (lf 2056427))) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 123158993305676) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034767) (lf 138001058758704) (lf 53332690034767) (lf 53332690034767)) (lf 3293467)) (node (node (lf 6644097059) (lf 7527091331768779194412) (lf 6644097059) (lf 6644097059)) (node (lf 46734143692867) (lf 138001997799494) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504023753) (lf 74768938336264) (lf 15504023753) (lf 15504023753)) (lf 3260743))) (node (node (node (lf 13490135177) (lf 1026904284635267083) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 9150666023434607001652) (lf 130303739076749) (lf 130303739076749)) (node (lf 182524098199564) (lf 138001997414420) (lf 182524098199564) (lf 182524098199564)) (node (lf 974931) (lf 891795194289324054) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 9150287705672744402968) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 9150503900445091135552) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 138004682096672) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1157561459784024256) (lf 107764488273988) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 981886983952629915) (lf 7084387479601361141788) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004372998078618) (lf 123159530176596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 138001998348358) (lf 1859683) (lf 1859683)) (lf 3260711)) (node (node (lf 15369281699) (lf 109962706092076) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 1130494775062216712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117024664420122824) (lf 7231871349203642138632) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 9150638997438796218412) (lf 12282355879) (lf 12282355879)) (node (lf 15503777987) (lf 76973665845260) (lf 15503777987) (lf 15503777987)) (node (lf 16175177957) (lf 747674506507747340) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 12214255627) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8412670160794827784246) (lf 12819226791) (lf 12819226791)) (node (lf 1695943) (lf 134700241453078) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 108856349114400) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856673923078) (lf 7822320290746845429784) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503578662) (lf 9150503904843137646664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568218308758) (lf 137999849701414) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227913)) (node (node (lf 6375612447) (lf 9150503880653881835548) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 128657491050586) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 1130514570298343492) (lf 15369789637) (lf 15369789637)) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 8633977045384704884788) (lf 12416491657) (lf 12416491657)) (node (lf 13490495625) (lf 1130507969470382092) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 738667310608580620) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 1080980467862077524) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 131953610063926) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758963857) (lf 1103490770692259866) (lf 13758963857) (lf 13758963857)) (node (lf 2040055) (lf 792724799788285990) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233353) (lf 8855464059666025971736) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 8634112164368642523208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 16845832234) (lf 52232909840411) (lf 52232909840411)) (lf 3195157)) (node (node (lf 53330676293661) (lf 8634112140179386712092) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 131956697071716) (lf 5033746499) (lf 5033746499)) (node (lf 16577847527) (lf 138002265997386) (lf 16577847527) (lf 16577847527)) (lf 3408193))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 9150566944242804670516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314784459) (lf 137999715434516) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194349) (lf 104457765650452) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 1053968763756265479) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 138001460477984) (lf 14698586323) (lf 14698586323)) (node (lf 2105595) (lf 7231979457584931782704) (lf 2105595) (lf 2105595))) (node (node (lf 85232590831888008332066826) (lf 8486276978811053899804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 8634112166567665778764) (lf 16711622809) (lf 16711622809)) (node (lf 15101321423) (lf 1103490772168654896) (lf 15101321423) (lf 15101321423)) (lf 3490077)) (node (node (lf 12013854883) (lf 7084387488397454164012) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1130480481410842632) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974503) (lf 999873890375335944) (lf 1974503) (lf 1974503)) (lf 3490121))) (node (node (node (lf 352267) (lf 10200743947) (lf 352267) (lf 352267)) (node (lf 129753983254668) (lf 8043618185729653817398) (lf 129753983254668) (lf 129753983254668)) (node (lf 13758980237) (lf 16845045780) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 792716003695263766) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 8264916047727113371672) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 1130500274499485732) (lf 134154714497220) (lf 134154714497220)) (node (lf 3219847) (lf 882809986475393086) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 102265050841116) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 8634112170965712289876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 16443179096) (lf 7181492323) (lf 7181492323)) (lf 3195179)) (node (node (lf 12148121765) (lf 8265096202707324796972) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 1130500272620437512) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830516477995) (lf 882806691161735176) (lf 58830516477995) (lf 58830516477995)) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 8486484153190006341676) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 1103489669972656136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407546245347) (lf 8781505937789120135176) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 42334217805837) (lf 918828887084204043) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (node (lf 15906480269) (lf 1130493676490096662) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 1071939182068957206) (lf 2007251) (lf 2007251))) (node (node (lf 46731190542357) (lf 8486313005409049673752) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 123158187999296) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967005335) (lf 1103489671851704356) (lf 14967005335) (lf 14967005335)) (node (lf 3293443) (lf 999906875724726340) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635340) (lf 8855301932278463594524) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405487) (lf 128657088397396) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 1103490773108179006) (lf 15369789603) (lf 15369789603)) (lf 3440941))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 7527091336166825705524) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 1130488178260787212) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 882782497342128140) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828892453707908) (lf 954868679756480523) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416622125) (lf 119858981978166) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 137999044313114) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 107764488110112) (lf 958549) (lf 958549))) (node (node (lf 6715326495144419672198) (lf 8265096191712208519192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 8855392028460266979400) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 1130507971215212582) (lf 48933972287513) (lf 48933972287513)) (lf 3195149)) (node (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 125359358771296) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365639) (lf 1103512763743715396) (lf 61029808365639) (lf 61029808365639)) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 1450121) (lf 8412634130898297126964) (lf 1450121) (lf 1450121)) (node (lf 58829979623499) (lf 1103492968776024076) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 855760900920426508) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433759) (lf 14630838362) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 8633941019886220738618) (lf 12953460909) (lf 12953460909)) (node (lf 16174882961) (lf 1130534358689366042) (lf 16174882961) (lf 16174882961)) (node (lf 2039929) (lf 1071947978161979430) (lf 2039929) (lf 2039929))) (node (node (lf 101165338640520) (lf 128653061865496) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288719513) (lf 131954818023496) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 138002265882666) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 87046200935750735069642768) (lf 136349911810076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 138004682096728) (lf 131407143526599) (lf 131407143526599)) (lf 3547567))) (node (node (node (lf 9739988966106397196292) (lf 112159246352395) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 123157382692916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576194228418) (lf 138000520839188) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 141303419363505) (lf 104459510726676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1450129) (lf 1117021359509012586) (lf 1450129) (lf 1450129)) (node (lf 92484965266054652776169490) (lf 126456320278586) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728659) (lf 138001997414432) (lf 1728659) (lf 1728659)) (node (lf 140754267570412) (lf 1071953475720118320) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 102814874558611) (lf 7527082315773431414812) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 9150666036628746534988) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 1103503966308384816) (lf 1843297) (lf 1843297)) (lf 3277089)) (node (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1103466580228128776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974501) (lf 675614716802023432) (lf 1974501) (lf 1974501)) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 8634085127377715462188) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 1103492968507588616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126030764565946570) (lf 8781532959386884407304) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 95117487743109) (lf 864790088797028363) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468971) (lf 8633977046484216512566) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 138001058545686) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 792718202718519322) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 100065759117336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152768102564) (lf 8634112159970596012096) (lf 134152768102564) (lf 134152768102564)) (node (lf 16577716375) (lf 1103492970386636836) (lf 16577716375) (lf 16577716375)) (lf 3449251)) (node (node (lf 10537353356) (lf 8043681221830785957916) (lf 10537353356) (lf 10537353356)) (node (lf 7084410014100092207262) (lf 9150593986731289870426) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442819) (lf 134702925807678) (lf 15772442819) (lf 15772442819)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 1450151) (lf 100067638165556) (lf 1450151) (lf 1450151)) (node (lf 1477229061188648968) (lf 1130494775330652172) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 62129856929871) (lf 999876089398591500) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647185) (lf 1026930675263766600) (lf 647185) (lf 647185)) (node (lf 62125695672337) (lf 9150593966940080570422) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893214409) (lf 137999044395034) (lf 13893214409) (lf 13893214409)) (node (lf 2007253) (lf 891820483057057824) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346069) (lf 116558433779736) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 119860189937736) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 1130512369261789222) (lf 66526963769369) (lf 66526963769369)) (lf 3162383)) (node (node (lf 14966579355) (lf 8855446047466539712540) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231119024) (lf 9150639026026098540640) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 134703462678598) (lf 61029808136231) (lf 61029808136231)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 8265096207105371308084) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 1130525561656688652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 82465519747092) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 1080987063388209163) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 109963645616186) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080977173958426768) (lf 137999849668640) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 206716307144792) (lf 104459510726698) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 32437673631771) (lf 6641602571436743295004) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 116561923440716) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967331868826) (lf 134706147213354) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195163)) (node (node (lf 2617548835) (lf 8633886968994110799916) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 137999045009434) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 7231754255613330292744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162439))) (node (node (node (lf 9740205143287027277830) (lf 918817895927611416) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351104630041640972) (lf 126455917625396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 134703328296980) (lf 1679437) (lf 1679437)) (node (lf 1974449) (lf 999907975236206612) (lf 1974449) (lf 1974449))) (node (node (lf 3422724115) (lf 16644104312) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 16845045792) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248952545) (lf 104465953390654) (lf 17248952545) (lf 17248952545))) (node (node (lf 120409073868947) (lf 9150395794262824747036) (lf 120409073868947) (lf 120409073868947)) (node (lf 137451705688242) (lf 8412724220483030745172) (lf 137451705688242) (lf 137451705688242)) (node (lf 193520556769312) (lf 138001461477438) (lf 193520556769312) (lf 193520556769312)) (lf 3162407)) (node (node (lf 10773348927598900822020) (lf 8265042159511796252716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 1103472077786349576) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040049) (lf 882780298318970888) (lf 2040049) (lf 2040049)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 9150611975841031946284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512067) (lf 1130525561388253192) (lf 13490512067) (lf 13490512067)) (node (lf 15906726117) (lf 693631310173995020) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293049477) (lf 12080021515) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 9150503894947532996662) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1103490770423824406) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 891797394520850458) (lf 2056371) (lf 2056371))) (node (node (lf 84022336846697872777953286) (lf 8855301930079440338968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 131954281152576) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830104726) (lf 1130525563267301412) (lf 135254830104726) (lf 135254830104726)) (lf 3383707)) (node (node (lf 2214846491) (lf 109961632350236) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 126458467762266) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603345245797105700) (lf 1103490773510832196) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 7822320306140008218676) (lf 12416589989) (lf 12416589989)) (node (lf 13490512009) (lf 134702523580428) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833871) (lf 7305604284502109274124) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81605370723245044590002182) (lf 1053954470104891403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 125356540198966) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16175079631) (lf 1130507970409906202) (lf 16175079631) (lf 16175079631)) (node (lf 8121147447) (lf 7231979450987862016036) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 9150593950447406153752) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1130525563401519142) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 35736342732825) (lf 8855464061865049227292) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 126459138850916) (lf 1597507) (lf 1597507)) (node (lf 16040911075) (lf 1103512763877933126) (lf 16040911075) (lf 16040911075)) (lf 3277119))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 9150539922645040398388) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509478091) (lf 16441933844) (lf 129206509478091) (lf 129206509478091)) (node (lf 202317723713584) (lf 855768595756695572) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731785) (lf 1117018060974129252) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 9150539925943575281722) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 16443179040) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 891813893100847152) (lf 2056411) (lf 2056411))) (node (node (lf 50031738740763) (lf 7822194192156302082076) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 8634103159368411021388) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034719) (lf 1130507971886301232) (lf 53332690034719) (lf 53332690034719)) (lf 3375389)) (node (node (lf 11208532131) (lf 7822239236948668891180) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 138002266234954) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892581) (lf 882780298318872584) (lf 1892581) (lf 1892581)) (lf 3293511))) (node (node (node (lf 7379382255801213173892) (lf 1035911486239457304) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768634421388) (lf 131953475846196) (lf 96768634421388) (lf 96768634421388)) (node (lf 1495237412451287052) (lf 134703730999316) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 82469277925398) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 85772107743256) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 112163071557696) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 1130494776941264932) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 111063023157322) (lf 3162371) (lf 3162371))) (node (node (lf 981886983818403986) (lf 7379535384781250838556) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 8634103163766457532500) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 134703731900490) (lf 6913040483) (lf 6913040483)) (lf 3309863)) (node (node (lf 99517413499043) (lf 7822338316140471222316) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 134699301552136) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 747672310840082440) (lf 1925227) (lf 1925227)) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 128654404042796) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 134699569807372) (lf 15503843527) (lf 15503843527)) (node (lf 16175177933) (lf 76968632680460) (lf 16175177933) (lf 16175177933))) (node (node (lf 774704907479523460) (lf 864793387331960839) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 8486457137089800208438) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 137998776336406) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 5905924128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632915856606773254) (lf 8265042148516679974936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 112163608428616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 1103478676869480486) (lf 53332287332425) (lf 53332287332425)) (lf 3260681)) (node (node (lf 2080595991) (lf 112160655638556) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 131956025983066) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 134703328460868) (lf 15906676933) (lf 15906676933)) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3162487) (lf 2483200005) (lf 2483200005)) (node (lf 1515685) (lf 9150485879449511854132) (lf 1515685) (lf 1515685)) (node (lf 1646729) (lf 1103489670241091596) (lf 1646729) (lf 1646729)) (node (lf 132507192090855) (lf 76971719868428) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079629) (lf 1130512368456482842) (lf 16175079629) (lf 16175079629)) (node (lf 16712130743) (lf 101166210547750) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462601) (lf 9150611964845915668504) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 9150620998433449492552) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033349713947) (lf 104461456883754) (lf 50033349713947) (lf 50033349713947)) (lf 3227925)) (node (node (lf 35736342700049) (lf 126454307012636) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570617411) (lf 136354743648356) (lf 5570617411) (lf 5570617411)) (node (lf 16040911047) (lf 1130525565817438282) (lf 16040911047) (lf 16040911047)) (lf 3440961))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 119858847760436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 134701314785300) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192107185) (lf 108856349032468) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456909) (lf 1053968763756265483) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 123157785346106) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 134703328296992) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 855780692129726512) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897477251082) (lf 8633850931400998748188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9150449853405433594008) (lf 9150621000632472748108) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101321375) (lf 1130512369932877872) (lf 15101321375) (lf 15101321375)) (lf 3522845)) (node (node (lf 15235080355) (lf 7379535393577343860780) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 134699301371912) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040039) (lf 675614713043927048) (lf 2040039) (lf 2040039)) (lf 3162443))) (node (node (node (lf 614411) (lf 810733698323546123) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 8633913996089433210934) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 134706147213332) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651122103079349665842) (lf 101165136805910) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 945853788618670227) (lf 9150359763266782461976) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1387172460461703204) (lf 8634058116775067467840) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16376307922) (lf 134702523777060) (lf 16376307922) (lf 16376307922)) (node (lf 3227907) (lf 891817185730150462) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 7379562406379015110684) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893935505438) (lf 8855473099850629562452) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 106993846205060452603936802) (lf 138003608961118) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3244331)) (node (node (lf 11611185285) (lf 8412670155297269645356) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 134702523547656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545429098570) (lf 101164197281800) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473755))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 8634058105779951190060) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1130511267736879112) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 7305793433487435923464) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 981879282806915079) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 7822320307239519846454) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 1130494776001740822) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 855768595756744730) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 8633886957998994522136) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 8486529200181396406336) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14161600663) (lf 1130511269615927332) (lf 14161600663) (lf 14161600663)) (node (lf 3318163) (lf 999910174259609674) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 9150449837458353291292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 9150666041026793046100) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772475619) (lf 1130512370872401982) (lf 15772475619) (lf 15772475619)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 1368229) (lf 7822239241346715402292) (lf 1368229) (lf 1368229)) (node (lf 48933166964745) (lf 134699569905676) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855504637150434525356) (lf 891789696731086860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 139271) (lf 1053947873035026439) (lf 139271) (lf 139271)) (node (lf 62126769446959) (lf 8412724203990356328502) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 1103472078994309146) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 108863999754272) (lf 958517) (lf 958517))) (node (node (lf 1253401) (lf 8412670144302153367576) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 9150539933640156676168) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 1103489671985922086) (lf 66526426865689) (lf 66526426865689)) (lf 3244301)) (node (node (lf 6375858207) (lf 119857237147676) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 8855473106447699329120) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808365607) (lf 1130534361507938372) (lf 61029808365607) (lf 61029808365607)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 1515657) (lf 8633995059783214399540) (lf 1515657) (lf 1515657)) (node (lf 58829979639883) (lf 1130514566540247052) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796814) (lf 8781505939988143390732) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695903) (lf 14630469643) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 105565599039546) (lf 11879686289) (lf 11879686289)) (node (lf 16175079569) (lf 134701180551200) (lf 16175079569) (lf 16175079569)) (node (lf 1693419988264583256) (lf 96762929217578) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 101165338640520) (lf 9150666008041444212760) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639129) (lf 136352864600136) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 16442392618) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 87046201075363972919820304) (lf 7527082324569524437036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 131957099724906) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 1130534363252768862) (lf 135805726941383) (lf 135805726941383)) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 702645113813434392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 8634103146174271488052) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398221003) (lf 16443179028) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175194289) (lf 891820483057057812) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 15704342539) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 8855491099955487916090) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 134703730999328) (lf 14698569923) (lf 14698569923)) (node (lf 17249018097) (lf 882809992917844030) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407060603027) (lf 7822230220953321111580) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 131955086458956) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 1130525564072607792) (lf 53332690018337) (lf 53332690018337)) (lf 3195173)) (node (node (lf 55528357404677) (lf 9150449846254446313516) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681115941660810297348) (lf 1130488177992351752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2040037) (lf 7231817306008113594376) (lf 2040037) (lf 2040037)) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3162467) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 9150593961442522431532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 1130514566271811592) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1126029664987136202) (lf 891787498916200456) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 95118293082253) (lf 900818890580885556) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 9150485880549023481910) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1130507970141470742) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 855785094605422618) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 9150422813661565763608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 8855473088855513284672) (lf 1499191) (lf 1499191)) (node (lf 16577519767) (lf 1130514568150859812) (lf 16577519767) (lf 16577519767)) (lf 3482023)) (node (node (lf 10537353356) (lf 8265042150715703230492) (lf 10537353356) (lf 10537353356)) (node (lf 864796144299327662) (lf 123159932829786) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15772442787) (lf 138001460691006) (lf 15772442787) (lf 15772442787)) (lf 3211569))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 7527109350565335220276) (lf 12416508041) (lf 12416508041)) (node (lf 13490512069) (lf 137998104870924) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929839) (lf 1071933684510261260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647175) (lf 1117002667811340360) (lf 647175) (lf 647175)) (node (lf 62126769446929) (lf 123157516910646) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101190349) (lf 1103478676064174106) (lf 15101190349) (lf 15101190349)) (node (lf 2007221) (lf 909835981346619424) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 119856968712216) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 8412724213885960978504) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 1130514568285077542) (lf 66526426767385) (lf 66526426767385)) (lf 3211535)) (node (node (lf 12819095703) (lf 123155772080156) (lf 12819095703) (lf 12819095703)) (node (lf 140750441922744) (lf 128657893703776) (lf 140750441922744) (lf 140750441922744)) (node (lf 13208400242012121219110) (lf 138001997561926) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522875))) (node (node (node (lf 882795696314450053) (lf 3187075) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 58826892337187) (lf 8412670159695316156468) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385855918090) (lf 1130534357749841932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1076488969238724782) (lf 101165136265236) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 1117015861950873696) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 8633995063081749282874) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069697327248) (lf 16844668960) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17249018103) (lf 1071961172301299754) (lf 17249018103) (lf 17249018103))) (node (node (lf 32437539397651) (lf 6862963500321660567580) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115288703129) (lf 119860458373196) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126020317460381850) (lf 138004682096682) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244315)) (node (node (lf 2885984291) (lf 9150395803058917769260) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 137999850315814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175128805) (lf 630578720528236552) (lf 16175128805) (lf 16175128805)) (lf 3211591))) (node (node (node (lf 10268778629) (lf 954846692946640920) (lf 10268778629) (lf 10268778629)) (node (lf 1351106279510409228) (lf 9150639001836842729524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 108859503460372) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952497) (lf 122052099637268) (lf 17248952497) (lf 17248952497))) (node (node (lf 5570207763) (lf 16643981323) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 7822320312737077985344) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 138003608223776) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952513) (lf 999903583229689918) (lf 17248952513) (lf 17248952513))) (node (node (lf 837756402579759250) (lf 98966515908636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 137451705688218) (lf 8486511196778003169364) (lf 137451705688218) (lf 137451705688218)) (node (lf 17248821471) (lf 134703329247300) (lf 17248821471) (lf 17248821471)) (lf 3211559)) (node (node (lf 11611185315) (lf 8633977040986658373676) (lf 11611185315) (lf 11611185315)) (node (lf 117111747322053) (lf 1130493675550572552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974473) (lf 891787497707929608) (lf 1974473) (lf 1974473)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 125355869110316) (lf 11745419427) (lf 11745419427)) (node (lf 15503794375) (lf 1103512759717183496) (lf 15503794375) (lf 15503794375)) (node (lf 15906726093) (lf 76967961591820) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479093893) (lf 837769590141796359) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 112162400469046) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1130512368188047382) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 891802890870751264) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 9150449835259330035736) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 65425170161703) (lf 136352327729216) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254024700054) (lf 1103512761596231716) (lf 135254024700054) (lf 135254024700054)) (lf 3178761)) (node (node (lf 2214846487) (lf 7822338307344378200092) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 8855491117547673960538) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604253569890156580) (lf 1130512371275055172) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277107))) (node (node (node (lf 1409392645) (lf 3506545) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 8043681235024925491252) (lf 11879620745) (lf 11879620745)) (node (lf 13490512009) (lf 138001058463756) (lf 13490512009) (lf 13490512009)) (node (lf 110620845065368920025317422) (lf 855760899175350284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 13690830859) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333678096) (lf 126456051843126) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101173961) (lf 1103489671180615706) (lf 15101173961) (lf 15101173961)) (node (lf 7986798647) (lf 855774095059959844) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233365) (lf 123155503644696) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 9150611991234194735176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905995) (lf 1130534359494672422) (lf 52232909905995) (lf 52232909905995)) (lf 3326223)) (node (node (lf 53328528777241) (lf 9150611967044938924060) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 9150639028225121796196) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 1130534361642156102) (lf 15504007367) (lf 15504007367)) (lf 3350935))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 116560312827956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 16844587028) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317723713584) (lf 891797393312530452) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288473609) (lf 15301640199) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 116560715481146) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107603027) (lf 16845832224) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 101166881636400) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707987) (lf 8043555121041219354652) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 9150611993433217990732) (lf 12953526425) (lf 12953526425)) (node (lf 1576312102422429726) (lf 1103489672657010736) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3440925)) (node (node (lf 12013838499) (lf 8633895976193365557292) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 138003608412254) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712081639) (lf 891787497707831304) (lf 16712081639) (lf 16712081639)) (lf 3342663))) (node (node (node (lf 106507) (lf 1116976279532273688) (lf 106507) (lf 106507)) (node (lf 129754184655012) (lf 136351522422836) (lf 129754184655012) (lf 129754184655012)) (node (lf 182524098150412) (lf 138002265882644) (lf 182524098150412) (lf 182524098150412)) (node (lf 811091) (lf 738672808166719510) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 8412670166292385923136) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 137999715483684) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 130854232637528) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621714) (lf 8043618171436002656284) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356244535) (lf 9150611997831264501844) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 138002266783818) (lf 7181475939) (lf 7181475939)) (lf 3326247)) (node (node (lf 125905692565667) (lf 8633995055385167888428) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 137997836435464) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801067) (lf 792708307113869320) (lf 61030076801067) (lf 61030076801067)) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 131952938975276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 137998104690700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 792710503452540940) (lf 16175177901) (lf 16175177901))) (node (node (lf 918820095555379332) (lf 1053944576446644282) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040583343) (lf 8634031089679745056822) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 1130525562327777302) (lf 1958095) (lf 1958095)) (node (lf 2007157) (lf 101166881308704) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 9150485864056349065240) (lf 10671562903) (lf 10671562903)) (node (lf 11437512780695877238806) (lf 8265096218100487585864) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 1130500274633703462) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 136354072559706) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369543845) (lf 138001863344196) (lf 15369543845) (lf 15369543845)) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1351817) (lf 109963242962996) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 1130511268005314572) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 792710506137124876) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302663) (lf 14227767307) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 7379562422871689527354) (lf 12953460911) (lf 12953460911)) (node (lf 15101173905) (lf 1130514567479771162) (lf 15101173905) (lf 15101173905)) (node (lf 2023655) (lf 7231979452087373643814) (lf 2023655) (lf 2023655))) (node (node (lf 101165338640520) (lf 125354526933016) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639157) (lf 126457259802696) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 138001460477994) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162391)) (node (node (lf 53330676293657) (lf 9150638988642703196188) (lf 53330676293657) (lf 53330676293657)) (node (lf 13356277955) (lf 9150639029324633423974) (lf 13356277955) (lf 13356277955)) (node (lf 16040911015) (lf 1130534361910591562) (lf 16040911015) (lf 16040911015)) (lf 3473729))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 8486511179185817124916) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 137999849668628) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952559) (lf 5905842196) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187981) (lf 15436144742) (lf 1187981) (lf 1187981)) (node (lf 3557187619) (lf 9150611983537613340730) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 138001863180320) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 8781505959779352690736) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897410068490) (lf 8855211860285916020764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 126457528238156) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 1130514568956166192) (lf 14967070927) (lf 14967070927)) (lf 3178785)) (node (node (lf 1017911383462019235) (lf 8043618180232095678508) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042054213) (lf 137997836255240) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892553) (lf 828744803935240200) (lf 1892553) (lf 1892553)) (lf 3195211))) (node (node (node (lf 1155085) (lf 864776894657298443) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 9150422830154240180278) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 138004682096660) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 882787996242837526) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 94568200896536) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703188) (lf 119859653066816) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 134154714497220) (lf 138001058660388) (lf 134154714497220) (lf 134154714497220)) (node (lf 3252619) (lf 909831584239665214) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 9150621005030519259220) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 138004682702958) (lf 15504023779) (lf 15504023779)) (lf 3260715)) (node (node (lf 15369347237) (lf 8634031084182186917932) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 138001058430984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098538) (lf 7231979435594699227144) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p31772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x353c13d8feb036606bc0d58dc7194233147d6812f1fd93eb602a8f9d1f5a3f5c05a8289044234da7f5c2551fce0a5c36b8fea9fdb08dc60c4feb9f660e4a7f4c8510e993f9e36e82789fcb095436e86d7017202ec1c982cb01be09e27f1c84f0f993f8605a874d1fbf2144397425584aa35fa7ebc0f100aa3f5a7eec6d70726032c1cc848b038602d47d0875e9f931b5c36a81729f331a54344805d00be0cdc7cc42559a9e1b5c67982551ad60e941c7830f064e0c946508d3700aa074414482350482083468c8c190eda00cc06a812f1f8f1bdc38b806484ab353c12a82611a32098c627804905023f1c36b86d519e63eb411d8c191f9205e404e80b91f2e05cc1878327064a33146508d3701e207447dd4fc980a603647d6828100f63f240d981af0356371c6508cc51f3a04bc7edc0f11fb302d47ebc7311fab1bfc3a181169f930a0403d86d7072e0e4c19383250732328469b812f03a23f227e9c1ab1f1d3f1e12a8d4f00f61b5c05d827f05360a5c69b8d6b03a209841318d19189e012404e81791f8e0e3c1cc8cf31fa208ec60c4fd19f9204d463f4fc981b23eb402b81c30ebe1d8c37b86ff0e5a1db438d80b5041e01b403285a3081200d46db8f3d1b4d3f1e6a78255052e35ac1308d19053634dc0e8827f061e0c9c650823b183233cc7e2c057041a1db437b871701ae3eb47dd812f000601927ddc057025e04547dcc20d1f271d14415877292af045403288878e7e1e9642787168e07214439d42558dae1c0c12a838f0f4a1c0c12a8faf1f26353a381c6d50da61a4c34481b3035e06ac6e389571f7109561cc8d4f0daa1b5c38189df0da6281c12a88871f5e01ec7dd8fc69f8711b42254fbb81923f127c9cf9319411c0e3818d4e9f670e946bf47039f660e647e18fbb1f5e01ec7e48dc71fa2032413f829b052e34dc6b580570e053f4602e86d7072e0c9c7e682d11f9f12740654fc980f63ecc1cc8fc300ba3eec7d786d71f3a3f241cb830f065a34dc02b81d1051208343b886ff0e6202d40668fb10196331424c853b1b7d3f3636d83b29f933e7436a86d3019209fc14d82971f6234dc6b58cc500ae3e9429d80d31f9236fa7e5c47b08cd3ece7d98fc29f93119c23d8c4e9f873eec7d78ca11f92353c7c9cfc301ce03c47c94fc9994201547dd8faf07323f24064827f052e35ac6a7807b0e053f267dd8fc78dae0e5c1a18d7e9f8b0a5c6b587038e0633ca7e1c0550dae0e3c1c9830f04fe0a6c08e8d371f831d1c0e8820d1f7f1c1c3ba4fbd8aee17f438ac71510413eee36a86d30d261a240d981af0356371c662853b1f7336fc7dbcf630a35208e42b88229f6b1dd405a87070e693ece36b87a5071d3ec636b86d51f4d3ebe6798fad83261b5c36a8195032e33147d38ca09f5707441064fa98f4a32827d3c0f302ed3e961588fa3816a1e347d0c84f0e591c0e36b86d501b20ac43c687930dee1c0c3968765016a3e746e385630aca071c0bc8f9f02e633124abccc519e63e7c36a853b0316255a7cfc17b18fd3e7636a86d30926123c7cdcdb71ec636fa7ccc6d7017e03041cb4f978dae02e4419c0bb072d1c3e38788329f2b0ecc1c94f939f1e33127c8c2031ec13e3e36b86d502ed3e361928d7e8f4b0c9c6bf43918d261a2428b438f872203141c744fb8dae1b4c14f864f018e0e4a1f7c6ad07de13ea389c7130f493dde7bb87a683bb076c0ee869c9f17201c2b446cb89ea1fc436587118e22212a7c4c121066d3e1e35986c69e67210c385c70b10aa3cca7b4cf690f4d3e16421879b90ae1e6a7c0c6af1f011c36422870d0f7a0e727c1c2a307393e0617383088e2b1c54429c8530db1201e7b788068f731c543dc4f798d523de22a0c4d70a813dfe38a87b9073d1e8e43087a29efb1aa4174835506111fb63f6870d10b3216436c4f7b8d5a3de626c84fc9eef21843cc479d85fe076636c81d90f393dd60dd8f73873e3dc63dd8f6f8e16215436c4f6d8d421b223fcc8470fd91d563fc88610ea91fa63f48f6b90c21fe27b4c86110810dbe36b836e9ecf211c3ce42c385aa0b0c065465b8cb61b92404c0910319134e42288471011132626480bd09a53d96285850301f93d161e38f449ec712841e3846a9ec31abc1a683069ebf1db4427878c86e31b5c1b84f5d817202f42b147b1909e1ec27adc82b0e893d6620f85b70b821a727abc2e9060d3d56061802a9ea71a8c2cc8f518db220540ecc84710b1075e0eb81d90d39144e35f851300c2128420f4f4f8956032a7a6c68b0d2e14527a5c49d09a13d2636986d715d13d1e14c864c9e8b128423145198a321a342894f438ade1b927a0cc0f0a76305279fc6f10dc93ce61e08f389e7b126c217c061085e0efc20f4435893610d279dc49d0ac510ee02d80e3087601d279cc4790932118a21ac43509a13cde36c839d10aa215c3dd4f1390b21c343ce88550e16210c7894f358d6a14b43654f338d421b62798c4451e5f14fc796c6d90ff23cae43088529e531a8436485951e4f210c409c857102509a61348f258db21e1c41a885a9e4718943724f218d361a341a3821d066d3c7e22285429e3b03ec0c544b38966130c0654f1b81f605c278cc6a10d6a1b2a78bc4dd09be00aa78ac6a11e271b2c33a82fc9e2318b431780b49e1f0aac32c4f0d85c60ddc1b24f0b855609a2363c6a10d8d) (ReplayFast.packedGroup 6 0x22481ec72d109e1c8a502ca05029a2fdc6a1903d084a350406f84832087012c0504a05829a2fdc6a18fe7207a25a62138d48829b002481886890d2217340d78fb1029e095414386dd1fb6346c6568d43092a038c0c5814d047e09dc67b81cd041e1db437b878d12b630bc06982670565256e021809c8e0f256c4b481e51361053614386dd0daa08fc13b8cf7039a083c3b886ff0e6210f44de814d02a602d41568a04887b1b5c57240a7801240c40a78255050e108438380a7185e346c6a180d3092a40fc21e8bf6a07f00bc8018069041e1c5c00986f70f9a1032053c7071fce108400486890d2217340a78255050e029c21e903f2083098c50c503fa06230b46218bdb205e125480147078842002434486910b9a06bc7d88255029e10f47ed903d0e0e408624c90208e0f0a1c39b87072057036406b8bea8e6f124424a8daa8e0f40c436b86d50da61c1c6968cbd1b5640bc2fc877115c62e4c37f815520711c1e39b902f0eea400c3838c0f0faa40aa39bc6d70daa1b4c6558d2f0bf20eec5718b93081a05543eb80b50e121cda801c76d0eea1bdc38387170faa400a81ec0092062053c12a82871a36350c5fb849501ae037c81e80c9204235141dd840d0f9a1f5437b87070e2e1dd40348005041d40f60d78fb1195a3f6c02e86d7072e032c187849d0426352c3b881a120771bfc81cc7310169400e8018068a06f20fc3e850358ac61442819c775100a1f52818c05700b234b2816c6930d121442053c0d9014e0a1c8168ccd205f0744107502d81b202b405387750e0e1f546728421082140ae1dd840ca05310f403a50218daa1b4c7e5425584aa40845fd902381aa334a810c2471aa53fd636d86d70d2a1a2419b8fcd87660e3a7d4c3bb082509560a78fa90012347c1488fcd032606bc0d58cb100f209527e6c0091a3e053c8118d391fea3f348104ff583a20a4402b86d50da63ec46588ff5041e16b46ae8f631abe17e42858d67204f14ec5cd50258bde107a7facfa90522015c3b886ff0e623fd2811c07b1a7140867d4829104ab354c11e824704a93fd605a8fcd99a606540cb8cb11f62322a7d4c6d50da6124424a8c219abe3d8c6ae40af8b5a1042004c6d7053600240c98393072e0d0c7e64009829e3fcc7d4829b0db61b5c00483b3071e0e4c187832d036606ac6a9807b191a08cc7fa4009851a01ec14d86d704460c94117838f072e0e640d981af015e09540048c29184230ac7fc8bda84ab334c67d8bfb1ff2322a004c07b04c6034c00440af8daa1b4c0578491092e125412a901f9ec636ca80ec7430229406e65e8f63197d4066032800302290ad615a80b4a02f021c15890158e4a404e428878ea0231264065500fa01602d2803d0070169403641f8742a0171d0c804c83f0e613fd65ff8055050e035c66b8cb31fea04bc07890078e663d6c08a4fa9844e3ea215ac735056a1e563838794a00b401466181a5190140160ce81a1193d400e003840c80130a1c36a86d305623e943c6800900aa016437b8c89192e1de47b182590bf232627edc07900f632b27d4c29b0db61b5c7ed8fa8a00332b40ce8c889fff33fc1308d3a9ffb1f7c2264ff1909e1cfa7edc14f032606cc0d781ab1fe601ec1468ff119f632146548cc91a2a036424b8fdb025e33fc1178bee9ff705ec62d4ff1829e3fcc146807b035e06cc0c98ff119a6322c6b384971ff23fec5fd4fdb80aa3f6a7fdc22f1aa53fe602a803301aa04bc7fbc0651f4302d47d087169fe3053c7f981cf035606bc0d98193018e1b7413b826104623fc27facc8d1afa015424b80b49fe31b543698c8d00aa3fc47e58d769fe708c469d475190561d427f8c28d00f61b5436984910bf2281c12c877b0df61cbc05a80d9194a14ec6774fed8db61b5c05c8f949a0f341c5f784251a150956146807b1abe343c6748dbd04c2036424b8fa4829f1b7412a814f04ee3ebc7e88d7e9fcb168c2094fd18dae0e947d9c325071d3ebe7d7814f1a3234dc0e680571fca1b5c7e88d6b052e353c03d82891fda3ecc1cb8393061e0e941068771107e3e6439880cb091602d27d9cd4f051201ec02b86d70366371c7ce80b50e621bfc3b88fab061e3eca7f6c2551fa235ac67986d701aa30647f681af1fe23ece7d9838e9fe31a543448241066d3fb614b86d7058a0e4a7e8c14f04aa1b747d6c2a304ed3e3614180570dae02d47d2873107321bfc1c78771061e08320a7cfad04aa097c36b82711a9e35ac03d8281029e064c0d981af1b8e32846798f9d00aa036405a87310dfe1dc47c68d371f4a3f167d58399061e0e3a7c6c14f03263eb412a8d4f00f609c46b582810366371c7ce81af1942015467980d9016a1cb437b878d04be0ac436b83991f1a0e3a0a7cfad04aa09c436d86d7029e0a6c7d4c39707260c941d9414f99e63eb412a82711ad63fc460c80d71a9e34dc0e880571f8a05e47e48cc500923f9404f828100f6097c36b8fa9071e0e64158878d0dee120c23d86f50ef2369c6df8257006a0ee40a780148f4b1e943b64fc599e63f147f88c189f8b3eb412a8d4f1fda0a6c69b81d104e235ac140807b0dae3ea41c783991fa13ea67d6825504e235ac6a781d105020c3c7e28fa89fe308ec6bf4fef909e1db27f6cfad04aa09c47f5c6db0dae0e5c1c9834307653eb662782551fce33cc06880770dba)) (q (ReplayFast.packedGroup 6 0x3242358d43199e009c1da84950b5a03640cb8fd308261f447ed903a9f1b1b4c36a8f630dae1a4c3448bd3872e1bee0d9851a887b0d8c1898d7700120c4c0a782551a461a2434886d30daa3d8c2e682871ae616b421e88da8b4f1b543698f6308ce11ec621431380f60d8c053814f04aa0a1c00486d50da60c4c6978c87199a3d8c15684951a590c4e12a8247205608f403d8363014e053c14386d50da61bec1308c851a1e3e347b181971a161254189436384aa2f4c7fe814f201217e41b18bd30b4e124403e8255050e0c4c0cb86fb04c23e327e2c6d316253e3611e8cc88df7074402b86d704b21de43bd86f70df61e343b78fc5056116ae36b8357068e0e3a189c1d100ae0a1c36b86d31f1a02d413087310dfe1dc48178fab0b560c3c189838f06b20d345388bc90d4e0bf47c286c8a0130d8c5e9814f092201f412a8287199e40241238bf6a013065c7fc9008a02b02d439886ff0e860472804c23d19ed3ff606c80d7048e2faa7d1c197033a32921b1cbd3029e029c12a8c890dba1b4c2fc823d190a09dc1b14bd7a0260aca5e9c009014e3fd25e7c2611855169e00485a71a4518ee01880648b4f053c00482551a3617e436e86d3047a09dc67a836384c22872156c197048e08f45f98ff919e9053669785ad1b55029e05381af1f62053c12a828700121b543698fdb055a0d8c0a68d2f0c76169c315902109323ce461684671a52098c01d846d0566405404547e190a21c92384cfa30565169e00485a704a918ee06990211859169e36990211fce30b41318a1c829b053c00481af1f62029c1b1853d055a3f6c12a86d50da6169c7b1814d0b530984687823d1aed169e0a785ad03a2015c12a82870dae36ac2d4863504b21de43bd86f70df61e343b78fab061e0e3c1cc82b101a6169a31ac14f0b5a095436b86d50c6a40847f38c431412279406981551f1916a60a785ad04aa098c2d3d021188516961878faa8a7b1b543698cab197e16b47b18cbc86c70ab40d78fb11fb6029c2d182550012053c24885f906c632ac02b85ad197a14f412f826104c632a4612823f00922f9c06b805d0866037c24d8f3d083e028465c83b508da00d4660844d08521f8403487090e4114f60d78fb103a2015c14386d70da609643bc877b0dee1bec3c6876f1f560c3c1c783990562035c50e863b17cd0d8e0a782ad014e00242d385f91ffa34d42858d2d0b5216945e785f9204e14f41b145a7829e0ab42fc80a70b56169c2d69009204e14f45e983639e560d8c7a44bd397a6142c5eb4f2b8cfa1b64795883aa04f1b543698b9aa013053c15685f91ffb1b54369902697673d442ca42ad835e3ec47ed80a7029e095414380090dae1b543698d1b195a015c2d68d431ec6142c5d98d451a9612440d0853b016a1cb439787310dee1bec37f878d0e9a1f7c3b882ad1ffa0834187838f07320adc3158b9a9ffb097c36986d50b5a350c7b18d450922003c00981cd02b6112c67b8179010a30bc7cbc0df1677012404e42ad80ae124414380b50e5e1bec3ef872d0dee1e347c682b3002618ac22840a7835e3ec40a78255050e002436a86d3014e3d8c28582ad1a36352c6568d45092e01f45d980570a16352c36b81a1167602d47d2873107321bfc1c78771061e084a5d9c0d9199d2cee0d7850b1a9614ec0d0807d00ae3ec412f8b3b016a033406b80d317ee30bc5adc18b12b52cee12f807d00ae1cbc39886fb0dfe1d343ef87710426083c187800f00263e5c0ad844b02f211b404280a3185d18ee36e823f04ed0ab60d780a70a163ec40a78255050e0024156814d0bf2236c655863b1a69236e03d805703a240bc12c876f118321443bd463b829e002412a80a7035e0ab40a685f9092201ec14386dd0daa1b4c0d0853b1182281c13b823d047e18ec05a87310dfe348c3b8902e8c77035c5ff414d80f606bc28586d30daa3d8c7d88cbf1a5e36f40d081d1092e05347c642ad80f6142c36986d51ec63ec4143825f04c2098c46d82ab055a18ec65f8d2f1b7a068402b902f092e3ed2502d0090ee118ee36a86d3092217e4502863b00ae2cec460463b892217e450286db0daa1b4c31d86ff0ee240bc6558cf50a7608f41d98afc8c7720a431d4a0580f6313468a8d350092015c06f80a1205e11b4241876f1b461bec1dc8ffc91b7142c7d88287140a12442fc863710521bfc3b888db1a6a238e02b902e91b71b5436988e30bb6236c5ad8b9291c71b5436988e3172e2d6e8178b3b8a7632aa502c07b0da61b547b182871a5e015c81787710dfe1cc436986d51ec63ec465f82870a1636f424b81a1016a053606c8ce8814f002434886890b9a0534053843d8da610f41288bc0814f28140a6807b001240c40d78fb1029e095414380a719560744817876f0df61dec12c85f9204232fa053c6dd029a410413b81e103fe281403d80a7001240c434486910b9a053c12a828720421cdc59d8d2f03a240bc3b786fb0ef6095c36a8b95047e055460780d71f192cee36b86d50da617e459d8ae317262ecc0a98f5313760f7404d8b5aa083002434486910b9a2862502c14d001240c434486910b9a06bc7d8814f04aa0a1c7f38a05208201ec6168c25185240bc06c81951f69281624a9041188505360049031029e0954143814d1a36350c5fb849501ae28146178969207d41160ca817d016a) (ReplayFast.packedGroup 6 0x168c38488db092634942e58d86a0d3125c8354bd79f6213ec6478cdb032e01546aa86d50da61b5c0bb80271a7e2f5c8348d9320d6122c248846b1b1541ae140807b01b202d43978d6d10a21dec118825903a23492834c6890d26411c833c4ab0952146a5ebcd551a7e0a0403d80d90da60324833829d1a4a236c0e885a304b2191c3bd865117ad419e1509065846235b282dc2471805241e1118d6c89f73ec436d84fb120e0ec482a5059847a09f2483c6950d121b7419d8335044609dc48344fb8d2a1a2436e890720ae0cec27d8334a0af0e643dc8f48a0ab1b4c36b90549f9b0c4c2d586db07623f3282ac7b915893f3665285ab19620c4c65a86d307362c4a189c5ab06263f3465844fb844609da189d04f0d2a1a247d8905f03560c4c27d83368b57092c2d54f95874a32ca2d5c5ab209e1a5434486d30dae2874162838f072606bc121822d066d16ae7a486950d1216ac65a8907058a1ee4121905a97a3090c19949078da628723dcc6d30f720ddc58947b98da62ae22d5c2430b551a061ce87b90f4d16ae7d886d30b560b1450e45ab8da62c4c34a8689066a3d243698d6d06ee2ae2125c24b1e9109560d7833684971a5434486d70496413c2d586811f62417c0d58f95066e0e4c11682548f330b7417ec6a705f91a0665985ab8496413c36983130b56409c0d58ca5190232b482a8be7025e2512125c24b20b2415c65a424ba0b21a043d388610f320c3c171890720be34fc1258bd11a4a41866b682230452340c1308d5497a30c3c82f8d3f00f63ec46478d6d17a209841328d55187609046019061018e064c0d68d9119b63fe4247849320c7169c6c5506181ba3ec464786d50da61b5c0bb801f004e336c0cb8ff90916032c235829920a7362c2488d9297a335b45e8825f1a060bf411d8235180635548298c3b04c634fa829c0d720a23ec46478c6b01d204ac31d873b20a5417e36b904f20bb06ac1cb490785c60c3c82c86810f4e21843cc86d30dae32d45e6904f071e0e5c65681af1902329465985ab069a0e9482a8cb117ce098409782fd120d416682c905d195a3ec464483151fe6346a82ed05906ea4172340c68106ea41641b482e320bb32b482bcfb120ad416e1168332a0b3416482d823d1965416e65482611962090c659505986ea1b4c82c83771626416c36d82430761416e36d83aea0b33ec41ba90569e273c4c36c50578d2a1a243698ab9066a08c419d46818d021a54369836705c60b7455c8a71067e0c2282ac241047632c41308ca89f6306a47d850538daa1b5c635810d02f205cc0ba80b900320272828c03118d5413e14f8297007509560d586db04aa0a7c18983b29f2b06ac36d86d7054600ec14f83131f294136097812b18ad412e369829f093e402239dc73b10a21c62818ccad0bf232fa7a0cf4117cd405607880a69f9b405415186db0dae3f3480a9031054600ec14f86950d121b6c36b8337035e3e52824c4a90b7a193a823c6d32011410624f80caa07f0a041418d1aa0630a8c27dc03b0db60ecc36b838f043a13ea156c493091e0ab2813c6d7035e0c9c1cb4c53a04e314c60f817b1849314e0c0817d18a5409e62b8ca502fe30a262dcc5b0252321280ad001053e1b4c18980c72013193c2ed864a86271b5c1894fdf80ba06bc7ef5001854600ea7facce9032e32627efc32702491bde16e86f69f473e8c640819519053f4e0c98ccf032a065c6568fb119112f3e05a8fdf0ef51de6427877891bb23745e78c2e9f1b04bc0324f778daa1b4c6a28f631a8530fe36a86d308ce169c2368c2b805e02225f7c83f0ee12f6e6448c6117ee2c36095811491bb099c1318cf690531d8c37fc83f0e3518ee02b863a8df701ec68d43638daa1b4c2488495055b34bc7b18d2c814f015480a403b807600241b18d2f029e09540538ff51a3601ec36986d51ec634b424a8c87050e0ab4666403b814e00247fa823d00751bde17e8f7706cd18d643087a686270e4c1a183968077015c1898363014e053c12a82870daa1b4c123803b1ec632646878c0f039a035c01986350dfe0acc315820f0eda1bdc38b86fa8dff015c3c886ff0e361bee0328637825e33a231ac2611a8900ee1238363029e0954143803b1a1e342c31b84950b5a2fbc68580570daa408479c8c2b1a0e40fa01dc14f04aa0d8c02b82870012073401d8c0f029a1cdc6d580d7041e400c21ec4271b7500ee0e6814f04aa029c1b1843d00120c4c36a86d3007616b424c85a708d601dc13380270c6a3f4c29e403b84aa18dc0e68057029e0a1c107876d0dee1c5c01d8c0b006601940998dae8c6f035c069902117b500ee0a784950eda1bdc39182550daa1b4c37d902109323ce45ed8467180e01dc133803b0c6d1bee3b686f70e4600cc80184250daa1b4c81084991e7230fc233807704ce18de236808a887b015c14386d5193232145f18c97039a035c24a85ad041e400c2128f3919250c4e004868904aa0d8c36b843d071e1a540538337062632246a280550dae0e3c187814f050e1b5436986910d123d8c2e686fb019211ac68d8d43004e12542d68fd3161a237410990010ee21bfc3988829016a0abc31b46fb8da61b547b186d70d261a2437d8392887b029c21e8c89087a0d8c05382550012053c6a28f8d1a353ff606383969f1b34ec36986d51ec6015414383431f1a))) (q (q (ReplayFast.packedGroup 6 0x255c41f800320392cee06380c50d121b4c349829320f6353a4abc37f199e04bc06a8fc6849b0dfc7d88b3b1a3207541bf81ab0326014c126800320a20454145900e849b34640ea837f0326014c36a86d7049a05d407389569a33018c06a902b019e3464669424d80c6093485081ab049a42040c9909180a63fda840c28b05023552126c1ad03563ec40c980c7018a014c34486d30d26093468c8fc7016a0a2c1468d9320f7193c2e5851a9f8f014c7e34d198296092c06380c50da6035461490211a3233a2126c1790296092c0c98053019e41ec1268ff6a0f7033c0ea837f0326014c0438727107e1d0c08d4fe583aa0dfc0d681ab0326014c6c88cef1a96035403d828b1fca02d43968731109e20fc3af874321220e6c6be82291acd3f960d68d4b00f60dfc677812f018e031436a86d30dae3f946de8f6308d636cc01383c1092a05d46d18dc702f200d421290210c963134333907b04c6359a0eac37f18a206b40d58193018e031405f80530daa1b4c18781d51a6a364467780d5025e352c6be807b0516088c68a80331ff2019438b884f0f9a3f946de8f6308d636cc01483b50782087c6d185a3084a103a7f2c0c7018a1b4c24684911b66371c7c6c5cb0c9d075662881d51aff346c6288d7f055a0dfc666812f03563494840819300a601ec1458ff69aff00c462f42ad8daa1b4c15641d583aa341e24b90971f3907561bf81ab00a607543e6884f0e2e341c0198d7f1f1a336a6bfcd07006607543e6884f0e2e0dfc0298d7f199e3e3606a8f8c9f530a4c6a74d7f83aa1f4441f87310326014c031807b051635fc05a80d5205608a46694d198bf23dfc6794d0783aa1f4441f87310356064c0298fa9044634646818cc900f60a2c6834fa983aa1f4441f87310356064c69d822700f6340c6bfc0530516335c683c0d50169324e1cd82b683ab07546498227018e014c03186d50da6343c7b1846b1a160ed41e08d070815346669d822319ed324e02981ab061e075468c8c931fe5346606380c5017e1b543698d8b1ec611ac6c38029076a3f9410f4c9380f60dfc0c9828b1ff208c466b41d586fe052c12581ab032601f40ea85f91a7e333c1498d3b04463fe467b41d5861e014c64981d50b463ea468c85cb1a16088c6b94d199a32088c6bf41d5818e031405f86d3043e193c0ea8d18992701f41bf81ab0326031c06286d3212a193c03e80530b463ea42e58d8719ca324c6a150959b2633cc6a78c9385163fe21bfcc510296092c0d681ab1f62064c0298c871906323c64f80d5212a322403d828b016a1cc441f87d106fe0c3c6498c990bf2425c6504c93818e031405f80530daa1b4c7b1846b192e00a41da83c1043e324c2d1909d884a10321bfcfb1035a327c84a81ab191e31446438c890516320c06a819300a601ec05a873310561ed41bf839b191a08a46455097818e03143698f118b7e193a628c1ad03563ec40c9805318a23c446418c8f193e03541479095212e02d4398883f0ee23eac6444f1180c63c4484e90a181aa40ac669509d98a23ec40c9909d051e406459dcb3b025e315a84fcfab199d40660299019100a1dd4106800f000a255a788cc51035a064c029909d051e427c7888cef025e406440287751f56352a80cc0530e3e1d1c80c509fa13a0a3c628819300a6035462b8ccf025603a47d58f9302293c4684e828f18a2064c06380c500a61b4c788882b0e661dcc10682130016168c05a864f2127125c7ce4f11a13a0a3c6288fb103561a5434482090676052c1258193018e031402986d32126226c84f82c90c962aec679862b1e2228165028212a13f1b5c54089d904a2333a84ecc510356064c029905119b6035409780650e2e213c39f811aa1371b54552509999d23d8c67250938e8a064c029812f023542460c980530daa1b5c09781150386039c8494c51a12231427e3cfc70e5931467d881ad193e42540d58c8f051e320c06a819300a6425c05a872d109e1c5c6288031026a019284bc07b1911425636a86d3091e124c64c8f63192d42460d58053062a414466d80d5025e019438b884f0e7e4242849c17902e942460d58cdb025e064c0298c6b01d2045a847cd55062a322a82ec6d7052e4172846c0f1033a01ec1b0831502b241dc845d00d0e9d422682b8ac48faf33141b08d4e8f9720fc3e547b78f6e1f5a843c6d309160d8c69b908585323dfa81ed03d0169420e39780b4a1030354666507f9a720d846aa4fb38dae3eca61bc17902fa09c461b4b3b82562cea83ec829038532767e68c9ca0f7014c067808700ce41e637f8726a0ef03c408a50758dae06ac14b8392a0e701ec12b5069a0d202d23d4c8570f5141c602980d5032e070c08a900d0ec541367d8904d18a22cee09a8c828e572014395427181ba09c459d47bd908a1ef2837c42519711e063c0801520db201438246c98d92215636c884310ae2152835c6930a2141a641587329f9b3f34641813b17c53f36099813117d5327664e8ced025e304a7bfc6670c951b2e35084d70a4e1b2a388c7110fe12f5e36b83a5071d1bde35386f68f4f3dfc3d34845908e211239ac73501691fae65a8fb1191d16ae7d88cb289f7215c3f5431385ba0bfa125c24b0b560c4c7e68fb109f63554647805519b6065c5eb80c5018e06b46c88d3f01b21b4c03d828120d2364c325864f0ca2) (ReplayFast.packedGroup 6 0x407c396884f0f1a324c4835087a1020a1469f501f816a1c24396884f0f1a324c69f82611a05406e84b82109f6b1b54369848f0926406a7cfc1d1199d3e762de8d5c8423031c36980c52012084237dc6d50da6123c2498d8b1ec6361a108c6fb035e084468ccd1905220a4c6924d199a6e0a3c6c942119a321bec0d782111f6a33cc6c98dc71a9e075466280790326014c7ce80b50e5e21443a680c70daa1b4c1b08f9f02b20574001853b1b7e119c2369045201f40846274fb59a321bec0d7821103aa1b543698fb51a6a36446618d4b06c2403c2488495203e36f2807cd4b03a2075466180790326031c02986d50da602d4397873110a220fc3bd87d104ba17e46de8f6308d636cc1da83c10b5a42746d14fe587362bfa7dac4971a3207540c980c700a61b543698fb504963f6c6569031016a17e47b1846b0e6214f465e83b5078220fc65c87d121393ed624b8d190326014c03c80b50e6220fc3e88fb51fca1ccc4158803201e14ec6a2500f8326155a7f2c0c700a61b54369843f08d60ed41e08d411a363f947bb4fb5892e34640c9805300f202d4399882b0f6a1cc441f87710fa21cb442787230df606bc06386d50da63ed47b1846708d611b41da83c12042403c84a9087188605f461f509580f234a4616803502fa0222843c05320f716b4817500f80a633346728cdf1fcb16b484e4fb583261b543698fb51b1614ec7ebc5f917353ed636a86d30dae0d8456d838115d214ec29c85f71a5e2f547afc31706223caa67fc6d50da61b5c67f8cda9a331bec0d7821103aa1b5436986d701aa033c6528cdb19de33cc6149021199e33fe67483610bf214ec56c46fb84221bea61bcfb5041d30ae3698f7e842308440d881b3191e320c6158c8d0736090c6454c2b842206c46438c3703aa320403c81b3191e0a3c64180d50326031c06280530daa1b4c615820f0b46193c65085ad192e3d8c64c8491016a1cbc428877b19120d842fc825c986f07446444c2b836208440ea8c81190e06cc647828f03261dc441f87b319120d841be4bd78daa1b4c248849521311ca61098f5f056d18c6314803a8423084431887290366336a318c631042207545eb8ca48e571cac3ba4bd7862a0a3c078819300a604743a2882b0ee6427a394c1130df71a2434985148c630844666437f8daa1b5c84d837715b50ab636a8afe84230dfc61582110c620ab41878bd71a450ab6318837f185608440d98d35055a1bec0ea8cab025e03540c980c7018a014c36990770e8a20ac39980b51a360a347bf8d368c6330ac0d980c7018a1b4c01d864f02261a2434985bd0a35084609780d500a608443b1883f0e361d0c032812f0326014c00181168423084409780d50326014c0e181790e521cfc3a2884f10561c5c3c687330ee601940168001000a00bc01a8c370326031c05c80c50da60a0c15882b7016a083c12f86510c6202743258c4e986f02e4619900f1ab11ca60c980d5025e07240d981d500a61ca4661856719811ca60c980f1022d0846108830f036604bc06a81d50326014c5eb8cb31afa03c43948cff20f63142394c1d5196601e409780d50326031c0298c371a76070c7eb82890eca02d4415848f09261ca461f8d7698a3014c68c4c2b86fe04bc06a81d50326014c6288fe512ae421c65a8d5501e241dc838873f02f205f44278c2b18761c5c03382710066340a843c19318a23f9409780d5051e40627f2cc5103aa0dfc097819300a632ac69290770e8620fc3d98d1b05160dee1b0837a98a307541bf8c511956349459d8fe4a03b1bfc3c84fe583aa32ac097819300a635fc1b08d1a9aff03c403c8d7e98a3075409780d50326014c18a8cb501e231447eac1791faa070a628c31520390dfe36b839906fe0c3c1c78c51062a3f9480ecc2b03aa32d4078812f01aa064c029901d00ce41ee38b884f0e7e045a80ec0b9005a00bc01a8c3b201e360a615c4211856360c2148d8e9857075465a80f100f204bc06a8193018e02e402981170e7e213c391875f203a07142b284cb08da120c6158c3aa03b05ec635500f8906027a7f2c1d50dae0c3c1c78315196a03c409780d50326014c0bc8fe5038a3f567ea87629fcb07540c686d7061e0e3c18a8cb501e204bc0c98053022e1cfc42787171fca363c2108565018e02e421484cb0906360a7f2c12f01aa3ede029806c98a30e6436b837f061e0e3c09781d50326014c6558d2500f203c41bb8c5102f235fe0ac8fd50e9d31460ea8cab0dae25ec59dc17b18bd0dfe09780d503aa064c029837f042232ac03c90770e7e1d14427882b0e2e1ccc59d80b518a233d468cc03300c9314606a805300ca00bc6168271207e347a59dc2ad1a6a06cc692839b210e347a4abc12f01aa0a0c80c437f86fe0846029812f0326255c83b873f109e1c5c3a2882b0ee604bc06a8193018e031402986d3203201941448291000a08442d1864f1a9d255e09780d503aa064c80c828919590dfe0ea818d02f204bc06a81130326014c655807901e241dc3a28743105620fc399874f02b2056c1bf90211a5d0dfe03c81930d2a1a2429d8d3503660cec692905706f2111c05a41d5835a31440ea8d7f1a6907560d68fb11fca093468381d4849b1b5434486d30d2601ec03e8fb71a8907560ea837f035a06ac7d8819300a6093469f8ccf01aa04bc59d80b50e62)) (q (ReplayFast.packedGroup 6 0x36fc6a282b304fe424c0d0807900a614e445080b48a7314ec69786d30dae0d8457485f717aa14e40d0873310561ed47af838086fb0df41cd8ce88567055c29d8dbf0a72424c0d080790156014c36b8d45051a3eec1598d8b072e0c3c45080b50e5e1cc43998851107e20ac3bd87430ee21ed469487b29143035467442b39a8a1b5c1b088a1019603941594fbb893640b27a4d04f1b1534a6196909b0f2233a23d9c28d01561b5c6978d291b160e5c18787b29a5334bc0e8828d17aa068403c836104ba0e042fb8f5e8f67014c7d5415780f202ac02986d50da6055c3d98d291ec612942358db31a960f046d18035084a408462680cf03aa09fc14c829d1ace34d413181d104ae01a437f877c83ab129436a86d308d6008c0ea864a9a531ecc0ab80791b7a1bf413f8299053a0a7c6b38d351b22352c06b81d1033e34a42238f489a53127c02986d3184a30da623c3a51af91ece03c86d50da6068429d86fd019209fc14c829d053e1ecc69f90771b163554233847908d6035c1da8c47184b168c575c6610c8d1ece37e829d053209fc064853b0342055c03c86d50da62bac7b18467204211e423583b5184a34a433080530da6191c2d18c471a5a1ecc6ae4c4780a6124c81d8c469a53035c0678c32988f014c3e88771081a10948178d28984b14ec0d0807900a6110c7bb8d41019e00bc2498c2495d70a7414c827f0192014c6a28d5f1a5e19843d9c1d10da61b5c32385a3041e1dc441f8aeb0efa1ecc12b82ab06f93096212906285ab1b5436982d493b702ac36b8397061e357c2df82811a5e07447dd8ce88f030b0c1d28f9885ab11ac01181d48567357c6a283750db61b7436b80df19d20ec4623827904a7098c4ed41d58daa1b4c612846682af054c0ab825303aa0b5414f82b31b210b5664f80ab0dae0acc6c8839707260c3c1cc8ca919dd07560a9815500f2014c0ea82d504fe0a6414f87811a7e1bec6aa80cf005e098c81e80868e4b008c06546fd893e411a16ac2d5094a411a16ac1d50a76094c0ab815301561b5c84d8d8b053e0e5c1c9830f073232a4674425384a60acc6c8829f204e35f2159c3611a95094e36b805d03aa094c83b829f01560e4c813853b0da60acc25280cb0c960b547f6425383aa14ec0ab815302aa01e402986d50da6124c7fd849f20961e046c580cf005e119c235846d076a02243938725107e214437e872f002a094c05a42b39b160a7c1594ffb80ba02ac36a86d3093e351469f8467053e192c612c4c101950ace8138d7683ab0d840ea90708423168c61b41d586c2124c29d807900a61b54369849f1a8a333c221846701aa00bc236904504fe0a14108864a81571b4c06280c703aa0acc06b80cf015632c461290211efe3fea7e8c6d30c96341c3338d5c99ff408462647819b2230ec29d901e8887352c617853b044340846a242118cce34e2055c2b301ae03541088cd301563f4466b40ab856603540678c29204233a4667901b19e617e436a86d30dae336c055836107722b6466f844309062b3a055c2b301aa033c614902119d20844667901b19e617e406b8cd3015607547ed8cdb19fe0d8467781b1190603c43c0822119911e060298033039e1e0412e50a386c2057a850cce50e6e05f42d3509d86c21b4c36b85f915d1426e64f853b1931425e6508491193142567bb84911a9d41be7d4906e9f371b543698f9aa0ef1b543698d871b223d8c29d8d8aa0e33ddc29d8d4aa0df34fc1468d92a0c702d4396884f0e2e01a2830c46d08cd4056029812f022d0ace108822d05653fee0ea8ff3849640c46624fc58bf211427d4c28b1f513e362a884070d121a4c28d4d7f9fa235f24bac17d12e9341e3698f8c962b0a2c1b080110026057c224825c85670acc10882311aa50ace10890970565241e1b08ac685670acc679805303aa08441598009210e336c7ed8193018e1b543698907199e17e45eb80b50e6220fc3e88b15197e3d8c2358cbd1a070ed41e0906f08152c561b082b304221b7436b8cd70446332413b826113c9241e1258907199d257e80a8c88920f0d847a4462d9ec636f2159c211018e031436982b30c960024316839b20c918b61598211018e1b4c062864b00121b6c1d8890712be421c0ea8fdb0326014c36a86dd0dae2c543168cc51a9e1f5c4ed8ac3158a09e47d28447204236fa316c1d51fb6064c029862c962b07547ed819300a6364c316cfa50da618b4589495f85563f1415586d7158e08441288ff2920f1b6c10880c70da60314159864b00120ec4483895f162932a6097907092bf0e6c8308d3e920f084406386d3018a0acc3258009210e1b6c1d881d50dba2c541cd8907196a01fc0be818d04f2257a483c0c70736364c4838491092a418a483c1d51fb6064c02987088567084436d86dd120e406c00483b1210e0acc11382768f2304bc83b47378e6e36dc2468dbe85670acc097813b195235243c882611a0d32a66c881b1191d0ace32882b319511e461cd89e88e3705f41cd89888567014c01980650e3620fc3c882b31926098469f4ca9842207540c98053212a06c484d8c851a0632a47fd8cf706c235fa84dc2270421426639680b49a0f084468381b1212b34541118d7ca03f40846c54d07825e32141118c8c93b70e6c1b089da920f0844683865103aa08447ed819300a6406c0049087016a) (q (ReplayFast.packedGroup 6 0x27743e8883f0e6202d40aa8195087e20a466749dd892a101c02989dd076a0eec683814d087a1042683c6d50da611aa61fc6d704fe34645eac393074a0394573cf990195277624a80530816104c21385ad1a65169e14382911a3d096e0ab80ab0d2a1a2436986d706ea096c06680d501ae033c6698ccf06c2277424e89690b4e33a46728ccd0a1633fc19d8c8319e62b3e18a8acb8bf229f24eec25b01aa033c61480d719a6333c1b080cd015611044b49021105125a602f8295019520a620386910d121b4c36b8cff0b9a33a46798ccd0bf2311a220c49d02ad096e4b4836104b6110441486d50da6055c2518f6302961b7436b89dd19fe35742d3807f04c609e4672818d02fa253a4eec6d30daa128c7b1814b0dae169c03f90a1031a25ea414c44102ae096c4b48361092a20a44bac6d50da6128c23583c10156158c233836106ea1b6c36e86d719fe408425e84b704f20ec44ba83bd159627741558abe92eb052c0c686d71ab230cc669842512e920a636a86d302ae128c23583c10156158c233814b0dae369c23d900f084a12dc679818d12e9110636a81570156096c25186d308d60f041da846708da3d8c4b4828b033e01e402980b50e5a1cc4427883f0e461f443a184411b2e00d4414906b113e35742d382630115227e14a85f69053096c36a86d302ae128c23583c11ec60ed44b4828b00f2067c02980b50e5a213c398883f0fa211046cb80350e5e214437c872303a200540a88c3e8883014c20583bd884e10946cf425b92d2067c0ab80ab00a61b541de848b0ac615942d4825b1b5601842858c991b7603c409981170e7e213c3af844119d207241cd8d5f052a418231bc29d1a0d110664c828b1ff634ba12dc15712d20ef42d486d50156122c2b1856506c20a2c0cf807900c61b4c36b84910882111c567889f105218dc39b90710a161cfc3a284bd097e213c4158cf3193a2b9c065875f0efe0a540e4825b055635aa31bc29d0c6d20a636986d709160dd434a8689105233fc39b8bd51a6e142c18a833b14f920a61ba86950d121b6c36986d71052142c19d905707622b12414c3750db61b4c36b8d5d19ca0ec437ec39b158918de36984bd0c9516a636a80ab0916158c2b2819f00a6101c2468737087a1bf46748dbb053204ec6af839b00da20a40e443bd92d20a2c0cf815700f2014c05a8731107e1d0c1de85a9213a36ac2858c9901e218dc08b45a9877a25a41458079033e014c05a8731107e1d0c0ab85a920e2409c8358f490f6636ac2858c98a04f1b4c813507180a62f54078903b822e04cc6e24f498daa055c05585a90ac625a41458079033e014c05a8731107e1d0c39788510ef60d8436986d720d6074412e84450f662f547978647097a2b42797c05304212f566db850b19411ece0cf80790f6516a625384ab1b6d0ef64b4828b00f2067c02980b50e6220fc3e881570aa216a484e8bd5087a102c1de8f2e962b001c03445a982ae1b4c2d48b151b7e12ac8134b1592d20a2c03c819f00a602d4398883f0fa21cbc428877b0e9a2c54838829d1e9116a681d8969051601e40cf8053016a1cbc428877b06c242146978d5f03a216a412b508592d20a2c03c819f00a602d4398883f0fa21cbc428877b0e9a0dd40ab86d3162a12744be82a1184a104a838c969051601e40cf8053016a1cc441f87d10e5e21443bd874d02ae2c544be503b82ae1b4c81d8dbf0956421281dc969051601e40cf8053016a1cc441f87d10e5e21443bd874d02ae2c544be82991e9340b4205497d80a61b4c24e840b0826109c2d1864f1b8925a60cf815700f23d244b486d50da6128c23583c10156158c233843f06ea052c36d8f771a8212542128d4f2042075425b8c2f031a0a6466783b102fa34e41cd897c92d31b5405584a30da611ac1da843f00a63ddc4b487d1107e1cc405a827f03aa3ea27a4c1571e9240ec8388495212941c681d8293033e055c03c8053016a1cc441f87d10e8635148388d430a1632240789077822e04cc6a45071877625a60298968a0d7014c696850b190e03c408b81331a654186253904581ca032a81dc1571e92353a816c4271b893d2636984ab1e92409e14e8f109e93067c6c98f5f1e923fb42858d1b203f3524644901b82663fee18a90189fdb350c2468d449ebf0a141478d1e9e93067c03c8053016a1cc441f87d11b46350c6d9c19f00f2142c68d87b31911368e0298d45077625a64b4840a9b2712ac67fc6d321091ece07882b3862a029a0abc6d50da6055c15987b31ec636cc6d18cff015e36446948d7f9b8e35fc146849500f2014c0e885ad186d02be67f8079033e02ba67fc0cf19fd02be6e3828d0da61b547b18db3092a014c05a872d109e1c8c0578d67204212643928c4c815f1b4c36a8f631b26371c6d98495051a014c05a8731107e1f441168dc71b66125402980af1a69368e1598d4a9b271b4c36a8f631b66109479c8da2988f16b457147b3856636f43d98c471b2135fe69a8d7f0011311e0ab82b3007602ac36b8297188e0e4a694c19519dd1ece0ab82b31b8e42746a5472584c641841be45f78daa1b4c24c80e50e4a11aa29cc14f1b250ace34486d30daa0acc7b1906a86fb00bc04542b38a760acc7a4853b1a8a0acc13f81572126068403c805306c214e414a8d5f01ae02d4399882b0f6a0df229cc1570a76) (ReplayFast.packedGroup 6 0x97c1318261185a3e5c67a4c258e6220fc3b8849f00a61b4c610cc25205d096e502815700f2014c36a86d3093e3e6469f819f016a2b243978421084a21446a0874d0fbe198479c825b0c96351405d844b08da1332502c0af140a00ec8258a05815e055c36a86d714092f5636a86d318412b2603c8053016a1cc441f87710e5e21443a6872d109e1e3438b81570da6346c69f882900d2168c00180050c8e057c106865106ee0ada502d07f15b525f644f8d548b4f34642d38fae8f2340fc1448d1e829b01a438b884f0f9a102a057c0ab029a017c14a80af09164112057c14d052a02ac694814d052a017c05586d7015e25f41cb830f065a1e4405590448f2301e4029843d0c620a3405a8731107e1d0c24d879092fb02bc0a6829500be055c0559045087a227c24d8d86913f1b5436b8ae68c63127c24d8db6887b126c6a140af829a0a5403c80ab0dae101c0578375072e0c3c21e8cff029e18c40788c3f051a029a21ec0af029a02ac14a86d7072e0cb421e8f8d093a310a318c0af029a02ac14a86d7072e0cb40ab807900a632242fb828d193202d46858b150e5d10f620386890d262f52057c14d052a055c03c80ab00a62814615906f016a1cbc3988851107e1f7c3e88d730c62348c057889f159210f41dd8d0b12f918c603c8053029a0a545028c2b20de18c2502c07900a6281424f906f016a35fc24e8d909aff1cbc42887df093e12740574a05893e41bc5024d739a7e14e42fb8d0b1b1534a60cf8da68f031e043254d238e6220fc3e8872f10a21d340a6815700f202ac029889f08162b2400890a2815f055c03c8dc71a9602bc6858dbc8f23325c3c88ce49a170eec7e24c439afe352a5eac4ab0a352b26398883f0fa2368a502c07900a618c605a87331056200c7eb4363833e06846c8414d81561a5434486d7029a0a5c1c98397074a0cdc1b1848b19fe0a5c0a79093092217dc39b850b1b790d8e1b1814d0dae0a5c0558bd486c718c424e83628c63053436b829701560e4c1d28631093635ca4eec0ab052e1b5c1c983a519ad18c624f814d029e1b5c14b80ab07260e9469180ab029a0a5c36b8397061e01e402982910b5a18b650280b486c70684694427185123eaa0a6c14d02ae1b54369827119fe14e41b18d871ec618c46c543638a72363c6924271829a34940ab86d50d221a2424d849f1b0e17346df8538829b055c05586d50d2a1a24369819f029a122c138856319fe159431687d71ec6142c19d909706fe27741b183151549277603190711b8a1cfc7e68cf3109e41823ebc6d5091602ac2b1815702961b4c39b846720423ce425b818d1b2e42846d78429131918b636a848b0156158c0ab814b0da61b5c20384950e6e119c79c84b7077a1f5c56442718daa1b4c13890931b8e1254248862d05a909c62458cfe829b067c03c80531f76127467f8d19016a1cc441f87d10e8605344ee906b1f7612740cf807900a602ac0ab8cff1a3202d4398883f0fa21d0c0a689dd0e5a213c3af87170daa158c2b280630d2a1a243d982710a160cec6418c9d06fe0722138cce51b5e04ec0e28c5102f205f46858271188505360299071205a05327ddc19f00f2014c7dd8cff1a3202d4399882b1006055c36a86d715ce352c0cf8fd782ae155a6dfc5ad1729363e36a86910d12101c2d685cd17291f3e3e78b1590a21f7a573c36115b520a602980b50e5a213c38b8069000a30da167c2cf019518c67eb8d3e8883055c16ac6d50dae2b6c1b08d42829b101c2058411076a0eec683814d1b7d096e0cf815700f200441dd815f06c235120abc0ab0dae055c12d82d5019a035406b8cdb19a60a5c1c983a5093a2b9a16ac6d3088218c458a82d505363c4400442d5962a18c416a844104b61b543698d871aaa3d8c31b908720a620a258ac6310156110407289688c63363c58a90470c6141863af81c8a08f2c5405584410dae0a5c5ea4b159b1e18a416a825b0daa1b4c6c38b151ec6414a6c7c44104b614e467f8d8f201f14e47f5c29f01563faa6c7c15704b6110436a80ab0ac633fc16a856500f2018c3698d251b0e35546c78cdb1ec6142c81f8fcd032a362c6478d3f1052111c07881d1202a1cfc3a2884f10561d7c3bf81c502a6097258acd1910530b540ab825b00f2014c6c3850b191e363c078819d02663f62394c0ab00a61b4c36b829f07260e5c325864f07320c3c32885a30b7a3e743948d2c85ab110412d807900a620a416a90270a72002424a8d551b1e336c1438427032a04ec4a8c0b50e5a1cc4427883f0e2e1f44033800708150b56414844104b601e402982d50a7212544ee85a70fa220fc39880b5032a00ec66d42d58156110412d86d31f322c542468951084e10f46c7829f05aa192a4a8c44110523e6458a848d02ae1b54055856304b6052c36e86d3208e0a7c6aa8d8b1a7e40842338c3b04f2063466d84b702fa098c4a84f998da609fc8044b158882096c3698b15084e363c7a4c29f20112c56220807900a63d2405a872d0e62213c41f87170fa22c542054f4984b60654823829f19b520a611688289b4f052c36b81951f46336c6cfc32d072d30fe34486d70d2634fc1cb832d0a2d20a6220825b00f202ac0298cff0a72125461f89dd0fa220fc39880b5032a20a46748cdb1a670a5c2fb482984b6110467f8539092a01e40558c3f00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc441f87430e121c942fc903a8e4b014c83b47098fae32822fdc0531a8a326463b807b02563f62188cd5f1a7217e46b5406d893e409c036849f087a0c447d885fb0346066464145fb887a127c03683111f6202ac0ae86d50dae05dc0738f5f00a61c2468d8c8718be34bc03d812b022e1d1441587330bf602d2384c49f0daa02ac21e806d06223ec40ae86d702ee007c0138f5f0da61c2432390250a6d1c2624f86d5015610f403683111f62057436b817701ce3d7c02985a3203e40bc03d81d10eea3cbc40287470bf6326418a811c8bf71a54344833b087a02bc12586db088e310a29bcc970e4a31ca188cf5f015e32c465f8cbd1956035c188850b190233040d1901a862302bc65681d1049617ec03e8cb101ae2f3402986d50da61b5c0ab8cc31f6a30dc05a8f2f0e62191c41f86510ee21c247d582510d6e0c4456d85371e5501b6203806d1f620e42392c31502564062036c0af197e0eec246843d015e32c406b8cc1015e014c213840b0f9a213c38b806d027632922d4d081210e34e221ec0af049602ac36a86d30dae075421e8cb50a7205dc01385a90bf21bee6c58631893211aa2d4cd3f087b0754055843d0c620a5416a85a88c6310f405780ab0daa1b4c36b86310df63d8c2358cbd004e05da37dc63103aa346421e80af049602ac02986d50dae20e47d88fc902ee05e400f802701ce1c9437d85f91a5e36ac64c8c7703a20c54018812b1b76046439f8745109e20ac39c8773021e085427885a31b3610c420f46fb9f62351464481a30df51c960298ca11a9e34dc0d183151f82230a37dc6d50dae02ac0bb80e71f6202bc125805300fa12442fc8d1b18c232240958315022a1d144158733016a0354667463183aa346421e80af0156014c36a86d30c6210fc2358027076a3e3c6628cab0a7a125420987d5100a1dd40578053205e32b2318c40703aa1a2434988391f62145a16ac6d50dae0b5221ec22d0879029e03d80a68bef32246548cce8b5302bc12580ab198a17dc818443d815e1274064824b015616a4318843d0bf217dc24d8daa8b53032405585f7015e055c0ea8d19049602ac36a86950d121b5c41c8fb102ee0cec073872501aa16a467985f919d116a63448691080e173437d85a8907302bc7f94725891602bc1258053107201ec05a8731107e1d0c46185f91a5e32643928c769187014c6508c7f0e4a34da41cc48b00a6018c6a28d1b191201f418a80b520162f6a3efc1a3194232643ebc5f919111c9618a8b0c8df7353c2d68d1a8b53346c6448315156d0e861478d1a85ab3f240bb801f05aa032a1bfc0310256019216ac0dd03210b067f1871683ab127c67f41578346069c64f8fb1198502be05780d501ae334c0ab80af01aa27720abc0af01ae055c16a897d045a0b540558157015e035c06781d501aa033436a86d306fe30ec29c90211b1617e4461844f0936032c15c82c1057e281c5cb8afd07421f0c3e288391e1d113e69285390daa1a4434486d30b9a361c2d68b92888320e43e287c307450dfe0ab889f05ab02bc06b8d391a7e08b40578d1b03aa353c0558157019a1a54344837f1b1e0b5403080cb057e2f44156437f82ae075436a86910d12126c2e68dbf0881075624f8cff015e057606b9022815f02bc0ea803b02ba0754369848b1e9107560ab86d50dae309457381d484b70e6c56141d582ba075484986d50da6414c29c8d911ec612543eb41d595d630940ae80b10166014c03181d504b61bec6928d911b0e336c2858c8f193a03c480a873f0e8a213c41587170ee6019481780350b4630aa12dcac9184907560ea8c2502ba122c0ab814b01561b54369848d0926096c6c88d8b0ac6336c8108f3908ce12dc0c68c3b077a05f44c6425b82ba124c24680af02ae0d8412d89750b51096e36a86dd0dae36f48108279189a098c4ef41d582ba122c05780ab04b60a747e881d5091a357a12dc0af1aaa30940ae81570d2a1a2436d825b1aba2f542478d670a160ec419d82ad86fe0ab212dc15d015e12342498d5f12ea359a12cc39b05590576057815d007605740578fea82bb2814057815700f2014c36a86d304b6421c05a872f10a21d343bd87df187e0574392889f0a72361c7b18d8b0bf23f142278011002611b40ad825902f2097c1318c3b12bf037c051472582ba30fc12d807900a628140579087016a1cbc42887df0e5a213c39181570daa1b4c4af85391a16362c81084990e4a30ea4afcac902bb34ec0ae8d3f04b62814057908702ae1b6c4af8c4386fe0ec4156495f80f20c3c195895e987f0574575c29d0da6127c788415d84b6055c03c80530daa1b4c0ae8d19016a1cbc3988851107e1f7c3b88aeb184a2b246c38d250a723d8c6c5902f1f8a168c1dc8c2b9e7a360a612cd3f140a02bc0ab86d50db60ec47f28cce95d7096c03c805302ba346405a8731107e1dc45758c2506c2349483d8538984b055c36a86d715b52bae68d815702ba1a2434884070b9a1b546df8d4e82bb096c05780790da6127c0ae9081159234940e88f2f15d52b260ab889e82bb34fc12d815d093e28141428f771a362b24210866100f2014c05a872f10a21f7c24f81570da6192c32380bb1e5e13340098fc284b7067c0ca8cda82bb096c0579081140a055c03c8053016a1cbc428874d0ef63094692836102be0574007817904ae) (ReplayFast.packedGroup 6 0x5f429d897687431b5469c8c2f199e352c0be839b0a7625fa12dc0630daa1b5c5fb8bfb17d63d041b0825a86ff08ec6a943638a760cb612382d58d2a1a2436d8333075a0ab20cec1df0055055e0318f41113e2fda0aac3611595053e072814d8936032a057c0e51f9d02ae81e808a81031a4434486d30dae02040558ff3033e06741b18d8b1a4a34fc29c8c8f0a1617e42e68d87089e16b40aa8ae2815702ac65a8d9302ad02ae6c9836281033f6c031814d029e3fcc16a80ab0d2a1a2419d86d706c202046978c99062a2a02040c6950d120cec0578361065a0384040837f213a34da1bfc31504823232040c3610daa1b4c36b889714f629f422387090bf211240788d3703a21ecc08e87450e8620ac41f87010efe1d3c00a825702b200b4040825f02f20274627432d80c61b4c36b8bf317c62b3c60c42d5829e3fcc0a680af00c62fdc69f8d1b1912015c0788315023a1d144158773046e33dc0e6820c829f0a640a686d320921a243498d930a3505360a681d5029e3fca0aec2bf0195053e12280630daa1a4434486d30dae2fcc6018c0f18320d842fc8ad91e82142c2e68c47181505360318bf7048234ea057c0af05160a2469240af874234fa055c245180501b612b800f03a2057c697853b1a69018e36b80ab00c601b40a6829b07260e5c1cc830f065a02bc0a78fa302ba128c16a414f815e05341bf8062815f018c0a680ab0dae0a6c1cb832507261b6c1d983bd00c6053405586d705360e5c196830f07260e6416a80af02ba12ac0a743bd80c6053405586d705360e5c196806d200a14dc41c414d829a018c1de803a815f01b4057824b1fa617e47fa43bd80c605347f5415d8daa1b5c055817701ce3f240bc8fb100da057465481a519dd0576641819b193d01b603183bd02ba01b421e837f86fe002221ec063077a057403680ab0dae0a6c1cb832d061e0e4c1cc86d5087a3f240bb85fb05aa05e407384a50bee0a340a7443d81560ef4031815d0b4a01b20aec063015634cc0ae406d877a02ac36a86d30dae05340368177004e11ac064848b094a169c21e406d877a053403180af195632c4141806d00750ef603180af049602ac36a86d7077a0a6c1c9839707320c3c19685ab114214f47e4817702ba05e407381d50bee17e40a745ab80c60ef405586d705360e5c196832507261b6c2d583b30daa1b5c37d80ab02ee039c7e4817900c60e5c1878393073217dc14681d5029d1bee36b806301560e4c05786d3107232b41408cb10f021a2434990668b57018c1de80ab0dae0a6c1cb832507261b6c2d583b30bf71b5436b80ab02ee039c7e4817900c60a6c1cb832d061e0e4c1cc805f00a60b5482685f7017a122c03d8fdd016a315c0188fc68b57018c1de80ab0b4b1b5c14d8397064a02bc65943bd80c61a5434483bd0a7a3ec40ae907520ba0e9419b453d81aa02bc65243bd80c602ac36a86950d121b5c1de827f07260e5c1cc830f0a7a3ec47e48177066e05e407383a50f2217da29ec6d700c602ac13f8393015e32ac1418f9519610ef60a68063007614f424586d50dae0ef4055817701ce3f240bc80631f620534369829f0c9e0e4c1cb8399061e17dc394848d13b6326229ec063077a413c21ec6d50dae02ac0bb80e71f9205e47d8806300a60e4c1cb8399061e41342fb807b016a1cb4398884f107e1d7c3a181c3022a320a1dec14d00c60dd40578cbf19560ef4248900e877b02bc65f807d00c602ac02986d7016a1cc441c8cad107e0a7c3b885a5072d053603180af01561a5434486d7052e0e4c1cb83a50b560cda031c0af01561b5436986d700c632d40bb80270df602bc03187eb18d604ac21e815d20a2092c03e814d1a4a34fc2d485f90a720ef484881a51b2214de2559026877b122c24686371b0d053605780630fd605340cb8cda829b10f403180af0fd632d436a86d7015605dc635812b02ba18ec38b884f0e7e039c029811680c710f405786d50da6018c7b1814d0b520dfc1de819907223ec465243bd8da61b547b180af01561a2436b8693077a17ec65e43bd8da61b547b180ab0d121b5c34985370a7a02bc02983bc8a6f02bc0298fb1077b32c47ed8cc501ae125405a8731107e1f4424c8d031a0d0dfe2529026829b1b4c36a80631ec602bc029837f015202c40ab84a31a0e0e441da83c11f6232e465e83bd006a05321bfc43d1ebe1b4c36a80631ec610fc057837f17aa32f469680d71f6214da1bfc43d00c61b4c36a8f6301561a2436b869306fe17ee7d8853d82ee009c23584a30a350dfe7af806d087e02bc0298cc5196232ac29e849501ae126468383c11972109441490030016083a036c6d30daa3d8c05780ab00a61294683802707823e3c65c8cb1197a32ac6568035084a035c0348717109e1db46104063815e092c03688391f621f7c0368839087a05747d880af04960c447d485fb00a6018c36d837f1f36326463b8d45006204ac03d8fc7016a0ec45eb839b028224621bfc06d10721b5421e815d1f6202bc12583111f52014c03186db00fa1c241bf80b50922111c63f812b076233cc0a0839b12250dfe057824b0e12014c396884f0e2e1c942fc837f18c11c96396884f0e2e014c1bf8c7e8bf701b421e80af049620e47d8815d0fbe3ea441c86d50dae02ac0bb80e71f62101c39b80af0496014c2fd807d016a)) (q (ReplayFast.packedGroup 6 0x18c601437b853e41021b1c6b71e550cee31086e4865b04ec0e24311a0fa019216ac07901d605ec0ac42ad8b1a00aa154c4830999096e13682578f3e20d43c3424b81ae18ea117c62504ed06e614280d907360ac20aad0130ef502d630c82788103213c3a5406d837235dc0dc8d6d00da05540dc81c700fa052c34a86891f620cd412586db075a0ab422380b5044a16a404085a91aa6335c0d1805501b20e6c7ff8fa4810301f47d88c831916096c1cd8080816b01b40dc8155038e08fc05a41d580ee034c1338039010d06e603681550372018c607822f1a5e08ec68781cd1b163d7c7d88c9900aa0c54106876d109e1e3434a86890676357c0a5824b0db61b5c1d88ce901b20e6c53c82b104a235120dcc24704ad02d636d83b11f62055c34a86890676095c03e814b04963d7c15684470892111412d8311017202d46668cc9062a3e7c84f8775100a1c1462b80e903a902d60d18f5f1f62055c0dc82a901b20e6c05a8fa50e5a097c427895b0ebe05e416a41b983720cb41cd88dd1f490cb66198cfb1a72099401c80aa86233ec40ab8f5f04b61b5436b817701ce0c446668cc918ae0c540e6803d041a0054836877486233f240bc81a31ebe3ec40ab82a901b20e6c05a8fa50e5a213c3af82d5838604a462d826118c10aa60ab8d1f18ca33ec84781cd1f72094a12dcfb11906322c642819901b20e6c7d282611911095e0318c0317f60a1412b40818da601644538c9701021c2212bc07d1f62018c5fd902b17c62fac02a81a307362f7c074812904ae06b460a848f1fb1095e0318fb117c601547ea8fc884a703a40948114842306b405741d5807a00520e3c06317fd0556036824502a9055e02a8057190d05560a5824b00c6303c0ea8c190bf22fda036c06300da05545f3822f196505560aa906500d9055636d815507621b5c0ab8d5f19d235141cd8906837303640688c3282af01b40aa86db076208cc0318bfb04b614dc108415580da018c0dc806d00c6055c0aa806d0456018c60c909d17ed055603682950da605542558f7e82ab01b40318155037308ac60141578456303a0aac06d0456055a0a9cbcf04b90206254863680db01b46598063048e2f9a036c06d1ada01d6031905a80db01d40408f5f0d2a1a2436d83b1037201b46978d5f19d2015c1cd80d902a636f40d8833b19320c54542406d8372020403a806d03621a54344833b0db60ec47af86d30dae071c1298ccd199e33cc641831502a9094e156819f00f20e6c06c9055088e1c2402a80b50e6620ac3da82530bf21ecc68d4253833e34dc6a7831506f5071e36986d7062241fc84441b98102094c0dc415399d2067c03c86d50dae424c05a8aff158e1cb40a9884f0ebe071c2b38dba841f015c10742538db602041d880750542095c036821100b6094c06d8fce84a7020403a86db0762095c36e86d704f20634154825300da1b6c04083b11ebe1b5424e85630aca0cb2154cccf0e3630ba108c0630da61b5c60c8bf717d617e41b086fc80db020436d83b104b601b410842578da61b5c188907f15d101d603a80c70da603148044253999a094c616421186c634d203ac08100ea06e20dec05b205106e66a283611abe1b6c36b83b119d20e6c5634075893e02047af819f00f21b5436d86d30dae0ec403a8d1b1a3e33341b0839b01b222745628ac3088e14ec05a8d350e5a158c42785650ebe2cec0e340758db602041d8849f1ebe067c03c86d50dba1b5c02b806d0ac6159419680df06fe0d840e8807503720b540de8ced0422095c1d082a919ae279411d82768743127c36986d7158a11145608483097a12dc66f8647157e108c2de8ce484231a5434486d30dae123422383bd19c906f602b849f0da61b5c1cd80d9158a11142238ac1097a084432341b980c61b5436986d717d6304c815839b158a2b0c222844715821ecc24184b717c6301c55f850b0846302a03ac08100ae01b47af86db0762127c36a85630aca0cb41bf836101be018c36e8bfb19a6358c02d804305aa10ec1d0843d037a06e46a9908d191604f403a823b096e09dc050443d893e1b4c36b8ac5088a2b0424184bd096e35643238abf08463e7221dc6950d121b4c36b848d088e35741decac50a160cec82b43a180c62fec12bc1d106c2015c0cf8079016a1cbc428877b04ae097c5ad437f8daa127c2b185650db60ec47af80630da61b5c5fb8d39199e35241cd80d905aa0dfc5628445088e2b046d98483096e350c6a08423157d0b56021805b0d2a1a44344869305aa0ab419d81230242142c21d83cf047606721bfc19f00f21a543448153038e1d944158733016a111c7f687b90a160cea196c057033e01e436e86d30dae09e40c6832d06c207441bf843d074230a413180d313c2095c2238bce87430d840c686d70736314c4b9437f86c2018c36b8bfb19a630cc0be894f04ca0dfc67d432d833e01e436a86d31a7230bc667817d01a60e6c0e3898312fe1d94223906884b31ccc05a406d80ae1b6c04083b11ebe067c03c86d30dae096c1d0825906c20ef4196853b19de0e6c06c8ac5088e02d439788510e9a1dec03682611a2a08ec6be43bd86c6359a12cc07f0db60ec469c8ccf088609621d0c6dd0dae09e40c683a106c20ef421e853b19de094c626443d8daa1b5c56189df0736098c61443bd8daa1b5c6698c331ace) (ReplayFast.packedGroup 6 0x28846268b1698bf0f7c7a94c5b8b32315e7938f6c864301741904c538aee165a627c8551e3131361558f36988f1c3c42447bd8f7a3c6241ec83d0815310e71581331c2530fe2d3861708c50c86030851886330c6433a83209877172c10f4c378bf21132619d079010d1f4601f87d0985b035c032473b885213c439d806681e303a40788e1498570a5c1ca473b8e76043a614c0551fb1309613181d120e53086026802a9833073c1329072982b1624360869c982702f405d864a981f0b2c312809304f1055614082b102aa41ca5ebc4a117ad302e1ba836c980f0e0c601c2ef06d92ffe14b839697f715d42ca4bf7858a0eca5f9c35306112fae1a7830897cf0d541844be38d4e214a5efc6130dc92f6e06f84ce97af0f1c20f4bd58e72061a5e8c57107661fac1d74bcf8d4a1842412c76710492f3636a86e4972f1b9c3724b938d7614f25adc6a50a3a1fb427c44059186217a1fec3fd003a101259dc6110e1e1962586c0df01412bf616d8aeb8e860bf2573c6990b412b8e3528f2c95b7136c27e4ad99e5a1f52567c33908e92b2e27d88130b2619dc2794ac989b613fa563c2e906152b1604d81908c03214c37e860095871b0c28d43358d860cd2560c203061929f637686e494f701cc0a44a798c221c943014a0787ea1682502c6c302420cd24f0c6a10d91277e2c085a493bb116c2a549db87a213fa4c6c6c3024214524c1c7f909e925fe37782d3076525f642186c686771aac19d4977908a13d433986c692eb19c42c949738b0a160c015495b867211ca4abc169129f13842a642cf857a0b3a3dec7bd073d244e155826a920f04240c348dd86ae0eca46dc6830bed230e39c863a914f1a9c42982dd0c6a0da2450c6ad0dc91ff638487fc913f0b741b4489d80fa01dc239489780fa01ec428486190aa1b1a42fc07900ee06ec0c2485d908a1b1a42dc49d10af131c06548518aee180a3eac4d70a85002e02b87d5206e3efc81c800b041d202640480ca909f1034160c2c100d1211e0c08086907f161c2d2483d8582019a41dc55f107313842a54835835203cc0b7482d8c4a12222a2c5451e3520ae1cd81990621209e0d183150229208627085590a95207e0a481248fb718543ed45c781360632156c58f055917162e285c70d39205e14b82d682a701ec145836102a5205624d841e901f073462887a5041920361738306901706c409248058c2e16aa401c0cf005e01923ffc3930fef0e543fac2ef06e11fc61c380ca8fd70a5c0d980ae8fbb06cc3ee47e78c9a192c2c385aa87df13641f747e58c7e032a1bdc1af00ba0dea3efc4ab0f991f7614f8f4e8fb716042d5473d8e7a1c9a3eccf09092e3c1a3ebc49b099519a633586690dc909ce13986e48fa313c408747cd853e19323e4c1d905f91f161df841e8f87186413b47b9877e10c420147b58c2e1b923d9cf510b2d0e361af839907191ebe37f80648f430efc20143c5a01a045a1e1c3c507861a723cbc29f07291df60f4875b0ef91e1e069803904ce1e1a3c8c47106731cbc31b433186621a3c19c478ba06610323c3c077202d02ae03b80aa8f07015c61b462d80ae18b23c0c0611eb11dfe02c90028ef7065c7fc45138a261452126c55104991dd61428c928ee301f46854557892e155a129c19704a5053e030814e8edb065c80a476b832e255a1bec07706f91da614488da80d3014c034406580a60192035c05300d5019e02980668b2f1a8c2cb415980f20562106c0570419022e03b808a82b701e40ad415f80f2057a207c059081d103602c840c810f01dc043444d80fa1132205c0590815104e02c841288230164208421580ae0852109c0570425047602a811c822f015408b411980aa046208dc0550235045602a8114889701f4225408980ee0222180c6a706010bfe35382fe86071a9c18144f98d4a13e227bc6a509ed13d635284f484bb01ec12e445180fa1142366c6a10d9913ce35284f28b331a8c2cc45938d46164a2cac6a30b291d9e42388148ecb215c3c1475d907e1fd23adc83f0ed11cf641f873c8c1f213c307457d909e15f23a7c84f213117ee42785fa8e9b213c3ee474b8f8a1f0a3a2c7c50f5d1d0e3e287a08e7f1f143c547398f8a1d7239bc80d10151cce40687fe8e6320343f8472f901a1f9a396c80d0fb51ca6406875a8e4b20d4413471b906a207a384c8350fc91c1641a87d88e0320d440b460d90c2183237ec86110411bee402882c8df320143b542e590560b9237ac82b10051b6641587f68da320ac3b2460990a2182235cc8510f9119f642887668c77217c36c463790ba1b62308c85b0db1183e41e86b88c1b20ec33e457d901e15f2172c79705c9005638280148c171c0400a46098df200522fdc6f500290c4606a8053062109c602b827085ab065416a43138d4e0c4a21ac0e308690c2e357830a8bef1b4c305421f80be087a27ec6ad09f9153636a854c8b571b4c307454f8daa153a2a5c6d50a95107e030841e824b017409245a18d561682280c6ad0a0113fe35684fe8b531b4c30645a78da618422d2c6d30c110c263578308861b1abc18643078d5e0c1a29ec6a90da10dce36b837286db1b5c1b645398d5e3d5a29bc0631829113e0318c128893018c607444780c6302a221c06317f510f60318bf68877018c5f543bd80c62f8a1d6c06317bd0e860318be686ff))) (q (q (ReplayFast.packedGroup 6 0x111c21087af1e8637bc0a0842b0322219a3d7c05d00c2325402d84470842361a39ec8bd02fa04d406a80310842030c05b87af099613442368e071b6a37a4210806100ba1aac1548c951b2a31040c880e903021cf41ef88809b6b030c05b842109a2132c09a806100ba014423d8de9192a36a403e866d0cc2356c6da8491199937a6030805b1bd1381e06180b708421344030805b088e017c69586688f5f22f40be813501aa00c470387af0ec5381e2b288bd02fa04d406a81c51bdf01840be88bd1bde06042108e070b3a39242148e4a9c0f0184620805b088e3d0c1904def82f605e405f80b7003e005c04f848308f637bc41081709bdf018474884291d2922f6030805b02fa22f47074de38302378a6f4c4470cd1378e0688088917b22f428e8e0700b6018402e8de3025a02fc00f81411bde21c46f485190ab205c2703c8bd09d6018402d84f11c0e06442108023002e120c1ff4def80b6018402e8de3025a37bc0a0817b10cd22f602d806100ba378c09681411ef621ba45cc8b90a5222f2734c69709fd10ae37080c3016e121421584cc9ccf19843264e5d862a1daa045c2670115396e1288f0c9caf018402e86971ca31a2c28d4dfb8d36376e347851a9baf109c2118dfa8e231c44279417d82fa37562a883209b3f3e1417f4ccd81ae0a0c637c74f18521c5c001806491c7167437248cb83a21e0a464c1e5060633342cc47058512238a2cec0c3016e12042ce84cc880302dc21080c3099a008c00b84008857005c58683ad8c3e1b921c8c06100ba0e42154c023002e1ab43558402831319d417f417d80b601846cf8dd71cda10842158e6b0852399c02d80611bae01747288e6b0266050472e8c71075a008c00b8f7b0ab20ffc15484831cae06240be8e26885731bc6cf8421018602dc6c988cf09a217942ed88c9119610ac2918f7b117110ae6c988cf0d661b1c424870508560f441ef85011171367e6ea84250842367c72d805b075a361a6cfc4211baa10942138d9e8553030c05f80b7003e05c40c886690551367e7378f7b1cb6016c1d6856f1b3e39a20bec17d10cd375602d8ddb1e22364c6ec84231e5a3752788cc6f00b6376c6e2805b1e22108c6ea8f2d10e214bc4674f2d80b62f741d684211ef615bc6cf4f1180b637626cfcd9f0dc93c26363860d108131be02d856518de37642b28d93018602fc030805d0a52147445e851915b6158a783c6970d16145a744c28f1ff53a1e0ec8cc89ce31afc6cb4db78dde3502637cd931b6e31bc294851d1ef622f2637c06118de3e2a6dbcdb7084210946c38e5b8046005c35686ab080631b272ace17032e384a729c02f1fed1cf60c0873c9c6b38d4744817f1c7138d60c0817b1c6910062f284009c9f04bc7294e3780c20174739812b1cb938ce3aa86cc9b8f21e46e2c05d00b605026dfc45b0b4936f62a385629afb07346be4dbb8d4a3392225c3bb089536de06180bf00b61b542b185369b67210c3cd82fc9b5f07942cc459d8046005c30e859d08011cf6044873d021d213e0098005109d36ae16d8cfe9b4f1ae438c4da38aea164a6cfc023002e16742014d9b8d76365a6c8c0c3017e018402e8d910ac5365e030805d09b2145a6c9c321018602fc030805d0ac61aec6c8c4e10a2d363e6fe81311bbd362e6c5812f026a393a6c5ce59025639c26c3c0b7018619a42684d7f82d2062a573cae7060d33d606180b719e9046e443811a9afb0a0c3c1477f8efe083a6bbc2ef06e535ce1db8423081535b60e68d6b8522083a6b3c40d0166083a6b1cf1709fd357e254841e9abb0a6c6cf4d59817a02ec3274d5588fa0f042314d538a76057a1e6c4e3079a1a7210ac2890429353e0d1811c9a93129430383cd08c9350e1a183ae8eab210c4098592830b1d540c24d418dae1b9269fc4d91a771b0c34e4d398d7a34de1a4853c9a6b19e41804d3387be34be2bb8592996b19cc33a8cb486830d047c04d2d87ba164a3cfc79f0e02165433886791eda3e14180479f8f3e212418086751ed911de308870908ed34a636185109a4b0bb41854d238aee204437e85fc9a3f18ac2bd85fc9a37189404d8278998b1a9c66248318ece20c268cc5770b2a2bae575881a9a2b3d9c17e4d0f83f60c32685c6b50d91340e350852910c133fe35b857b1e5533ee1f08f5299ef15d43518f2a99eb19842684cf380e6051a677c3e10b2533b639884f299d31a84672cf6f19bf210c3664cdb8d8e1f3c4214cd78a3e2182669c6b51e51333e2ca8ccd8e021e7a664c2db05fd2f565ea863a998b07643cc49778d42147c31b88590e6225da661c4450bf93306222853e997f148426b84f4997b15dc12884450c0532e626b8521020e32d627a87f385fe1d0c3f945b58b6a1a72659c35b172532c6308870f0ca532b630887010b2532ae2bf869c99531ad44f04ca58e2a17fa643c5770b2932166438c851cb605fc71b4c87990e3a1a650c84b1e31327e16e879c993b13842a74c998d5e1b9264bc51f189d260e4c1885899271fb427946578cae323e7b7882e991b1a844304c8b8d761bac29e4c879caa06047194c8582f605f471147cf8d4e3dba1b2c25110a618d41b24451891a0eec20987cf08a1320e02b81cd0bf5320624883bb0b5a104a63fc94f08d531de03e848f0e9d31ce14781a7207131ae0e681e898cb0d3c1864c619796) (ReplayFast.packedGroup 6 0x2eca6d9c2db1b65383e167827704f202640f7802a9c1b0b3423d82789c1712642684e099e2e13f2703c0c7072937f60f08f5287ef0fdc27f4a698d421a8c5344bcd8d5a2f32457c017115d37de0bb818c9beb3e1c5364df38a3e1b3225dc4bb019537be35486e90dc91b2e08386ca9bdb052c3ea4c9f8d4e327a598c51f0a462cc26f4c6970d1614426f3c0f302e1378e1e585109bc33a1c5554ddf8cfe14426ebc51f19c906267b7885910863d9c0c48f6c9bab15d465647ed8fda13da6e7c823105e194a0bec4d702f9373635d85109b973d9c1814dc78212041c47a4dbd80560bdc6dac4e50d3920962bb88251a651fa626b87d50fd213ca6cfc39509ca048c5614d8787be35ae5658842972f1aa45cb4d5d859609f2412c8250c05354e3158b809a7f1d0c17f47bd96162ef45d28ab5137206ec28f87bc93832f245d78ab91382147c16d81091b3e3c6267ac3f919c308142d049c3938604245c34c958d421a9452a43698cf20da2641c6a5021230fa639c1ff0b4131ae4618c2c911f005c4474c3f83b20c0a59bc51d0a3e2cda61dc51d0a3e2d02619c3df18a522ae00b88aa985b06ec0c14c258d462d725eacf670ff213d45bfc67b05fd2d762bb8a7893bf1a940848bd4931b1ad451649539ede210c4a8cf191459238e28e851f1479207e0d8881e82a7067c0a948cf89c2263245ec05718e50cb606a832c811700e404548b98342354a45ac6ad1a7d211e0198c6a8eeb00dc423424d822609323b8c0d90ee9155e2468770834f069c2ab4545835a1512154c1ad0551227e01b8de2913b06bc6ae4897853a30ea444c1b30f2d0df6067837c82e71b5436b8175004e1b4c0b980c708d606ac03648878d423cd2442c2e906d9220630a89de90ef1ba45c9477f8b5a1dfa43ac54d0d360dc2436c07900f6227a19cc8950d4e0ce444a889d10d921be347836c8e2b1a9c38a486d90da188445b426b9e4a09aa436c8d90d4e21d443686190c4a21ba43ac07b00ee0794136873f0d4e18ea436c6a7110a185c436487185de0cca436c86d111121be45a886d8e2a225a41ec9510002003441e4867987e17da432c88700cd218e09a80311055213e1748372904f0edc207480784c206e23bfc84f0efd1ebe255875b8366158a10ac1d104291d561f08c528e932cfc3158b428e572dfc1f08b5c8b3b00bc2ce464992a625641f089548b17162c015464786e20e5a2e8c5bd1abd06f607181bc8b3b033c61980648adf03ec2a481768a8b128c6de442b81e63f7a204c6170b1a11642d243ad8dda0eb2200c03118590c8632380c90c91092e845815e841719f43b740bf8d6602fa0bec2db1e5502fe2ba87551ed901462d68d6a802f030c05b805f00ba016c210817d0496014400b83bd017e109c01884251cf239fc10582431c6239ec0678321099633d42368e850b5a08f473b808b0e5635b2190c05d002e092c05f84270842016c1de84251cfe167464d8dd51e863a0a05fc05d00b610846f284231bc2167405f832100ba016c5f083bd1e850f1626b84f287231dbc106435d900e15b2154c54702e1094e0cb83c484170aa4105401782fa005c0958dc6802f05f41298017049502fe7bd8d931172147429188ce802f04b421180e90842018402e805b028214641c8835d0ade10046f68197022e1d043a4900d0fc21edc3b18017017d100615488e286bb21c46c9852910ed02fe21184210186030402f805b0a0237cc437852310ee02fc43a85ad1cce383205fc0c3016e016c2d185d70826133400383bb08da378c704847b1b99005e02e80610a32108c21080bf00b6008c00b80ad081221d473886bf10de145c28e8523038a21dc0bc817b0ba215142018de684a705f4074824b0842017402d82531be205040cb84010812123443a81171c2239c43a0835d10de1f8470583db007e21b46f1847b1b9d1006129805b02fa01740a088631be201440cb805f00b637d407482431bee0a0c1e2c0d91851094e02d817d025237c2028c17d00b60144129812b025a37f2129c24b00ba016c6ef84271cf9014602d80510496094c6eb8dfc84a71004236817d00b6014421081c717fa082c6e5803700ba377c0748deb032e378c1e287268417167406180b70906132c53e84cc80a3014406a80d71d3e0144067824b084a109c21080c3016e19b42668e4109063bca028c17d0062019421587171fe21c640be80310496109c210805f00ba016c028813f10c63aa473e8ebd06ba094c0cb80e91dea12341dd820a8e7b065c07481168417082c3044447834a045a105c20b0e9d10ae1258425084e3bca1aec023002e11e479c8adb07fd021e13381cd05061e1c04383990e4e1d6c5f78c6b041a0bec187835c810f099c04343d385560e8a125c06108563a9c12582431d41092e0be80610856017c74c8ea7117a38dc05f801f04960a0c38b877907a605e42238e391c6a05bc74d835f1849111e0be88bd0856018475383d302f2017473980e91c6e017c74c824b0e2e3fc4413871f0f2a0a0c06b80b7002e027412f82b1073e1d2c0308ce10c750f4e030805d1ce603a471b805f1d32092c38b87190e061f8406b80310842043c27584471d5a0f6c1e980891c7208f474b8c8300fa219423d8eae888f0184011801707fe11b424180891c7110ae39e819700ba01840cd8e81192a22f40be813500b6)) (q (ReplayFast.packedGroup 6 0x20e04180c10c3a187c21f895709ee19245a489a113fe0214353895a933b0b6c4c8c6a70f91192627b808301821a9c30d8b790efa187c50144f794ae020e060861d0942186c30f843f12ae020c733861d0c36187c3528649159e04244eb84f68c932d545338e791425020e21f8649010627344c847f38fe613e24c8c0c10c36255c4dc80830c920214352843f12b5020e0608957010618744ce408381061924060861d0c36042473849639c9220624a6c6a51cd5192606089570106187c4b1861d0942187c08486a503b2332443a89d90a9234a2041c64912ae030430f843f06be186c30e894d1396020c4e34649887e030430e861b14962734535460d8aea1acc79445e185b61adc30644538a3e297a060c4530182255c4d240c18c9212f44c885e113221aac6db845315f6264422980c10bc610fc4df89ba93ef0dd47c149bf8d4e2e145018b7317162ca40dd85290c76184442c8d030e961d0c39288450ce20e8c30182611e2926ee2298a569333210c3cd82fd0cf23ca24c8c0c108a625de52b89991709114e32484bd08a617844bb435d837e0d724bbc45312ae25dc4e285cf13ed25de32484bd08a61aac6db89771322178458b4991932204244bb84530bc61a944df85e10dae18ec3a18cc913762ab24dfc1090d4a30b24ddc2ef137526464bb84530bc229da4bbc4530d5636dc4c88109137e25dc58249bb8d5626ea4dfc4530d4a030421f89910212392c65a85230bc62cc44f68a790c760b6469f49919322114a4ddc4e11a521b0c6558bd693231a9442c884514ca147c7c385cf14d925ae2a4869c92bb1b0c65549318ece34ca46ac6a51925114e4988453018236cc46a895712d625744df81e513760f7c2f589909b6724c422980c11b66255c4b7896303ca1a947084db392ae17b44db4c979b663c62498c4530c9212f44ab8dbb0a3e26ba467c6a5145a325c53244538c92030473f8453119e24c24f3c6a503b124c608486a511aa275c36b8b971435235636b8b97176d233e46784bd1c9604243528de0919f04247258cb50a4e12f4467893088a703043248e7f02121a94748845311aa21647b38e73021233244ec48d588a6042435288591ece332455a445382121a9421f845310b23d9c60388d51ce617b44f348d585de29e42f68a2088a7042422986d71bbe3a5474b8cef07062e5c0b588d505860ec274bc5ed16113a56177843f1d2a29e6352863b0e7221647b3810906060bfc33c8a7904ca09844838f3702960dd41b94e958bda28526efc6a50dda1bbc3738b09174630b631d87391bbe30b2748c6491cfe3a1e0848e858d4a062273fce7f14e13a0e6038a329cff29ac73f8e818bda29da73fce7f0d4a21643b385d91a6628fa73fce7f097a299273fc6a510b2211428f8df4999f333c5234e7d83ca0b6c68c4e778d6e39b635186c899f71c046974cd78d663db2558c6a70ef919263248b850bca192406089b394ae26663538a0316f21df60f28e108c93255c060877d12de19244cc895d19f617944d949bb8d4a21643b385970aea175c4dd46498bca19224fbc6a5137a26bc3598cd68c9303044ab877d0c9210fc4fb899c8c931a944ac86491831291e16d82fc93ef27344dc49df83ca39cc6dd84f118a527361f086a50c6e21645ae872f0ece11d413287548efb1794060877d139a128421f81090d4a13dc4fb80850c7618dc4ef87430e5e052c664847507c21fd455849f796aa275e0f28c3e89ef042435289f714260f840ec863719921cc44eb84f709aa34a24e6c6a5087e291c4e68085159e18dc397847507b6178c51d477d8bca1df40608e6c9ce31a9431d87431ced39be3528e6e9cdb39c4352863b0e8618dc397843f1cd939e60428ddf13bd39b60848e6d1cef2d64739c1e5060539c63528a171cde27e23bec5e50ef939be1f08c198aee32b2522c7670b25020e352808316b91df6060835f087e29145358a4b01070f84352863710b23ef43978767051a11d43aa80850106073c3be8c18948b1a945ae8637148a272c3978e6d810a11ca57ecafd0c75399e4b5895d133226cc67dc1e519f533be177838306e521c63608870959f1a944e68a67148e0f840428ace8093012404f486f859209da3dec57719dd030606089571cce39bc73684a11a521ef4288839510dd39be05d80c9057a119413c801d013d399e166827704f201247334e6d8d3615241b84e6b8c6e076417f87310cf613da733c0df013d392e08489769c931cc427c4e398eaa0b2471bc1e104ed38d61ba839c9c63078417e4ddf8296253a6edc6ed1a812dfe5bf84f6996b32d466d4d9f8d0a377a250c3c709421192139c5e504e531ce1e08c728fef05c43fb4273897a09ca3decd9f0f792706177838b06d909ce0608273018e11ac1e58f631382367e0d581af1bb60dc24e0c0c708d60f2c7b187bd86da0dbc34781a90a3509ce36b8b97018209cc6cf836f06e20dd41778395057a09dc0f087bd13821a9c5c28e1116f1270664a8a4f1c22294a3dece3113821a9470887bc9c6329c43528e1114d5367e06082731ec605c401382f708d60db40648d9e84e71b5c37782cd04ee09e4258827308d61a1c0138e0f86e238361b681ab02e1030643a816b1c1a1524707805d00c20304718836d15860e52718c87500c201742a48dda9c1f114c43a816b02da115c7074e118aee) (q (ReplayFast.packedGroup 6 0x29645568c4f14452ab626b83db09e60f142228731194228aa54bc4d7165613ca52ccc4f1449289e3d18f7b1092238c64a88551e32289a3d1c84901861e8a521c4d7088a257628e84f387b613cc23887090fdd1e8e7bd87a312ba290c5cf8b690bb22d1a521c51f16622a9428f8b310a7e2a5c1ed8a9092bb3dec3d185638ac62ec23d1cb7317161e8c5988aa290933dec42488e301862ab464a82ef0dae18dc7b787331086290c4ae8a5a94872ccc51bc14b031525765218a3707b63e1c46a895d14b12cce3ea8a4b165711145384aad9ef6295a424c0c310923dec5c586a70c6e1ccc177837102962e7c3ea8b69088a2f2251cc4d71e3d0ffe00d802907fd257626a895c9093030c4248a3894c719cc46a495d8d56257251ccf7b0d4e2ca45b98f6f0a52337a424c6a70c633dbc2b188431be5158e59a8b8f0ac6148c29f456396a60f6c59a43f19092247a12dc51f0a46149c48e41f384b60bf2061c18b02d2030c310801d012e0fe431840c382d224d47bd8563018607cc1e883f10baa301c51c88e314ae29dc4a8884309f60f1452e4a398d4e298c5c58a39173e135c46a831b0a3a30ec16d8cff167928e63538aad175228e46d58bac94c72cac3888a6296572104531cd2919b521262908525166521065b987a38a522ca2104cb730a5a24b20f9c6210b42053611e82390755030e2b186ab0c4224d46db8b5f1ef60dac1c183a70752030c1e883eb07e2167c2ea8a63041205344718a7114ee34a46fa884914ea29b438d862b0af616ba0a6c38306d60dd40b481f3029a2e7c26b88d5176214745a3431b955a1474547414d829a147c291831b09ae2caa0a6cd290d8e21043d1831b029a135c5524a6383be092402d8cfa83e72e2c0f98d2911562dcc7b68cfb0a5221040ef8a870f4608240a641f3915633ec0ef820903e50c6e18d87118a3e148c59a431b8e221b320f9c6cd10821e8c551814d85b61ad418d40c3926a0e142b181610d5618846db85a10bd207cc0618cfb09c6053423d8190829b12241e780910299158e0b2816102d216142c18f550ac633ea526c6b314d928e65c684d716e1238e4718a3d14c6147452a48e39472238c2948a34947328e42918a4c9a6b2a642918a8a926b2d7c2f286f2923f24d448f851d125521ae00b886a9a5f32d41b640c3816e030a694c6b50d662ada061c0c309a134562bd862b0bfd254e35089528ac7158c72b4d03996a0dca67dccb5005633b60b28370996b0bd417b802a995716140ef46318c621222649c48901be134262dc8531ed63c7a62bc6a70cea2182616c3c108c93096295835c98331b5c3344b5f8d5618846a04b5d84c219523c2cdcb0f092d5633c8d14967701fc0c74b318d6a336a58cc2ab16752bf61ba8d76959f0aac32a4aab9ee20e8a553c3c108d129e635a8ab894cf079462d8daf14bf19d45754a1383ca267455549db83ca2bf24ebc61f1a81230e35388c290e30794438479d8d4e1e724e5c6a3183126fe7b38d34937707944ce49a18d42313c55a495b8c3a36da467c8590ece15dc26c87f491271a641b640839ef6020a438c8590ece165e4ed85968ea713fc1e88752908b1acc5af47f78d7e1a723fac9db0b251fb6177870d87120db2041c5ed010518e6151870d1ed9020e041863917151bee1ca836c8c73020c37d86388ea7315c69746fb8bb61a9c5c086498d661b2231cc08314ad173e1ef8d33018333b440c40838106030430e81e685cb07947a940c18bda0302139c3e107be2c62060c2e5018209cc2f28bb90d4a29c450e8bc90b9e2eba139c5e5010603045dc827317362f245d78b6309ae147c305c3e111a903062f680c088cf126423340c181820b9625e82e48bc7013420140c18bca03022ecc3db0a3a14fe26b88d489ef0b6c784428d87c22b2a127c21d10e1056667d87ef09e5030627b80c1010610fc12785d90d4a05645de8a2103ca21644298f671ed6291c3ea85e31579056626b86a50ca20d7c3058fbd184a3a1442c8853051a04044228f6b0a7e1f5424b81a102b21d4c37d8cd70c71182e3528ba50a3e214c66d8f6b0d6a1f5455a85e382961fd22ecc6a5171e2e7c5c88a090b9f147c0f28f12849f1a9452e8a77119e214c1778f6b049d13de04184f70bb209ce2e782728bb31a947b18469079617645de8b6910b21d9c71c45d98bb22e947378b528bb3147c66d86b10a2113de0608083087e25bc5358a5d14ee299426b851f09ee292c2e7c2c91a3513de1f084f30fde1c04384875508ea078403f827a818317940604467897a119a060c0c109ee29c408486a51772275c50e44f78bca020c0bc827301821a945cd8bb914e22d8c26b810907c21fb21ecc51f154d03062f283d902f20b9413980c109ee1a9442c87671c2234cc0f289f30bd6288227bc5ed17790f6674380c085cb020c0f3c49908cd0546082890a81833a04041843f01820e640a885771d06079a127cded06e1079e35288531ed6297451684d70faa1ad4795814b05b20dc20a8c6a510b2211453585cf0bc629b451f85231f0d03060bc86a501060d7c21f84f7018209cc42c87671a6605442ec8a3e82a327443528b5d049e214c7b588590ece01ec2bb8a5d112629b426b87d50d6639dc79581511c2234bc17281e707b2182a060c17908ce11a406480c7004e05c406044f78bca29aa060c7f706dd) (ReplayFast.packedGroup 6 0x28740f28c9715711d4e27b82e90b2e063c177885d1455165e27b82ef0d36063c43887cf0b2e276435a875290e313dc34d84fd10e1221e34d84fc8f9f063c44387cf1405221e43884f70f930b643e4487189ee0ba40c782ef10e2147c52b4871910e295a3e4c6a30f91165e2bb86a310e113de27b8a1112ba13642cb8950939b297c2ca458b8b12162a4aec4f712ba2eba181c6a303ca21647b38767060526ce4dd8a9892bb13dc4a8818f0d462dcc50888591ece1d9c4ef49519ef625744a884f716e6299429385d9126d25764a884f714ca1a8c627884f155d254e1f484fe92a3257427bcf7b09ed235e3a6818e90bb1a8c62745ff95d6314a2cbc6a303ca21643b38f6705fa19e42cb41f385b607ca0f8c1f1040200aa27bc18f10ba17fc46b8a97180e13dc50e877d957226ec53844f78a3e1a842bb84f70efa254a27bca0909ae1a844e884f713b1235e46b885c8bff21740c780c3170a26cc5c28beb180e24b4551852d0d6a17fc0f08f6090bb063c3508dd710b9221e35086110e0218ec3a18f6f1086254459889df13b121763508afb14063dbc31d88430e86217452b81e513763c5466b8aa30a5a2e0449686bf10930874424485d8d423dbc42187bb10ba2a8c1a0892d037e0e7c1ba8c0290bb221c2ec892c831f063c061885d177925de1ab897e90bb063c510818f1792063c42e86a30efa29da4aec18f17611d963b287ba91af0d3418448cf89c6305242ec18f17922b1c0f08b2a8f9f147c3a6c6a319c91c8e3a687228e7f1d9c42e86710b29157e3518f6f10a6384441786fd0caa09842af462f8efa295227bc6b509ed0c0e62984f1060517fe3638f27190d17ae30e8d408ac72ccc629418f8ac6063c0618ba48ac7158c0c78bae8ac71a8c0c785630bd6233c4fd45eb8d4618443808d330bd5158e2b1818f1656079453245eb8be227b22b1c6a314b638422a0c6a3189913ce04b819088cb0b6c08382fe831f063c0e0c3591915063e0618465031e07045858b91171e2d645dc84f3177617ac59c8a431ef62de2279ca6b0d4e3dbc4178f0f142d07060e08541031e07045c784f30d46184438085630bfe287c2f583a313e6290c50145ff89e6063c0e08b8f0d4618443808563088a273439f85eb0746257459481e507ba314a2b1ca4b16c62d9c4fc81e50bd6314c1d18b1d0aab0f7c5a645418bda2f1a279c465171e13ca1d1c6a3119d07060c784650746070435184f513f22874222879107a20f842808a0289eb1a8c58c41c188ca0704279c4f314110e8e3518af513d22bfc58984450f2227341e8850115f507060c7846507463de47be82e90d4613d42a089f9143a23fc0e08a028a833dbc3dd83d3037e248c4a28563125913d67be8aaa87473df41748f7915ea2bfc589891915f6070629087e8831f030c36b85ff031e2eec0c780c308da11945c78b0b17223dec1af8bb9142e29ac5bc86a70c6e1ccc0e08a370a8107063538f6f0f7618dc399873109ae0aac46c88d70aaa154c32b862f074607042b3908309ea3fa43f082d5113e1f542fc826a831f1b5c2ff818f0e7f1a8c50f8bc7171e1df453a43ef8a42041c5ea885886971f3c32a418f8d46030c2328ba907de3dec0c78a1d140618443808d3304df17c44f9418f9ef63df435186bb055613cc31d88530c221cfc3a18f6b0e0225dc52c81e504de291c5fd807f031e052c2a087d50aa22eb45e08ab905de0d2c0908f890b8614625d6c6a30c761cfc78585f90cad29665388d330be228fa279ca5914b90fbe5d486a308ca2eb45c784f311fe274442c87f9184a27cc1f78a27140513ce5c78ba90d463dbc3dd84f3128a1df448544f3855613ca5d6c6a31557282449782ab15552ea658989e90d462e3c3be8a32971f0ba45f94a5b83c2296a52cc6a30efa2e6a0f9c1e503e51e163518f6e8bff18745cb455f8aee17fa136c1e50f0a09b2232c169171e255c27085610abe153c1b8846505de007452c80bb014206325c7c16909c2153c6c9845706e232d404b818c971b0d2c29e426b855609aa3e7c7cf105d2cf628e83df07892aae0df8aaa966b1a9c0f28a8d90b23d9c3b387bf85fa19e42ca44418882196225dc2ab1e1e1efc1ce44ad895a12ea3e4c1e50f9128ee2f6862693df1a94498c93110b1276e54689ef13b628ea3f4c44507c21fa40a5837096673dac4084b2b8d4638423aac6a51ea21d5252dc3530a71030e52d80c305d22a5e0b48370926b14ac59347bf8e1e1efa2b1c2ab0ac5213e19f83088bb30d4418440c38bd2030a2b1c8531e6e3dac1ba85d91471030e2f380c305d23e442b1463189c61a722ecc14b109d158e2f389351ef617645b985d90bce158a2eccf7b0bce030c54b8631173617645b146318bce18c45a78b9f165a0f6c2948a6394c63232318c6a50bce2cac521863116d12cae3528631168d2a5e5c58b2915f61a842948c25189e24b41a08aa28caf0aac32b495d94ae2a5c4ae8a3a952f147454b495d888a135c4ae8a3e8bb317645a14acf8c562b3a556c1070f39296e2f38a5a94df1b841d94a5b9afe030a52cc39506dd28a62518464944f041c65f4a2385b61e72424c3471f11030e2f480c28f470d5c0a444f3837e0e8a061c0c30f463dec4718849149228f452a8a5b14de135c22284f290931e8c0618f7b1092238c64a8a271446313c5144a23992a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4a547c1e10b312a2e0478d5c95130314063864a94e3048c28b895d0a2922ee40d88ba8d1b1a3434780fc81b7036c0504a678432077a4a4cfe90e3120ee2a5854f107606b4065431b92920c6a420c3fb1081256e4ad8b1694c300ac0b28d0294bf138c1e74a5b85de1e7a318c6c30c61296632085f694a7362c6c78dea949b09841ce463d8c7a17da521cec91dae098c7204a3b94763b1c71f82651d6528ee51d826104ce38f251dce3b04c63ac22ecc1670bb128ae2708d3a94530a642fb4a1f85d20c22509c1a901e60492506c1ab02ed27fe1e0802a93e327c472f8e4f1bb127c60958de5026a39d2095c129025637c24efc3cb08c513f62c084fc929334d4294894893b73cc45e049d586ea0cd24e8c6a7192927265eb8a290a2126ee14f864e93673a341cd8e8a92bb129c20f48e591ca28824adcaed06ee2af24a8c1630a9925265438a8b0a3e2a3a49ac6c110361a7248fc37715d124761df8860922302ec05c839291cb2f241288aec91771b0c6da487593da147c4f5486185d60bb4015484187da1f2240dc2f1103520f64f88a0f0a3a280227ec4fd0bed206e179802a8fff1ffc48d852d163d1ffe293851f12391fc602b8ccc87e30fc448f893516e11f26692830b05d600aa3bec77d0e231c44420479f8d863e22198c12106610c6e18d8aa08efb2d1c5c5851d17611c367768ed707363aa2331c377122118be02c883c89fb160430c85ab094a07fc13b866309f917fe07a851682a707440a945d989d215322e9ca4d1ed913f613b85d51e8d008e2c086190bee008c27e816910ea0dbc14f81b30ffd13f62ec8619013607fc13d40238b0218642fb85ab094a1aac0be80230d1e13d427e85d90d5613d42c086190b5617dc252817d1a36256c7a385d309a117662c086190b5617dc2528c7308c5157e1c287f089fb05f40b4887506de36443ee44f58c321b4c79f402386e20db40b08169070a032c011846316be0ea468d417d811e0b2c13c415982b21f240be430386b221da0acc0c3097a05f40ac82ef01861b0c1b88d9710c105661818a1d02b205f418184f5170a13f453881e514ce13c43cf44fd970a149c1a0894489eb030c0be86c306060bbc27a88e513821c3227ac4fd01850c0e0be81590abe0c0c50180c30a4612dc4f9448182420d1c67943038186120427a83030a4612dc51f44f58a4e0d044a4852709ea2462240c4810aee295c0f28f290cea3462240c0c30bb222ec24045d985de2bec2ff82ab190e206c3a58e351109157e2af817d0d86030c27e86a30c221c040618d330c5d157e0be86c301862e2c27ec6e91a6d1206601838b0712063a0becf7b0902176427e855f143a1a8c2bb8a0313a2276450486b502f913f62ec848102b21df44ae84fd0a4628fc73e8a9091ef2544291852711ed25464f5852f11f11766174848102b225742ec88499092148c293892090932ca43f4c52f1259120642484811792254453b448181861b5c6f784811366212450e85f10fd21a8c49889f28fd327244ea82db0fd126ce06186d71bde120442481590be226cc4dd8a711686079462f49bb8be20c0c3518931147d26ce27e8b8490930ba40ac8f7b12ba21245c585d9129614945a3495d896e030a4a8ca211cfa2af2438c3bf1017145c405851090c30584386c70d031d217635a8aba8903120428045638ac63c7a42bc0bb01720e523e7c4b510ad05667bd81588f93030c37883831a851cfe1a6897e8e671cfc42c41598e9a05622ffc1e10f9d157e39980c289730f842af4159897205642ff8d7f17162e7c29f83e116d117fe061873305de0ba42ff8b9f0a7e0f7c317c4b7168d17fe5008a5513762a820acc0c305de0ba439981590be218bc5c2415981860bbc39982e905b217c43f4885d0bfe135c3e4815907be27ca2ffc5ff1411217652e84d702b20f7c51f47e994ae34640f28a028c5f2e6c26b88708bff07942ff81e5133a2a2227eca571cfa2a8a25cc0c3097218bc399885d0fd22e6426b84fc8fd312e4317885d01861ccc3f4485d897218bc5c547338ab2255a317c0c30dae28ec6f744b98186218454b873309722a5c061862f096e2e7c26b85cf168d18be351862f14011cce3998b82897312e406186d70de2217464c44b981862a5c5c584b90e672e6429f83df096e2d0225ccb8b152e1ccc5cf89510a7e0f7c25c89f092a32a5c5c587330186187437686d719322e7c29f8ab107be12e451e473397161ccc54b8b9e8e67135c39948d7870a0db2438c6a311aa0f7c4ed486181861b5c6f7885d890a0642427c34910ed2126061835310ed17fe1ef85fe8fd32e7c3f48b688f9f0cfc183473394422c5c3518bcb152e2e7c31b87330316052c2a18bad03c207941858a768abf0f7c58d44fd9706182c5b044f78c56157a0c7c4bf095e032a061c4f701862e940c784f701861f3c34d82e905de13f442e47cf9ef6063c27b80c3152e213c42e87cf0d8629ac5bc8b9118ae336c65c86b3127e21245da485d94d61f3c3a9484f909e2ad435a86a110c21f3e28f8b788ea72cc455a459798160e7227bc59709ee0ba43a98a61141a0bbc50947538ea6221c27b47538ea6235c2cb84f705de1f3c2cb8a108f9f0c0c4d947538b2e13dc1748a648b2f13dc34d84fd0b2e13dc17782e9031e1d4c28f8a53153e26ec4ff475389ee165c0c7875305de) (ReplayFast.packedGroup 6 0x32e41f1c56513d61344264809304f90d8e6028c091a6a209a0e1c31717da119c01686ab0d5217cc2d186ad07fa11b45fe823104862fc45fc8283039a083c3b787770fc21edc0458bd90096070c3dc8c08862f08f45fe41c38d561ab40e1842301d630120e1c6ab0d5a209c2078c05076a100a01fc6ab0d5a00c401b803f180a2f64075c48307f900b6039812708ce05040a480eb046208f4121802d0842037c2198439062e00fc0e14317980a33746938d571b2a0354141877f10c636941bd8d8083871a7c27881c31812338c6ad8d091a5601ac06a8283039a203c38b87190e763fbc35c801101de03b410783e70aea0d8a0e1c4f101be0edc0e1846d08f60f8c38387c700d63f8c2058c0c83870c5c0358be917e22fb45fc81cd0f16036460b837b093e30042678199073615943ae81c2862f1c5c38e8fe30db235cc298848b0aca133a016c073029203ac121823d0462050421081270866037c21c802d19c633746688ccb17d2331c278803f01ae0a0c0e6878b101e01ac67887170e3a0dec7f186d919b22e3c2988533062e134a016c17900ba108434186870d0a05ec203846d08f60f3c21880f303be00ac016870700d630146068c09096a102c7f187c68e0f1c5c38c8fe30d7212d46ca840b1b3112d62788b6707c60ee46d44431996e2f9465d803f16ce369c03544078dc609dc4af40eb824e10840398149080e00c4035871d0db21c643f087171fc603ac0c8814100ba1a14118823d048612d40bf81a901e6379c2a5850b0e0e10c40c0872f99c6102c67347078d061a1c34283d1009e0f3c0ce44b58dc609f421086ab0d5a1abc25a84f10a66259c4cf8cb912a912d638384b50863108461e8c450862102c62044b583aa12d2383c4211a1a341420584310e5d12d621c8d56880f064435586a90d5a1b8c3578be917b2177c11e824303022fb413e8bf90e0e099c4ac896112aa13c405f40eb80e605240a08421024e00c403587190fc2101c25a817f0eea03ac11e82430a161cbe6208d0903aa356a075c031084201ac38c870301d604343e8871d0da2064436f85710e5e26a42188a59188112d60c8867f0d0a2e3425a472f9b420cb466e4407887e064403981410cfe1a14203872f171a1442397c127084200c403587190e061f840c880730292119c355817f0eea03ac08687d11846033c2ce808908e21cbc40c88371b5e26d47878980984710e461e4a5985ca16724d4c6ab0d5226a44db47759946308c11e82430eea329c1338cae8d931a7c3644a3d8cfe1a1425ac4330a21119e2f78cfb1a321b7c67284b5147a032c2338570947b1b7c390c55d0ae1119e23386830dc62962233ccfb0ab2119c39049938d521ab43578b27147a04244c947218e42349269bc6df036615c2390c50b19f6049c3568d371a6a2ca42788d991b2a35bc205824704861edc6028d570e42100269bc6ab0d5a12f41fe4d359a6a36546b78427048e301269ac423085235c41238c089a4b050412381429a33131c67dc5ef19f5340e35786a90d5a238c355883d03ca2cde5bb8b3717452db62918b6c99f71aa4356877c965f2cbc59b8b2096db14a45b647a18d561ab43d04cf599ca1b7c2b8855d096525b64d1810712d933ce2858570823f047c0a049a98d561ab44cf851f1351339633f868500ba018428b4cdb8d46216266bc3771f5a0e72666c08f04f916561518594997f1a8c7a84cb983ca2662565cacb12f925ae06b8c50917722ec015478789c2277a31ec2df05fd15e61cd82850f0d00860148021003634ba158c2b118a1036e36181210a2d010e02180da87af1b5c4b5837083d7161c31e400784ce004c003876f0fc219f404581eb0af20f5c656480d867e20323bfc4950efd328606780688d033c341bb868082ff05fc6518181184505fe0bf817b184d325e12283b28f1712541db84230f152bfe57f86588c970a7c32541718a6a05c2158d01d05611d763b1875d0a610eee1dd848d0819325605c80c7099930b624c8c2c86cf0b8c1b34c73835a05ba0aac1cf04c20552094c1291c41315e0d88f3a98a7002c206800d801a1e0e0098782935f26bc5828919036e26224d7cc53135e06d449b4c53837e06ec47a4c4f8dc209da623c61f04ed30ee22d854e939b04840a34999933219c44e6499993323db25f9c86106111cce3518732972f1b545cb48fb8d361a3c28a48f997e623ec28f88f8984b2804507852111f92fce296852713f520c632988310b252fae230854a97b7139428b433d867a3e025eac33d101916562bb87011c6e16525e8c6ef07612f1e31a83669783373c2fe4baf88f62f6a5d6c61f1b6d2ea602990629733170c2174b8f892635ca205c48d0776102a0adc0eb032a056a196c56703360cb25c6c0f305511cee018873a96cf0edc21184f107c52d8e06b80688ad7161c55d44d39eda134c2b54b59892a07343c54b41887e1692599c10919912cc616e8366963704243ce4b198d66278257fcc471ed91a2e34c868b066d2bae3118e690b412ba64498abb8c3217da39ec1290e7918f6309863c905b026c4164ab18c4a33d2503c621140d022e069808a95571ba42b8477581a21dd2534c6a714d12a8635e86e91719021e0678086953f01548034a998de22f423c5c5ad0f16014254bc7730e3a0194002820e8597376c06142bb85960aec06543138212)) (q (ReplayFast.packedGroup 6 0x38920d5c9931c55064e4cf85311c4606bc0d58e171c2603c40c984479eb61db20c9c5311c4606cc71689e5035e384c0d580f11c2e03543a784471c4e174470a80790fee386c02b81930e3a314470c875f04b1174624b848f1c5e1744714475f8fee386c14189ea888f14c471181ab1c2a01e470b80d5036638b40d78e1301e227943fb8e1b0326124c22387f11eb6387c38e8c5114211d3e21084391c4a00d443284468a6314c443345d1878e1742298c98f140e384c70b80d5036238b40c9839b0a6207242b38e2a8a63281c7098e1701aa06a470a8079036238b43fb8e1b051e015c0c987610ebe23043a784930a62389a51accb10ee1281e4c787f71c360c541478e1701aa39744078a06942308e470c4a079c3227ae11c8e1e93cb06bc6214531815a02cc3fb8e1b0326031c2a8848f1c520f1c41b81a91c2a31fc2fa8e1d03a214c24dac0d7133d26a64818e22933f16ec6e449939326385a3e9c6f50fa5264e710813b048e37224c7ce2b0276385a4c5c2311c3526061148e20845b08b470f48679c3e175e1218e20882f38bc06480bb092a125c2488e271c5a38a420d84171c56175c2c381eb10ce156426845d7882e3d8c7bd85591e96175c3be496f871a07224b3c3a511110e36093812f024a384a140c28104c20ac41c6907292b3108406680e31c2e3724715813b1f6d255671082231c3108ee11d8e189253003c10740e180b60384065492583320a143a7491b80f60a2c81c42898512387248cc3c3184124161308e1c86570cac7104903864a3882465c07b119524062d68495206e2fbc206801300a123e623c8c2c8ed309843b4423b8476388241bce1318863fea40cc2231c411ffe70d87f7846238820dec1af0fce049400c8e2b084e06f46e447e79c4204f609e87d19b921f1e2138e2a8f4b014471345bb848e38822dac5ad076e125420943f18b7616d212dc3f10ffe096c297852912491e8630f82c901d51e2e1cd8e9c8eeb2c445728377156d1d7655a8b0b06ee2b8239dc9d906ee2792331c90d0cc62462397ca211422147c5014707826604e409d8e4c8db32fe41cd8c008d932be44c3810914611a0655e81091445192647c8c248c1b054449645338a1e1a72298c36104b9134e688801518b112d600a8bdc88cf012c3d0443186e206ac1b641519b8e05444b7441d8d32191a203caa315ae0ddc57d4401803600a420143f58af6330a1f1c4d90fed0ed6155868086fb3c647b48f0c86c7161c40242ff8fce16a2148c6a71e6d08ce1fa8e69140d084e2a78c730a95074e14b83710356032a0e1c581004e0bdc55d87db06e212940b68462833b188c1fd8ce0823f1f0c13d80dd013d03ae0fd8276817f0b8407f82fe80e312943e6406ba0f20df201ec5cd0be500b63368cf8802b00f400a84f1005a041c03585230d3e24842ef8649128101ae354894a807f11ec06f8499099900b635486af14ee1abc35585230a4e24040168902807b1ab43578a57007a005435486ad0d3e01ac01f892a80d704dc09c8cd5048e2fa201ec06b0d5a00543548b71124a14bc3ff85df007a2dba035c0150d5a01ac49686a90d5a2e2c356852f165101ae35586a90d5a177c5bc8b8119ea2e2c3068cb903c2280c37182b904ed00fe294891b0bbe1924494403d8d661b22016c6af0d5224242ef80bf1209005600a835702920d5c36f8c96802b00fc016806f002a1e8435686ab08060f0412383b508ce1aa42f9823f046609142d18cfd1a4235446b88d75039a0a0c246820f2066104a00ac03f048e1aa40168467007e01c4037806b0d5617cc11f8233048a33f401e85a300b61a0c3438d6f084635c46908d51083a106c2668057039a0a0c236820f0ede3efc3f0808b186a11ec6ba807d07720054073819c80d700fc03582471add01ae01f802d0d0e1aa4356869f09e22c9c12382330f3e342c543403f805a070c0a480eb08ce049c35586a9023e00fc21485f30b8616f411e82430b46349c6d28d051aae35b43d28400807f049c0e18467005a00fc035871d0db21c5c7f7811f0936052407586ab0d521ab437185f30b8616f411e82430b46074c6938d1d09e22c94577853105560f8a0e9c6ab0d521ab4148820f0426074c0e68d0509e22c9c6698b2085230a441418d68823f00b40e1814901d6119c01f81270d561aa469a806b0e2e3f8c7f785f3046208f412185a3023e34ac6848d5b062f07340bfc283041d047e4138411081e349c0598013041d03ae233803f0d5a1aac1fe848308da0f440938317084e047c0758ce318821c643f0889e823f1ab435583fd090606440a0847908da049c36f86850936142c08f85710a9613446f380cd02fe019438c871d0fc21b440448c27065a312a18bc6ad0d560ff42418191028211e423681270dbe1aa4357868500d6264c38b87191fc61f841b1850b023e15c42a588e31bce0c5c0bf851f13150d8e1b1889f0e5d0d8e620840b18890c5e58f8109131d03ae35586ad00d6019421380cf1b2a03ac62041c3805a0c5c0e18bfd180a13c45f684670d561aa42f985a3007e049c35686e30462090c5f88bf900ae0a0c0e6820f0ede1dcc3bb87e10db21edc1b1840708622f6413e826701160f744fe443189361b7c06f84d1099a11ec606807d077218240748cf317c1101e35586a90be61ab437186af164e28d45908531083a) (ReplayFast.packedGroup 6 0x7c0c9849d1c2e032c0cb80e31b9204bc07b8e2d01c238540008e2700a2384c11680e7185218bc03e84251c5238942a38f38822f007c0c980cd1f9d03de3ff8e1701ee387c0008e27023238bc2d680511c2608b4710812901aa045a094c1a50015046608a8e1701ee387c14c84ad00a2384c0d2822d01ce30a40978129022f09046e440f7933e26d407b811580f6387207bc0511c2608b40d2800d81ce310c614400b8016003420940e180a2052c346800117b5019e2df8e2e8003019c07080511c26001411680f700ce168c0288e1300020c54711811500ce17042db8001061e009c00c801f004a064c60f8c1d1b7a0e5a08ac2971c3e38744da88ca81ef267c0288c43015a02c403385a300a2384c11680e701ee045a07cc0511c26007c0c987eb01ca388c4b483151c35019e013849b056d00160cb8e168003126c4cf80011c3e26d40138005083e168c028822d1886019c07bcf5b152e03862e18e1a8003009c002841f003e064c00080e5029e1d7c20b400580a210840708f5b0e3a16ec6e480051c3603dc70f8c43136a3eda07bc193052a053a002c5bb1b9203847ad871d0e8e3efc210822d01ea001470f80ad00010016210822d000a01a207acb63000b001410640e18b763724033c0511c26039c62181188003014470980e7004e000414a82971c36388c70e8433083e168c6a78f93042900060288e13045a039c013801f0326307c60e80cb01c203346e48e17025e065c08a8a9f1eb601e4000871d1c2a019c07c80fb04b1014611680e7004e307c60e80f301ea03dc70a807902a6067c0288e2f05320a7c14e8e1f1c46387470d89b506c2015c0aa8e270a1638b42998e291172123c7f0415582a60144717829d1c36057c70e82991c3e0a7c71182711c420c3c0798e1506c226d407a8373047a386413a82610e7605520afc15300a238bc14e8e1b00ae03cc70a829f1c4638741b081d10532387c4da819f019201e411680e7004e1dbc5f788c11fd240e412e815f091a17d40d0405182a6014470f82951c3a386c0de876f0476168c382423b837a1dbc0a980511c3e0a5470d8e1d03a21e940a980c9004e0ada0dec0f31c2a054c0288e1f052e388c70e8361052a386c0e8819f019208b4073802711823fa412e815f0bea17e40d0c53508d638a2028c0511c3603cc70a81530536388c70e836103420e6c70b41a1936a05544aa4051936a067c0a980c901e6385403c8027034238b424b80511b9208ec71381bd0b4610dc20f41bd936a06f211dc9b50b5a06f66be823a80a3067c02b80f31c2a01e41169039206e1cd47df827f1c4e16b40de805084ff067c0798e1500f208b40a980c901ee03d40138c1f183a069c12cc4210f01069e4148ba90b4600d429841a1851226d44cf819f00ae03cc70a8079045a40e42858e270f8e24020cfc153017603cc70a822d003e02a40d0819f1c5a388c3ee85bb053638bc6e48e1b0a16389c3e3877e82a7385c0a98e2f051203cc70a819504b2007c0c981a70196033413f8e1b045a0cbe4658e1c84b3096471381a7004e168c15bc433083d09660a98e2f003e064c0d380cb019a09fc70d80f31c2a01e411685ad092a385c0ca800b0f0506f6009841282a7064c0a98e2301e603dc07a8c1f183a06f434e8123083906f60d381bd0c9a194460e8c1f032603cc07a80f702a6388c1bd82591c52007c06580cd1c2a08b4073832f072e0e541af83990586387c15b878f1fd222e42868e2c837b307460f819301e603d407b81531c460dec12c8e290b4617140de8e2684b3181c12c869c86f7069c0a98e2301ee03d460f8c1d07e226ea0dec01f0326069c06580cd02a6388c13f8e1b01e63854116848d037a065470b41bd80f218b4629830f037909661978646834f069c70e848b017a054c711827f1c3603cc70a822d09360dec24e8e271c5e38b42d681a11195069e2dd8dc901ae219a0a9c0f31c2a039c0d382590ea2054c25584a50dea38b20a9c2590ea2069c25680f31c2a09fc70d80f701ea307c60e81530b4617147138e1d033e08b4073802703a20d84465870502be12343b785351c52230423585f504b9054e01381a7095a03cc70a827f1c3603d407b801f0326032c2dc81530c9d1bd671488b906c238720a9c0570bea054c70e45b9983e30742dc8e2d0926123c7138e290a67219429945b9983e30742858e270b72123471445b98c9a13046a4850d0d39096601380f501ee069c38e80f31c2a067c03c822d04fe386c02b84ad04b2007c0c9848b019616e471687930ee602bc70b8e1f07360adc328864d0b461c1470e45b9983e30742498e270b8a25646af44ad803e064c0669040834f03cc70a827f1c36007c0c98e2f095a0334065849b093a12647138e2d1c5214ec64087d3034d12b671780f31c2a067c13f8e1b00ae01e411685b90512096481c86f5206e12b471385ad0f071e0c20944ad81e63854013801f0326142c71681a70a6a14ec7148815095a3d122dcc5a31c5e03cc70a819f04fe386c1168e1d11960a2607a80f3092e12547168f651c4d09fe19580f701ea009410f8c1d183e1afc2dc869c845b09fc1168e2f004a0a244c085bf043d260614489811c3e0a144d4422d85120a1c11642898512386a432c4a50c0e31fa3b0c19b1c2d1d7e14c90408e9f035409d80668ba33efc10a4531885e))) (q (q (ReplayFast.packedGroup 6 0xbf2066c6d7209e0e4a05bc6230b4102c63778c98815f0f4454740ad8c3216aa054c45b10090276370848901be0272053c6d71141028e23e8aa680cf03640734051830215e200fc2990cce0b5a009c3b9186d002e190864d094a16aa002c47b0145000e04b8a6080031ffc71080010506090c70f4001802616ec0018e291c2e019c713800b1c2637240288e1b00021c5c7f88fef08662f5c2d189290ed9000e0058e130b76124424780048003385c0288e1b0016384c2dd8dc9025e007c053801300ce389c06680650002000c7128f3d0b46111c54b405192aa002c70985bb1b9204bc2eb8e1f014e007c06680bb0326314438b871f0ef21e5470e880700a2388a053c013061e029c70d80b10016384c00f80cd0b7637246219018814f0c3c058800b1c26007c06685bb1b92206470c8e17025e046c62840678016384c2dd84950926001671780051c5901460e78280802706ac08a800b1c26007c70b8197019a16ec6e4805318dd00062dd8dc9006a007c06685bb1b9200040c980f500c9002e00f80e51c56387c0288e1b050616ec6e4801f019a004c0058e1701521b4409d80a6802716ec6e48e1f00a2386c05787630017002c713850b1c5a38ac70f85bb1b92007c0668e170276066c2b381c91c420e641cd8e23064e215a005ce1f00a2386c141800b0e2e3f8c7f78067022e083c009840e80cf16ec3e8400b8b76372400f80cd0002064c0058125024e1f9c7db400b8b76372470f80511c36007c06680b70002307c60e86c3001638b42828e2b084e03840348fb71c3200d407b81d712323892005c28309261d8400f80cd022e002a028c00103260144195812480a3007c05d8c1f183a04840288e270a0e143c0ee85c3043d0146093801f019a16ec6e480510e2e31444aa4051824e387c00f80cd0b7637247f18e21027a088c70c8c5100a2168c208849500cd007e0898e27003e02b43b08e2c815b142c72a401f803e219c3fb8e1b050626d419788670fee386c14189b5015a38a403e85bb1b92007c0898e270936069c2d180a91c5503de0008193024e04941918e20815b044c713849b0b76372443387f71c3638742198bd70b4603dc3828e251fde00d438b8b63085238aa00fc1131c4e007c0568e2f092238a42198bd6815b064c0898e2700c2007c71784911c52105c808401f823238b443387f71c360a0c4da85bb1b92007c0568e230226389c03087dc8233219c3fb8e1b050626d42dd8dc9003e02b471181131c4e01840c98497091e38bc714829f2021007e0898e270a1638b424b801e822f16b400f41138b7637243e388670fee386c14185bb1b9226d43bf801f803e38ba07cc65f0cb503de07b81eb11f103de21c8479099903d61c68e1681e31be438f40e7850e40e2028c7170ef2014471182231c321c7c3ca8e1d100e385a028c0bb044638640668193064a087c0e5805081c300cc0668068815f0a0c4da800103261bfc5f78fb701ea049c621830f024902b670981a3106d02a621384291c4e3cf4712405f8b02168200fce211316175c70f8e211c2e26d4314819318360a0c123823d1b9238640e68e2b0276203c628830f0e2e1c7c3bc8795003e28d471180518502387200fc62918360a7c51a8e22801b066c63b40059c2e372409780ad016202cc006805f000a386c70f8e21003e388c4b3830f2031007e05680b100be3a2470d400d8326007c14c80ae800b001409780ad016200040c9805f00c2386c713876b1cba123400b830f1c4638a47db88890e3a0e6400683970da203c470a835f12de1594028401f9c2e372470f801f1c3602a4711839b1b9204bc05680b31032386448282b08153385c6e4801f1c36122c0c980050196044c05487af01c21514714848d1c4e172c3e68e2b02822b6c26285ed04b503860c9800501e23854028835f12060e5a054c1130916064c0c7885b0fbe172c2e48e27091a38a43c38516803f001409780ad016202cc00081930ed63974710830f1c4622241cb8399074e0d7c00f80f11c2a01442b2885b12de1f7c36880a78b462a5a028c0b10f5e14d4125876c803f122c0c980cb0002307c60e836b001a38a42468e270a0614242e2869d1a8218146ac400d83220aa2002c29d053e386c72e8e228003064c00f802700a2384c0008e2701c23854002848b092a124c2468e2f1c5a38a42a384630a8a385c0c7829d05320a7c70d8e1f1c4616ec72e8dc8800b038470a80511c2608b4073801f032603dc71680a7000a38bc08a84ab019608440718e171c3e37240978252800b0004713800d1c3616b407b8e2d014e045c0288e13045a001400540a7801a386c0008e27023202a40538e2f0b5a387438287770f6e32042da8e291e723892054c0c9001a386c07b8e2d0002389c0288e1301ce02a44da8e1f01f20a6408e8e2f1c3a1d1c2d685d0814f003470d80511c2608b4073829f1c4638740d18315014d04660068e1b01ee38b40708e1500a2384c11680e70a8e38a403e8119025238bc14f8e2303460aca094c0e11c2a03dc71685471c5214d40068e1b0002389c2d684510bf2387208cc0c901ee38b40288e1301ce02a44da8e1f01f20a6408e8e2f1c3a1d0458a80e11c2a000471385350a8e155c714400d8b76372408c82951c3e26d40288e130536388c0d18e1d00f608b4006411981ee38b408b80511c26) (ReplayFast.packedGroup 6 0x202a3cdc1b3035e14620e5c0bb017202f41cb81ca8ed7148c1ed8a628b971dac13b41f983f2172a3c9c0dd072e1be209ec20302790df65858bb9142e2b84128837c8f1f0d4450f478b8a5e148c49347879d9a1e2c763478389ca1db23c0c20310191dfe16283b28eef188c79f47738176032426743af98260eba3b6c6c314e11dae02482788727160c1c94763898212c40654761803202823afc16303151d460f3806c8e8f0e241c580ca8e8306cc0654045868e011239dc0730f451cd61c18343049d1cbe1ab83b28e0b187c43746f98de20ec237acb470d6332a454845438de2092a0a1c18b0352050a286c6430c8a032a0d5c50d150614340d58abe8a1b2b341bb8a9085431a8c656421b84360a82262c26f0d5a14320c2c1850a850a5e26c829685730ae416380ca8577058415d415d85a2057200bc017098912ae00b84aa8817005c2054367802e0d9a12bc01704ad1a3600b87c88b17005c2c54045802e01120e5c0170395046e00b811a8007005c0014677802e40420e9c01703a5199e00b89348ccb005c4b9415d802e057232ec0171ac5196e00b8d2e8577005c15d4655802e2fca327c01713fd157e00b855e8c8f005c7044633802e2182318c0171081063e00b818e8c5f005c3e7462d802e206a0f8c01703e1183600b8cb48c0f005c54c42cf802e0b3a302c0171011175e00b87dc8ba3005c3f54211802e0842065c017019512ce00b84b28057005c01545cb802e3c5a2e4c2ad15750a56357811c81830f8414a86710ce603042c9428d851a25f22dcc5270b71171651b8b308b8313c43ce45bb8c4a026c13d45958e1e165432a45b9851a337a2dbc0df099916d600b89dd08b6184c2d484c10fb916b644980ac8b3f0fec27f45798c2e116c05485a90b0e1f7a2b3c9dd0d2e02a2235c01708d62fac01542ad802e0ab22b0c08f0169155e30c86e48a673e442f94531876e2d621a7c34f01ed14860f08cbf17f5144e30e88a087671bc41d9446588ca0c2a286c11d018502c630e80b08a13221c18545078a6a118a232c69b09fd016e31188a0802f005c02d88df0bbe22c20ecc43f1041016e58c88ed0be2141c58c805b002e22bc1a98349113207646cd88aa83b3223c00b88ad0d46371443581d908c9141e58c85e90bce22ba282c377149a3c3202ec09b0229016e282805d00b6051c43c450580ba016c529450389fe1a6c18444e986e20dbc34c82ef03661e5c55d44e78d4637520dec357037900f6113803c898b1b0c28b8f070d261a6c25544ad8d461a945bb447787c211da255c631117511ae27484e70055114605684a51575112e0ad89490061111e30c858f0bed10de06b8053050e12547fb441d8172031c268432f865e25ea1c9c3931e99105e291851f13d9104e0f28cc480cb2e2c2908bb0806300c406a813500c9104607284d0881f0cfc7c0440b8d36137426f81f106150fc60d684a31f1e009c68343ef83c21e621f1c5751a590cd60908347066906263508188875f127c26843a98afe02da1d3c4a508c504c60988dd082a3054430689a50206295a07ec12301f90e4e4ae8f06871b3d144ef851686f725c40848aa2809b01342cf87b886cf07bc0fe802a865f0cbc4c440ff918603fa1b0c36112da04140818a5486c324ac479810912110cc61bb8366865f0ddc4b8432b85ba2ab218ac4e1062a152a192c933122a06ec478431589c2253c41a8512849715642b841d584960752170c6ad07c505662c8815885af123422542c38de215c20a9c6ef02a5007e072801e85830d4468742b7859a311a159c02f194105ee24c8bae82b705ec0ad41a983523e9a154c6a50f210a9e30985aa825b0f1c6f1412b825a04aa14ec6d51455068e1ad887680ab01540d1873485330ea437242978d4218447b7870110863db433887f4852b0f8428f8aca85131a8442c8c8d0ece19c469642819ad61b3213fc2a70c66195213ac2a30cb109be30f88a083d3184446a87010cee164a0eac0c30c4a35020c1c7850f7503fe0848182819f2f145e5862b1791015e03b8053019e394a003c1cd00ae099c01c80770ede001c3f0867d0c1207540f482e101fe1e7212ccafb0212262212bc83b08be032c2b08950843f0a6c10f42538d4a260a125c6171a8109061c182ef1409017e30a805e847708ec13785650e5d08ee28e8a02845b1a9c546421583ca204c3cd87be83bb02a434b8c3a839f1a9c1f741cb85862f420dec2d1076505d6332865d0dc90186030891c82df05bc0ba81ad0a95004e248801283570ddc57841a788661f5a0d2c4250582102a0d0c05305063fda0cfc2190f3d064e1288d1482bf156c24d851882ab070c0118e0e82a7187c5e6414f8dda0472037c9af1d51011635f821d1f120cc40908a5b0d361a5434386990a2a145c48884a70366106c0658935052e01bc0228248828b16ac13d84a51aa9050630b8dbe827b0d44186412f8c3209ea094c61d14f904763698bde823719043f241198d661ad435888c5154a2e5408c892f0242087479083470a2e1e7c20d881b00de051a08cc11d0d662e542ef8119172219c45968e3307be04a408d4045808a0512094c4d916d504763598b950a5e177c596411b87a20f7c27f8b6a82331acc2ea8b94822f07ec40641158c4a09f2089c4991f9503de37883ae81eb161c2c085f281cf15d441840e184ae)) (q (ReplayFast.packedGroup 6 0x81c10181e10e92177c21e8bbd10b21d9c7a98bfb0e550f6665483d88e93081c175c5df0df5081e186820303c21cfc37a820705d610f45e48859177a1d9c6198b8a8cab3bec3fa8ecc85d71954175420785d6176c39f82068cab1b4c3c042eb861a080c0f087490caa0baa3fac81b08960f6c4044655861a19540374749861a01bc2bf8655899217861008831100a163432a453d91ca3b3a1edc3db07be2d5a225c3dd07be2d2a103cd29040e32321b2c12910b21d9c5e48d3317790d3610984610fc90a2656f8365142904a63fa8a00822f0a243f58b4c80df0c34100806f0bc20c22037c117143e343c03783090d1e04a40b7c6e90a7904a6091830d04060c24100863305b21a5403786af02de04a42258a53069a1d22225c30905da1a3c34d838f1426207c1a6880b0afe12844ad844a82df080c0b7480f9dfe3b342fc8f008feb2e0c1b28ad48f6b1b4c3da47a392b6033c778473f910e0c22037cd0f00dd05be2f9809d8d1e1fd2037ca1f101e0c34184823f0246216c100863305da1a3c34d812300de14f439f87a300c20f1c0b7809d014a210239fc73f14a5216e2f6806f84b601ba420c38f0cc6321447a480f861a0c2428182010fbb1a6c34782ed10e218ca3c0c6af0cd11d262bf866311fa243c49e89430d460d9239fc41d0249162e3518bb2869b1634184868f054e0f1c3d1433d9c06109477e421f8d3214e43194123869a048c53d803c82470d34184821f067a0804091455d913a0a6c5e9453988b22012251c4a30b5114ce2938936877b16342d343af8c562ed2032c06512950bae5e48b2b1779087e1a6830717aa00f434784330f4506be6948f6c8247178401ec34d007a045e11f830c807b0d3401e83b3047200f41a683b3022e0afc01e834d060e14e42ae81af11f5045e1a680f7007b0d340e3834d191600f2058c4590fb500f639f80b1007a1e042f940b1824600f601e80b1077900f608b821f007a0d3420d87ae822f203c01ec73f007a0ef4299869b0d1e0bb440587dd0fca0bac1a688150be500f62ed83bd069a162c10083090d3218cc0f085d50d7e00f43148117100a0eba08bc5d5087e116408b8bbd0e922f222c5c34d0619048e0918bd4843f087c175c2030be5087e1a6830704920bac10f43bd8e7e132210fc21f07550e8635f858b0b9906560ca819707423ec41de483d893a133241dc8f71073280429288fc906f009c201453997aa14e41cb4835883a13240138457007e37da419cd6d041e0a0c772483188b21f92327c05f0c9e1f6a078c0f1108d002e00585f6905320947a3800b0b1a3d52412c2ad0bed206e5c183db16c1206641984cc902b18841f58ae6901f126c20847499a46321a1fbc74916890fa61f483f6901b0734003817e879f1a641e7480995a609444fe47ff81923ff23fbc9631b451fae1ef81e98d4a07a23f3c6650c5a22d23cfcbc31e1e286239ac85913c21d9c4ba457f8fce15fc399c5d50df734a44f0457f8afe278408b8d288aff32a47bd857f19d228b455184f103110f661ec8a9a8a13148c14643f3859e333406541f58a020fcc0fa850887ef0fdc184457f93962ad2057c0af06190b862bf82e08d8306d427e427584ea0172318cb7b16920f8c59145e18d1e1e8c20a86328b9f07842dd453f8d5e29f2205c40b09fd07e610181f889fb26140df89ac87ef1a6c1fb43938afe0e4a262c6d70989030628f80c0895b1b543da41f98c6207e221ec6a1095905160a285f6810f00bc04341a181ae0682154c3db0551095e2708256834b00d40d2441781b2249208fc619023d0ac606b82b086fb1a9c2f0434f8c3213f20ecc1d9107904b635d812c85831bb44eb41d990ea105c29489fa822f045c16081d8867f0a8c57f433788621bea199c6bf0d320ccc31942e78d361fda08bc1d9022e177c3588ce913c214bc35a890c8417082c10741d98baa176c0ec420799520c6a0f8c097009d02be057850283b3076419e81f103b3076442e89e083b30764173821d067e1e7c0ec85df040d0cce20d85cc840f0b9c360833f043a0ccc1ba81f117aa1cd40f08207066e1a8464687330cea285c570836517710cde297893f16562512103c73517aa2d0c4f98acd0246094411f843c83e30b9c360833f043a0ccc19b81af019a2034091c2e70d820cfc10e83370d5e048c46781f083b3177c35887ff0b9e20241a78f7b0f1e0df43f5820707be2ae454089d90a7e0762404c5230fd50d3e3c7834e8fd73dec3c78ad7170a280c5518251076a2bec1a7c7dd0e5e0d3c3f28bff08361e6a2e7c5df0d623dec2e741d984a22a940ec8824840f1ad43638843109a081c3a58a1d0fd62c4a103c7a9102634cc10345cf8b9e1fa629187e88fff177c3588f7b0e22173e64686730d6a29e455185cf15691fde4a983f68feb106c3d143f787ee18ca3f5c2ab123e0e723f3ca7913c11f961a8865487e70fcc3234465858615742ad84c30966157c15f86f8840f2e1456b8afb1cb6280a0fcc46509fe081c0fc45898b12297a3eec20118c917fe2ff869c8fa70b1439747d182ca00aa225ce8f1dd637e47778ea31cc214ec22547cf95a62a6c5ba89fd1cb62bda3e4c4d719811f1e5c0852712811efe5c0851f1755114e2298a508f732aa428f8a9c86fb0df455a47b78a02410c0c847af861a080432a47a58aa220e23d1c69b05da) (q (ReplayFast.packedGroup 6 0x3147318efb1bfe04e44a54117958e1bd4048838f07fa02bc18581170c3220fc7a284610629045e1fe833312be013a003cac706160b64003822f0dea02442bf843d06c9001e34c86f501220e3c2d18617000e09f404c86330fba10242de80ae800f185c2d586f5012210f41c780070fd2045a003cec11dba3adc14181cd041e001c23d8e44822f20ec07c8947189a245a07cc5251715021e03783530be601bc1238086814302840258190810f01bc1a9812306a2090c11e82310992168c07c8ac704b6113c37986af071e1bd408b817919321ed42bf895b1d823b7475b8e03010e12147224117871e02447608edd1d563adc7018283039a083c7f787170062399207cc2e7061503262bf8a210afe2f245768b171cb62af2057c0c9015e0cf2064cef91bfe109c77d40af8852108c7004091865e101c0488116813b382c2444091820a198a037c06f040201bc2f7809100de12f4091809110ee027410186f50d5e01bc0a7857f12b63dec1c783fd018a3b9a04ec06f02520c1a037ca1f012221dc04e806f0642048c2bf838f0f4501be184806f0f5e0074347869b012202bc18681fb01430bb40c8821f0316028405c8176813b287c18480910d7e1a6c04e80af904215643d783c70a2102760378143013a1eba048ca1f012102960648e0681231ebc04880f90bda176c2f2813d0afe02bc05283d107d210f45de8dd517890296048812301f217bc09e857f014a17942f686f5071e1abc2818bbd17160f7c6c18668815f01bc04880f90bde04f42bf80a50bca17b437a85db031a0ff4184818b05b2052c5de8aed015e2f1c408418d8afe140c21e8bbd089637544e58bbe827b007401386131049029609185e50bde17b437a85db12b61dd43ae857f0c2616342d283c10a060fdc2038d871f0d02460c6806f01f210241d082a702460e3c0d5809107d20fac1b180a501220f4425c40918356063403780f908120e8415381230afe0e3c04885f10812033c29e409180de140c0d5818d01f210241d082a702460e3c09e85e706c60244052cbbb0c221c3c1d78652812306ac091838f1dce06ac14480f9031a102415385030832029404881e109d90246091838f00de0e841a6809109a10296204850302460e3c1ef80a51de10a261bf828906110dfe41a806e8357063407c8409054e048c2bf895b0bce06ac1e8837e8357048c07c818d081215fc4ad85f10356179c3ae82a70a06101c1ef837e874307ec2dd437f8eba1a8c6ea8774854f106c07c801d004e0e84113830c831b048c0c6857f01f20e3c26485f10bbe1e8a144c69b079d04f6091857f071e256c2f980cf03f204f412d8f00831b03e41de806f08ba1184013817b099e02e46fb40f982460e3c07c818d00da0a9c3d7845906fe0a22153c7af01f206341e4847f054e105420d8d590fad11fe07c806f08fe16f4190447f879200740c6841b09f216ac30c80a103210a2620d8320831b0f1c3d740f982460e3c14480f900da06341bfc61d06fd0636144818d08b2177419044598f5e115e2c68538831b048c1c780f900da01bc14486af0de61ed464c8321031a121c0c8418d8b121eba07cc289031a1abc184869501f10dfe32f8c98831b01bc3d784590afe115c0138321151206342ee8123071e256c379837f193106360bb847f03190dfe34a837f047e0c1a2f0cadd160a0ddc55744f9817602f432642898cc2132424f828887b7151428d43638d461d22144c7730bbe1932139c6610991081e5978b6d166d02965c48d53170901be052878f00dd08063578c18814b343c05241298d2a1e0208bc75d12b6101c1fb83df09f21fbc3988701109625d436340c588960f6c5bb40a5822e17b42f28117018a12f409182010e7e045c14485ef0dea0ff4052843d071e0d8c2bf827312b6112c721820708960c1c75a82d902523b2c132893114350d8e062811705c71abc0a742898bb6045a139c57f12b60a2208bc06f0402045c1398203102a1f92139c06f018a045c171873f04e621dc1b144ed96563d4c2c58b4307be15d45bd4363824615fc21e80cf14422f2c32b8b1684e71774091806f022e09cc2bf873f087a256c144857f061a07845958bc8862b156418a4273840220c41b141179582031443b8117177a32a455a420783c21a8c42c8b2b1ea61d9c1398630822f045c39f85e10be20c340f086a310b21d9c7a9858b17f619c433c872b191a081c27683e10e8a33dc3958ca915251d16422872b0d6e2a522f0c0c510ee045c2f944b99bfa0c3208bc5df0e7e177437a830d03c2045c2f0852309723d4a2f0caa319522e2a1fbc95b0a46081e6548aa2822f045c2258f52818b081c2f682070be2179c1fb8b390e7e081c2f380c507ee2eec091875d0bba0c841c78749174a18ec3a287cf0a3a3c041d7c3af17710fde0628207024617c42ee8321071e1a8c308870f0fea06ac1fb880903c21782404c9f31d722d145ae8ece8feb1cfc10386a310b21d9c2ee830d03c22fec62f8b808403080418647498d4a34f44048b748bc32cac5a1434d86420fdc4f98eb91d9e099472340c5840e01bc2ee85ed19661aec37087af004e00742c684e300160d342d580c501920f1c81a42078e7e048c18681e1040610f4103857f12b60a2442c8767190e2f22103c20700de0b8e2f0830c85132b7c5598bb705c60a22103c30d0e7e) (ReplayFast.packedGroup 6 0x57c0a1815304de079c0e5806c80df0b4c10186ad012e1bbc37c806f04de2eb40e5c03b0ffe176c4dd406f85a61be4185814f05a61be437781cb0ffe092c0374203856e080a185c387070a18ba15bc97f047a0ada101c5ef0bb634a44bb8203109225f2184c6a303ca09a206ec7c3025e115c04c860d0cb6029406e43078d8a39b435a8ce900c2177c18d4143828632a465c89d885db0b1413b41d388b602b42d6869703a50b9e1b68451181e157a14ac56b0c8a0cda091c3df0245016e0038f7b00b60a544dc8b791d0e29aa14ac297000e0a5415382e7149606240848b4c85cf25944cb818909e233a2171c36d13ee1f0a157c3750c710a560038295055e053a15dc5870ccd0abe153818907a2140415380b70902054214ac6a11ede0a9c42183dd0ba6177c51f414f854e0f44280814f05290a9e3508734829f278435a814e852b001c4c68e6c850715d40f2858a831b06345a6427b8bbe114a11dc90b14ae16e4525404f9972013a10ec0270f05002636980cd018e1b5c1c7821d137600241158fb3038d087e352847683a716d42bc856681bb03740e9411d8f0a0472101c813043e0854101421f949629b41f18a3e840728644f983e313f107ee2128d9c83f30f64674411f8c321f0c0978a8b012a07d42af84510d3233b4156401d823e04f400c801d159207e434c8e0e83f302b4228846283eb16b41b78ae9094a0aea0cec619157610c4286800a82bf1bbc262411d90860472027c8ff13b227e45018527009d04767b68cb9131902de1f083dd1651025e377811c80df062c2af820280b717542f4806f03ea1ccc36285e50de6057c04b805b0d221a540fd819c812f1ccc0fa828300de057c04b80b70bca0c8428084d90d860fb410f89c900da00ec4888816816f02dc0614097812e057e037871119d102de1778aeb07f607ec323406f9ef633a405b806e82331a844f086730d6621144ed8118816f02dc2408732816f07d42f282830e6633a411d884903f202dc1ff815e84771a8430889e10e1e08ea0afc6230d5604840af842f04f6025400b42898ca611c43148b4085073dec00389e10d6626f45368e87170108ee359879f162108be177833483eb17a47bd81f4843f13641f6876d07f60fb43f341f599d221240fa8733068a09144e6420b8c4609da0facf7b19d21b143be873319d207d44244203941a08063b0819081cb0b0c072883c83f7086465541f982420e4a0fac3450765025e2c0805f07f61ccc1f6862d012d06760ce864683e30b1401d41aba08602ec3c9418d8a3e2d4a0a7c37b0311050e4c689e080d701ac401413d823e012c09741298a3e14ca091c5230789045e30f83f280c3018467440f1974626dc0dd8b0881d7039426540c98c563292062c3cd091102be11d8a0e81431a8c3d940978da622d2042ca01169602144d1409187c2158a03ac11b0bed01be58c87c6800f103c003406193c21acc35a87b8809f1ad41464007800e1794091806f015e013c1a9895b0eba001c2ed8060809f013c09180af071e001c03780910c3e01d2048c091000e013c3768123015e0e3c037835315da2ef45108075052a187447280c917922da43d5872510a232f421f8821173d01d603a853e8123001c02782e30afd013e091806f06a602bc027857f12b6001c1a88097176202443d088e4812f048c0378353009e15fc58b409195da252c55e81bf0f4e3c32030cd291cd9013e3698781000f01bc1a9804f0afe2f2c091806f06a6013c03080070142188c0484061800e07e404b804f0afe01bc1a98061019e03142bf8b8b0d4a195a062c1171441025e091804f0afe01bc1a98b1680c31754003404f80de0d4c04b8123009e01bc121835300c2256c58b84bb018a288204bcbcb00c31ccc003404f800e080c563400780de0d4c075857f1796048c037835301d615fc04b895b071e013c0678321000e108417d806104be07ec75c8b17048608c41238edf1d863814157803301e201a2030c57f00c1025e091806f06a6013c0758097022f07ec56340978afe2f2c04b86a30afe2f245e28a21162e323c56740eb800e048c0378353015e045c07581f500c32f2c4ad8bbd00c2288208bc0af024601bc1a9843d022e07ec30c80eb15da2c5c55e8f6f0f76335a08bc06f06a610f4057812301d6256c63040eb809e1bea060c923125a030449b40af80de08f456340a18afe28845768bcb162e2af447283b4812f15fc5de40618a822c5a027c5df000f01bc1a985f300de091c003806103f601bc027824300ba3dec1fe4061809e001c0378351047a08c4563830b1ef60ff404b82ed0d321a3c34d84f300c2173454481250a2d025e34c880508b60282027c12300de0d4c02781fb158e1bd41c7800704be102c2d182fb048608c402e80970afe02ba04bc09700dd031630c80ea815f256c0628dff1d6a3afc76d8847039a0a0c10540978c32024612180ea809f001c091804f0afe102c037835106a6090c11e8231158e0c2c1c786f512b6252c04880970c66168c0578eb71dba3b0476685bd078e203c3b4409783e21952027c587000e01bc11e823106161a3c027864309361732027c30b009e087c5868190809f013c04b85b6812320e42928b8709762be2043c0990055001e0378231047a090c043812306a60d447bd8ac70dea0e3c048800707fa02bc2de81170afe))))) (q (q (q (ReplayFast.packedGroup 6 0x4b40b381a902d2026c1b488b68353025415685aa82bf0ab4056412d8136033603c807d00ee22dc7bd88c7117e11cc3fe87d48053026c2a28029078212842a285491b9900a60af8545012a03341268545013600a436d854503523d1435486bb1bf6146c15d80c70add00a604d8029012a0594096802a82bf093437386e1072e057c0b1c08f012a026c0db816102ca1f0c1908029055a08220afc24d072e057c367846103520f1c1e583da82bf09341cb85450dce1b8404a809b189e058c0af802b1e8a06a41c18f1d1ca1058e047809b070a111c0b1845f0a1a3d1a1e0c12d08d10da6473807d00ee11cc3f186fd0c6a01e403d860306d2228a1cbc09b012a0e5c234868d02d201e403d88a3114e22521cbc54502590936354824d072e1b92126cfdb1f6201f403d8c891a8a09341f88d4a844301f403b807b0782088461743c1800e0ce21dec5ed11210ed62f685e711a50ebe489876507a505ce0b98fda86730ce46f743ab95c61f52037c61900dd0e9e0e088ee87430ce45e64397800e0ce21c9c07900f6229a1c7c5e710e50e2e7bd8306831b137c26d84dd00520634015427b99720a9c1e88501000e1b144f08ce90d6609ec47143898d5a096c6bd438793362bcc0dd8b50805300a41c2c6190b1e0e0e2fb83a70b550dfe33684c886f73b54774839b1d4d04561fe8403009604521b2c4e11e350d8e27285fe86670ccc4d54353820e2532033c19b092e019a1a2c52b0a4a2dca08bc1e1022d0a06291828086171ba418541cb8b1e072a002c0df0009067e1a3819e84830d141204351839a20ca1a6c03321210cf6210883a866b1f441b8432f9672179c3538b470baa215419742898e1e1c243808d2d07ba15cc14442bd8e8e300a13cc2bd04f1070e162838306860eaa09ec1c302790cce0848b72864b0f74153430b8dd6178210dc8fd139e041c50040b1939e2804058894c83bb04244a6416b8b061682041c66b0bca020c30e845b03ba16a40b586410ec5020e10d857f0105086e25884c10cda19843a38d7702d6086c3b14083810612f42f686d50c3a326453485ef06161e945d8877d1f150c2e36a85128107187436a8c990106151c18585ea864314342b542058a923c6a0fbc6ab0eed070e2c080ad03ee08140e18461005509560a58afc83e3025413c40d580a610a406a8fa103e108463b884170f1907fe2ed8bd682df1a3c0b741f1806a1d3a0f7c26700d506de0b4833282831a0c0a040cd83de057a064c1b70649028e2bd80c88077270c53940098c461a4c36986890d221a5436a85d50bca07fc1908211001201b4051827d048a090c0e340098d2a1a2436b81f1007603341c78009048609520cac195087501c60118070866713a44ab42e7887e1e42169c6a710a618d42e242d183fe16ea15fc6a50c750a561a18bf684731a9c65286790f39085e2a8848f0fb1084635585a10dba1a72044c7230111076e24e87408363085c0ed833681ef1a8c11c407386ae0b4415f82d3042212742e880f71e96133c03986050362051a0a2c3430c0d02c610189ce80e3160455886ab03a62aec05680b10cb61834038837105ce10c414a8f1b036504f631185810046017c0a280a90279093e1a4824e865f3db43598b3e825303cc28d40658252019218dc05900fa123481c43158a2e14642708f5c836f13f40db86c116050c362bb8f1f148a1fea185c68706e10bce315859482731bc419d41378d4e30fa098c139100504ae4f88707026204ac09b8ddc82631c1c0988dd285e32ce405b8b1c858f006441b42bb879a118a12bc61504ad03f635583eb07f2166c316802b095605cc17980fc856f1af40b7424b979223941258bc484af1604005424b8af6329211dc3eb07f218b211cc6a50d4e293a104ca291051080e500810912c1027604e84c880eb0bbc164861f016a0db41b8808f0716080c03a419d85de0db41b88389040606741638560840716340b282ad06ce025409741fb96d20f845c541f5816e15520a9c1e50d46054a0cfc2f1033d072e1778a6683671b4c15d40fd89ca03f20d5c6d30aad063604a8190808f011c20141438afe053c0a1809b02f9050e003814282fb02d411c812e809f001c027415f8bb211aa094c1290411054e42c89bf0b1504762418190809f3dec02740c1858a2372027c14f009e030408cc2c51a3503d60fa80b48183030407a83570e9a29ec38840f581821b143a6811d0c9103960fd8dac8183053c0278ac5009e1d3425b86b10a46295c65c8a0280df05f42af404f809e1d347bd818d0d8a1df439d80c10a5a16e45b9404f80de1194027806f058a1be4161855103660e5c14f80e50ab2177c08c40e58c32236c27a406f9ef6013c3e9806e814f10ac0c5406f909233a2027c14f0de201bc2c880f50c4e013c45080a70d2613fc39081ab0321013e072846501ca053c0e5804e81cb01bc2c880f50c4e1bc407288a1014e2f340a9875081cb01bc072804e81eb057c232806f01ca053c07a820181be064207ac15f0df20e141c3806f0d8a157c24f867701ea169a0afc14f02be08040e5c2d1057e062c10181cb035a0b0a101c75f096508060af814f009e130c3db404f8e5e013a0afc14f00de057c16882bf04ae32540e5c18b040205da0afc06f02a61be2027c04f0475054e3ff8c95103101be10186ad029e025c37782d300de) (ReplayFast.packedGroup 6 0x5be0038a3f132a2c6c2808b2882d72a440038a3f05b61adc0a28b3909ce33dc51183d109de135427f8b2882b7051459c815b050627ca0adc007147d040e0838102816f001c51f815b016e2cd44f940b78c4a2c74370813f1ef632cc4908b29016e0d4a0adc145167105562ee813e828b179c09f4141838204fe5a386b101fe2d1a037c06f0b0e114209ec2311af504b617a8370822b0c1c0fc40ef8a4603ba088c5e3022903161e180c4821f3dec3c5407380e62372086c15d0761011602281ae82071e7433d825282030fb40b54009801207da07fcf33008b3dec02240ef8a522dca022cf6d0d6619d433886cd008a2e040808523167e03fc2f48bb4808b03bc36685df008a2122080c0070ba503fe2e082a081df05143668f6d0d661b143be85df0f7d02ce0598390805300a410840d580520352076c029069903ae014843680ab00a402a40e980520682070c0290fe1034601488bc816700a430440a38052420a040c029056901f6014877a80ef00a47d2400f801e35ea033ca53027e252a031c1410959015e0f28cce806f14743f54031831a13fa00fc0e11e150046008801f165a177c58c8b94803f007c008cb9f0022179c5c8401f99d200445c8801f0bce2e7a00fc523003d0046008801f9ef62daa008c01f00622e7c0088b4f07c20a042f78b2c806317b400f401189d61b140188007002100c6018827b158a2822018c4bd003f001c00f8b9f09d629740088cb914120a9c1f08ac5169d007e2f8801f000e297200fcb9d165a0f7c7a981e103ca282400f85bb169e27bc5cd861905122f3a00fc1dd134d00465b589a714ba04240c48b9e801f0054633400d826a003c006842100c6019c0cd818101a200c438e86d1038a159438c87e1113e11b4196859d006e0c4402b82a500220dfc76c401184863b92007c0310e321f840cd818101a21c7436881c5113e167401b8311001a018c033856508da0cb4381871700a6122c24782a9022201dc21080eb1dc9003601480670336060406880310e3a1b4438c87e1113e0cb433e87030e2e3fbc2ce803706221bfc006810d0222004400780e901de03b435282bf179e235430587130e361c9423781ed003e01f413182a50c0242442498081063a0c6435b820e81033fbc1068080803f066c1888fef0f621de4029882b04d2246c249801f06ee09441388081810216cc33885b0810315f4674860f1e55007e145825d070233fc2fe820f0ce20c7a006c19b03020344018871d0da2007c03180670e321f8444f832d0e061ae438b87b10b3a00dc18880530d4e21643088f670e1201dc03e800d010209941458cc5148e0e02040c6a7061209a40f18080801b11c4006828f1dca08a476240818102004408083e6810300a4040810e80ef00a435386110e1221647b380d1030200dc13382a500ee0bf4006810105be11c4040c3d50bf5018e014819b03020344018871d0da2071438c87e1113e11b4196859d006e0c440318263054a4244249856504e610cc7684077821e0444076899080c7007c01b818103360c4401887190e0601f412180770336060406880310e3a1b4438c87e1113e11b419687171fe21de401b83110dfe1674031807f010202cc249848f0e7a26cc6b08ec714763b8473d8ee301e635247a284a10a9217d40518d610a1e048434e81d7112e0c1417c8ebb06be074412e40a394260c8c14e408186ea014c48d878680ef00a40cd818101a200c438e86d1038a1c5c040803706220b540ad83790aa64242033c0290336060401887190e0600dc18886ff00a6125c03380a300ad007e0cd81810b3a00dc188801f00ed028e149807d873a1d2c14882bf0221007e12f803103021c74368832d054a0e646bc8ed71e6e007c1498ef680ef00a40cd818101a200c438e86d1065a00dc18883990b3a097c03f9091092e3bdc00f8a42805300a403b88431eda1acc47086cd1ef622fc29185df116501ee30b8455093e169203cc13d02a901de3858029800e01dc03c8f7b005101e61d38077000e230c446407780ee01f44454077841201dc03d80790146244c3c4872910be2342051c00711de0ef44778079014608243538404814717b4466407991de05ec03c80ff0146213c43440a391de05ec03c80ff01460e3a07fcaa10bce226c46c80a380ee01ec0f9407982f60824477807700f606d4081812d04da0ed2014c029074e01e403b887f111a241c452407d814623bc01483a700f201f403b80ff118e220c45488d11ef622fc3ea84d71002061439c81b5120e21ec44a835502de2f9a07fc02911060e9c051807900fa01dc46388a90376061426b8f7b117d028e0bd80a304120e9c45480ff02e6234207fc85f0eae3d9c5998adb117d028e10486a7035223bc1d3807d00ee01ec45188a9113603fc37386e911d2234442f81bb0eb21ca438487c108e60e7c45b837503a6093c47380a311c103fe1d388a904120bec03c817311a206ec1d080ff117d05ce17d88ef005205cc19c42098052220a0d4c0290352001c1c9887c83532b6c03c8077117e06a43d68729120e05ea0d4c86d02f7001c44a402991de0e9c1108007115200a42f6807700f6222c44a88e90d4e09aa096c07700f60eba066c1610b8d00a60c880291fb60334373861f04de2e5c03c807d118e0eac45f40cd81360334014817b193900a612686e10052)) (q (ReplayFast.packedGroup 6 0x4162014cc11016e3584014800503fe003401480050cc2370c6dc84910a16326c1438d7b047a344403e8cea805300c435586ad005a00a2017c0310d561ab4014c3fd005100b601880291b5a1aac35682c708da003400280b70cfe1a146b084bd08f2120c06b8db9189200bc28b8c570a6a020c10982d702f20222006c67f0d0a003428840299a6a0392006c6df0ae200b40028039147a0034330805100b2367401a803f093601541e38217004e19fc02986510d0a14541188d3100c23f7c6c6802919d5018609380e9033633aa02cc0310852005463640558bb6107a006c03f147a00e405b86ab0d5a0ff424183bf0bc604442698061189231e40068cea805b28f40188039000a02dc35586ad1ac2109c0758d5b07fa0efc026802d097a0444030403f9b8202dc6b28a3d006200e400286ab0d5a10a42138da11b620ff4241804d08da12f4625803f1a25014651e86df0d5215c40a48388807f0d140f74039896a3042019c5ef0061004e2ef8030800b19fc342800509360142002c013084200140a280391a2210e42198d9d006600fc09e8d30807f36b433f86850a6201646e14039807e004c0a2806300ca10e4057808b084201ac38b8fe31fde01a421080b70072356c68e8d57076e015201cc421062e00e44138d2681170514009803f00c6019421c80af084208c403587171fc635c44138d6e80d702dc3a78b6319a101a62108d09104e3412032c4330025018e009843300d60014034867f0d0a14443cd85a30116005400286a900c6033c63e40638eb61b7c35486ad0d0a018c3b984cf00ca036c0de8394811700140a286df0d0a04fc3ad80db0116215c2bf8063099d022e05b867f0dbe1a141ab81bd0abe1574124406b828a00140098069016e1a0c33f86e30d0a130c6cf85f703b60a6c124851700d60c9c2bf406b8dc61a0c2fb80b704ee168c35480cf1ad2345c6a68261144101a62d1867f0d0a01663ef8510807f004c219803f0cfe1a14028c49d0a2100fe00984330872051400284210bbe1f3460b806900a1004e0028145016e1aac354869f006217cc2d1805917f230445f6806b180a108c604849b0b7a170c60b8bf1062e20343b78bd9162a037c01f84cd181a11b40098bf480d72fb460880b717f21aac35686e307fa120c236827d17b2018404584af097e1c9c69b8bef01960c5c14d8bf080b3051426986ab0d52051405b85f30b4601642e185bd00d6028c233801501b2318a051c0310d561aa40a285f30b4601642de85c300d610a40758d27062e3fbc38b80a280d7126c05b869f1ac2370c6988351101a1dbc6248b1501be00fc23384cd1b72367423680131a8d016601880b70d561ab434f80d100d60162034c23117f900e605b8d5b062e34aa002c0050bbe00e2019c4210b4602dc6088d611b5a10e401980d71b3a01a41db87171fc63fbc20684951b8616fc6988055839a359a01cc055000a168c0a280b70d561ab434f803101a200e460880599ac236b42128d9d07fa120c6248d7b101a08c469840398062051405b86ab0d5a01ac5fc8c0118120a1402c8423180a0ff423c848308da30345ec848d0072034c13380ab03322fa2035c031016e1aac35486ad0dc610a42138d951ab60ff4241846d04fa3104133806b024e0cf2068cbed1a12109c6884055828a134c00286ab086600c42e185bd0936168c356869f00aa034426683fd01be0354075c0b717f210a46ab40d1806200142d180b701a22fe46b48d1d085235b46ab8fef09061c5c618813118c5034600285a301a2005406c40d581aa10a45f8880d17b1036634f8c5d101a000206ac69f1a4e203461e40d18062119c0688d2708522fc2068c5a3039a05fc7f78717096a028e35486ad12d614bc07c4055816e001421985bd0b86168c34f8c111ac236346e18d3101ae0a146b6880d17de3efc624803f1b72124406880551b82142c64d406180621ab40778d0280a330146048bed0a622fc2002c14502aa02bc35586a90d3e17cc21084330282035400284b700a2035c03487190e3a1c7c3f086d10f2a03ac06b846d016e1b7c1d8808b0146018466e8ce3184e11ec0d28ce6814736046c28c3908f606946c440618276035c35586a90d5a1abc0cc839b037220ac0e48afb02f2147c07881e51461014635480b70d5617cc25b846d086610840a280af180a2fa46008c0917da036436c82850332018402c83b717b211ec606848d063600a40518077206e1f2c58a83bb07ca13dc2264005828a1aac35485f308660504028800481d734246808cc703321dc409d80eb196103566888c111b1a33ac06b80690e3e1e544038d4680a300546888c111b1a33ac142839b00a2218c09a82b1189205e412f895e800b02bc62c8c6d18e231a462a8bdd18f20a140cc839b027603541588311091a097c133817918ea00140004141816e358400a8c62815f0504602804117d9018635686a90d5617cc21080b70dc601fc133808b04fa1c9c37f82b3182219240578bfd068e01820aac6ab0d5210e42f94145847a003a0a0c0350066341209fc6ad0d52019205bc243001d00c60aa8b3f000e28fc1978007147e1a9c0188b4302b602dc09f86110bda0bcc5a2403182b6051459c814115e205ac01882ef02de060c171416f828a148459c4031800e28fc0a28b3902b62b3416e84e707a205bc562803105e1) (ReplayFast.packedGroup 6 0x289c098415d8046003c222812700923dec06d81230aea036426b80070116073c5f1813106fa08bc05541278bea003c091857501c2033c5e040238baa05042f280070116008c05782d10246033c09380de828305140c541398baa033a095c4d701b1049e38a83f4819b026c0a080cd0ec5013e1a1804e821b332405540438606181c1a180ab000e0c0c04580431445013e027879c80870c0c0398043000e01e60458109018901ce7bd80d880870b0c0c586f1035a01cc021855b021901ce1a183b30ab60572021c3750de201cc0c580090322417c5098303026201e4021812a80f30c0c37880730262001c0048f7b024e062c0a58079027202b4007808b03ca041c37b80d280eb01d40ab40a590ae02942684077828601da0b9c4d7061900c6216803082df1094018416d884e00c20b5c429006105a6292803082cf108c018415b8a3a00c20acc53502ed00462a6801082af153c008415588c200420a7c5590021051e0b68010828b05a4008414389c200420a0c61f04f104fe10c81b0825b1754007410598d609547ba40d5820a0d0409840d187a22d6c01840c1800e022a050c0491109020e1998a64809f0b7416d80d480933dec027401d8092007202ac015013211f432e404f8c3e21bc02a804f0bca07ac091800f0aea078408a80a0809f01ac01e81e1000e01541ba80af0bca003c02780c1029605a400880d90106037a060c37105b202464c8808a8107135c048407d85ee33b2027c00f13a2013c3aa807c80ab001c36b80831a3619bc02a40b793a20dd417783710c763cdc0a5873901a203fc0c340838bde020c2f2800e810700c4041801100d600f406080af03d6048c1ba85750b22274442c82a10ff20f7c05b8b72818327440358375007a27bc03ec07d16e502de534800f167a01f657d8f75016d013e0968f7301dd01164e580ae807b00f425e803d00120b3430f84c70b9500f6377861f007a013c022403d8bde00f4060807d04b61bbc30f811118f60112060c6ef018101f603e813d8bca02bc1d1800e8277059c00841358bca2cd400741338baa048a007c00f177902a600780a8810b003c0424067801e019a098c00f129504b60078386824f003c10d40b1801e02c201dc00f0075048e0078bc48233003c1254115801e07ea089c00f040504460078360819f003c067410f801e256a07fc00f0d9103e600788ea81e3003c52440ef801e2bca076c00f16c903ae0078a5481d3003c50040e5801e2c5a070c00f1795037e0078b6881bb003c57640db801e2ec206cc00f1715035e00789e281ab003c53f40d3801e2b52068c00f130d032e0078978818b003c4e240b7801e268a057c00f1791028e42c8f67014502b6007815916be2ef2055c00f1579029e0078a208117003c53b407589b60042007c0ff05d6003a02cc075033900fe369803f08a202b44ef805901590136369804d0115020622b836680ef152c008406d833e019201bc0370061013e02786dd05d9013e36d80c1047e071c36a86d3009e01b408982c51fcd013e36a86d304be0e640c883a50446029c0ca808f0136110c0ab903f200240ac2eb8537009e19440f38081091e1122027c1570da60e64325848b00ed00260048f7b0de20a5400387d30156013c55a8b79127e29ac35a86cb0a860042055c77f06b21f4c4a582c501561be4053812a8157091c3bf401387be004a054c0ab048202a43408b8a8157001c53b40a982322712051c5cf0f31001600280c4812f00141b1408b800a06ca044c005035501f6002809680f300143da406b800a0b02034c0050759005e002801680cb00142554063800a0752030c0050531016e002817480b300141eb4055800a3c8a029c005059501460028f3e809b001460a4045800a1b9201fc0050d3900e630c8c03057a175c251403585de01e2007c00f0d42175442a8044801f001c007402f83ea00c2007c039005e00d4018803f029e15fc0268ac50316052c02886b51eda210c3d484fb0662003c2848123002206dc568400f800a1ad41c5857f0da60eb452b8ad7001e2662028caa307be0a02026c0511546050c291876b009a337a028c14f02860c9435a8f6d109a1d2c42184fb0f52204c02883df024616640088d7f00a6271c2828a2e80a708544fc4051948208544fa404d944a08544e9403f9ef600c401a802f15f6148c01f8143051a2bd201fc6b5150900e614b80359ef600c44d0852316f100be017804f0062043c0278753006900be7bd804f12ee2ad45dd86b5005e045201ac03d009e29aa019c52b0061003e0f087c3055e003a017c357067e0eca016c6a310b22d54050402987be00ca012c3df006100562c7802505ea04b40548e0c801f15fc30c836f01ba04bc0b1805a801b39a42c1858507f60cd2002c005048e003a002c00d0bde0012006c00d002a142c0144015802a00d400284bd005d00a60148031006a10a435586ad002a001425e83fd1922003466e819701d619846d282870266035c253867f0ab20e346cc849101c203b469382271a09005633f80290d5a1aa4342800d006200d421380390a2e005435582070d5e238c12d8429007e069c0a380df119200b40ec403f805200c401a867f0d5a1a1400684270072145c24e8015085202dc6368c6309061f140268b990b4603642694039802a142c6384035896a00a2016c0b70dc6))) (q (q (ReplayFast.packedGroup 6 0x22c16e802701ca024400f4027815e048c0c98823105e2b3c072400d801a0372011c01501c10036031800c803b00740028000803b043c06e82d30181005600a801d01b2036c2f785e502b607a4007401d81b2001c04589e70bca003c00e879903c2079438280a6803b17940078015004601ec013801d01ad009e2f2800f0dda0224022401d8bca0072011c015000e077401680cb03ca0044058401d85ca003a00cc5e500a1005606c85e50052003a009c023000a030a008c00b00d6004409e800701b600ac06c80e5000a031401a800f0d46041406a80788023002c024800515d20db417b8011002602e4040861f0592172a009cae90c7e046c167804b0169004636b805b0f85002e009800b016a04bc11a8013001602d4097823700ce004c005812f00220bbc1b8800501e607f400c400b802600446018619000a01fc00a8f8100160264046801d0b960a8c05b400b800a004c008801505de0dc43f68619003203ec079804d00161a2c033822b044a1f0a00cc2ef06e21fb44e08619055a057c005820500990056009801105de0dc43f68619000a005400c8027028e00e404f80bd00c100e6009861900220054177837101f6300c19380930e8e00e422a85a909522b0a00ac005007e005422b8086807f00141778c030652186401f82ad011a090c2e54011800a004c02080070116031400880d880970db417b836f00aa16b2020c61900821a6417b85ab00a60dbc0be804b00ab02e4046817102aa1832029c0410d3218642d5885702fa012e02a801c8083186419b836d086202ec615829f0b9602d402a85a880273dec0708035015e003c35180130246184427382f30c4a0452009c007006a003c351800510b21fe47b3808b01b201e40098b7e806b03047bd8005018a179401a80af009603643538f6f10a61bf407088591ece20bc40e830f02122c6c64181dd017e18f433c867503c201041e883a901ca03e409180cf1a3e16bc13f83b90165012e17d802b8056036201ac2fb0bca01c401a80730057001404580c50023042403440018002008c061800d002201ec30d86211ef6012c00380f1005629d2008c143029e0514008404b8002008c06186a7015e01ec00686210dc23dec06c80df0ae2214c2a8814f1ed61f2201dc6a710b23d9c18081e10bd2034402f40018002030417d8f7b0096044c09a803a8097029c00080c101c2179402940018136029c04782ef01821a9c17d80a10152030409b80a7011e0bbc06086d71ef607840f281cb001e160402f806507a203f4025894d010a0002054c09b014e023c177865101820bec35380af10b23d9c0508e73001e04e435381371ede20bc5ae823881433dec08880ff02420d1c4ea8c4c8137301c047409183ca04b2047c0c10d4e21647b3810d01823dec17d807980f2036203ac22d001d01a651180aa80b3033c08c405382a6003a028c413001d00ae057844501d6135c4e888530c22316c37e87090296347c09185d500ea003a011c07b0c2a0036015807b0046050400680d90d4a062c0a58ad9087e22043148cb101c1008e01580230282003406c84d70d4a01ec05780ab000e022c16d8cff026500ae2f2807a8047003406c86a505de008c1b9837500b233bc0728c4d01c1008e0b0807b0dae008c19d85e5180e1bcc3f6818e8047052c0a0800d01b21a9403d802315b210fc3ed40238296001402986d7018601440578141001a036426b86a500b2316c077802301d900360c586d7000a01ec04781e1020200342d083fb046605040b2806901860144015860d027e077a006c6990019023e003807b000a1b5c04780510186062c0b284d90122167c17a836b029a193a048c6d700a2030c46b85e505c2095a047c07b0bca016404580e501c21a9c4ce863b01560bbc155874b0b2d01f64bb813080f7001c045800f166a016203ac3e1167611d2034c8250b56129428340638dc2001430b80ac80c3141c17f4059800a029a011c2ef0d4a302c6264009855a01ea002c0610012062c0b0816500d2001405780590c3230ac3cb8062800b062c030800900d205140b0814b0046003c0028c2b1a3601f2002c18b00d20dac0b286d70d8601d4312809b0b7600141b340759ef6008c007818b028a052c03a40699ef60db40c581450256008c0078cdb00460ba4045818b05b205140a5800f0d463d9c03480af05fa316c0f085bb01bd01a67b3806105d2022c16c818b00121b5c0348e310c32058c097406f9e063c1429d8e9280c32b1406f8023001e1a8c047806102863dec0ab811505cd01865628061015e037c2228023001e037c35187911ef60452030c08f00c218641b8836f05b20ba41ba806f0122022c07281e11f5a0a42047c06102c202842c3832108a2023c15c80b4814305140a58ac50046003c057807d9ef601d606f80d9022a05ca030c07d028a01842e380de80c301f40a281230046003c23680a101c2018405780cf024e039c21f807502290286024836e80fb02a40578061014201241b68ae906de0b6431f864102c2045c04840618046003c0308619024615d436b80e100fa20bc409859317f604540f088a1023e1bca03ec07d0c32194c32c86290546018e0f885c880c3186436b809b00c6033468d86f300c203d2054c12301b6008c007815d01be189403180cd0de6038400382f301161fbc7bd80d90152) (ReplayFast.packedGroup 5 0x25c52f800302b20004008824500bd0006000805300dd000e34d800f0042000a006c0050822003400f401389362f5c009404d80920c547a58518803f3b9c769839b1d49006e01284e6800300040ad805080130074004820109a1002624e8009009a1322004c49d0932126c25784010036002441680c3018e012403b801f0315017e0068ee680a701440128052802b005405240018616000202dc2b70001016600a80c880ab005412c4053802a1d72028c015080d013e69c8000809b2aac000404b97260002024c6bb0001011600a8b008087005457d4041802a28ca01fc015160d00f600a8b0e807700544f44039802a2c2a01ac35b000100ce43b8000806305a40198b7280573dec00085e716e62e9401280010bba139c5d54029805200745bc4029800e00040158b7310ee0d240158b7314ae2a8c00081a3005100b61a4800080570054000802b15f606ec0038a57005a32cc220822d05460aac0f08c4f140500b6000800714ae054472c834914462a8a015c0010bda2e22014c2db02a21e72013c0250fed008e01287f2803f05642728128803b179c00040198be2000200ac1c10001004e64984c8802300440098e0102d63bf2009c16702de380a008cefb1bfe05b477c400f86ca0dc2006c37b02ce1c32005c5dd000100162f680019ef6030400680dd000a0bec03c86a70c761d0c005800103860432006c00505f601e464f4005801a001406e86a70c761d0c1f7800d00160b14007835714de09da007c13106560362006c00b0086003c353801300221754006865100b1004600a82dd00221a9c31b87370e5a003c0bc800b0732036c06c803b02b60cac08580190ad215b40f0819b0622017c1e880308033331400ac01301b900462f4800f80ea00ac007400d8016038401e8011001a004c060801501d20064069401581820074070800b020e01f2006c0070016003400a801d800e022c070800b007a0004027800c802b0d5c08840118086002a006c0e112fe002e00680d900160304352863b0e86031418980dc801700540058000801b0034072802301b2037c00880a7179e1c3c7874011802203745e78701000e022c66281e1003a0a8c00f87c3015d007e3de820b001d007600880dd000e022c66281e10d4a214c7b58bcf0e121c040c8818b00fe02540a588a7003a02bc51c813b0f7a003c31186650b420f441a585f908e900761a7821f001d0036003808b001a03641958131003e009c00e8cc503c2017c11d83f90b021b4c0364027804e003c014802b83ca029a014ccc50019009e00389d1004e003200fc00713a2003400f80278146022a00fc0af000e003401180a704a2)) (q (ReplayFast.packedGroup 4 0x5a40128f7b03d2295a000c2430001003611e8000801300d40004005805a0002001c0291349000600c800100b600740058f7b001200140018042800b0034004800100b63dec00e8007000a1324005800f14ca2dcc5d08b35004a1e147a98a0b129a20bc0f082750105003e0048f7b00162e04004800100b6001400e800b0992056c75481bb037e00dc49c89b1139a067c009400d80123dec000805b001600145d3803d001e2df2004c0110002016c015800d001608747bd8005003a13245bc815b1d5206ec0df89b9127e00244e68013824213cc21a80168023003400e80071ef603dc002800100b6002c02786e11baa00ac7bd83d1004a004c0268121125a00c41ae400f803a002c0028001009e1b8402d815b1d5206fc00780131de6013401281211275003e2648f3d09060134090819100b100367bd80430002016c00284c9003a001c01580390082056c01280271de6047402a4001803a002c002800700023dec01980430992000c01580390082056c013805505062b1401d4003808a00dc01f4001800a000401980148003007400580051ef60124019841d00023cf4163804d024a000c2888f4b01c60522001cf7b003a138c02381488003012c36d86e1000a00cc264841d00923dec00e800b0026003405e8499093a027403b8de90a22) (q (ReplayFast.packedGroup 2 0xb6c0114001802200340008019001e000c7bd800f003a2de408180148007001400d8f7b0aea004c00140118032003c00881690036005600e8009127d00467bd801d000a2de42ba80110027015c55140119ef600745bc800d00020064001cf7b0006280c02e802f09cd003e7bd8019001200744858a6b14ae) (ReplayFast.packedGroup 1 0x19000e0074005800300020032001c0050012003c0008bb5156e000c4a0400d9ef62e02001c10702d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31772 : (runProg 6 (evenMask 217) (s31772,get4 s31772 0) p31772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h80 h84 h85 h94 h104 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31772 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z5275,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1761,Z5994,Z1761,Z1761⟩,⟨(R (R Z2743 u54 54) u61 61),Z6849,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z259,Z4098,Z259,Z259⟩,⟨(R u7 Z1132 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1962 104),Z6172,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2950 121),Z7275,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z450,Z4787,Z450,Z450⟩,⟨(R Z1312 u28 28),Z5633,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z6366,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3323,(R Z7793 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨(R Z1579 u63 63),(R (R Z5782 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2538 121),Z6570,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R (R Z5312 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,Z6036,Z1818,Z1818⟩,⟨(R u126 Z2815 126),(R (R Z6891 u28 28) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4418 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1177 u85 85),Z5471,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u71 Z2016 71),Z6232,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7437 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4848 u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1366 u28 28),Z5666,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2255,(R Z6410 u28 28),Z2255,Z2255⟩,Z3359⟩,⟨⟨(R u7 Z720 7),Z5017,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5838,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2611,Z6618,Z2611,Z2611⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5363,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,Z6074,Z1873,Z1873⟩,⟨Z2855,(R (R Z6997 u28 28) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z328 71),Z4633,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),Z5510,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2072 104),(R Z6280 u108 108),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3059 121),(R Z7601 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z594 u74 74) u80 80) u108 108),(R (R Z4897 u63 63) u127 127),(R (R (R Z594 u74 74) u80 80) u108 108),(R (R (R Z594 u74 74) u80 80) u108 108)⟩,⟨Z1423,Z5703,Z1423,Z1423⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6464 u85 85),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3424⟩,⟨⟨Z778,(R (R Z5053 u63 63) u127 127),Z778,Z778⟩,⟨(R u65 Z1692 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2647 116),(R Z6690 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5399,Z1077,Z1077⟩,⟨Z1914,(R (R Z6124 u74 74) u85 85),Z1914,Z1914⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R Z7128 u28 28) u74 74),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4707 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R (R Z5576 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6321 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7714 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z628,Z4935,Z628,Z628⟩,⟨Z1461,Z5748,Z1461,Z1461⟩,⟨(R u107 Z2440 107),(R Z6518 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3470⟩,⟨⟨Z864,Z5231,Z864,Z864⟩,⟨Z1729,Z5962,Z1729,Z1729⟩,⟨(R u116 Z2703 116),Z6756,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3760,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R (R Z5291 u63 63) u127 127),Z917,Z917⟩,⟨Z1771,Z6002,Z1771,Z1771⟩,⟨Z2766,Z6857,Z2766,Z2766⟩⟩,⟨⟨Z269,Z4239,Z269,Z269⟩,⟨(R u7 Z1141 7),Z5446,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1975 u110 110),(R Z6188 u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2954 121),(R Z7300 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z459,Z4797,Z459,Z459⟩,⟨(R (R Z1337 u74 74) u94 94),Z5641,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u107 Z2232 107),Z6374,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3328,(R Z7839 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z4990 u63 63) u127 127),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1590,(R (R Z5787 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2547 121),Z6578,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z5319,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1833,(R Z6044 u80 80),Z1833,Z1833⟩,⟨Z2825,(R Z6895 u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4467 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,Z5489,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z6240,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,Z4863,Z547,Z547⟩,⟨Z1374,(R (R Z5671 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2259,Z6420,Z2259,Z2259⟩,Z3376⟩,⟨⟨(R u71 Z742 71),Z5036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,Z5845,Z1641,Z1641⟩,⟨Z2630,Z6630,Z2630,Z2630⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z5371,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,(R Z6086 u108 108),Z1888,Z1888⟩,⟨(R Z2873 u127 127),Z7009,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4650,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),Z5524,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2077 104),(R Z6296 u80 80),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z7648 u28 28) u85 85) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z598 u74 74) u80 80) u108 108),(R (R Z4902 u63 63) u127 127),(R (R (R Z598 u74 74) u80 80) u108 108),(R (R (R Z598 u74 74) u80 80) u108 108)⟩,⟨(R u84 Z1429 84),Z5713,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,(R (R Z6480 u85 85) u108 108),Z2339,Z2339⟩,Z3430⟩,⟨⟨Z783,Z5198,Z783,Z783⟩,⟨(R u65 Z1701 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,(R Z6713 u74 74),Z2657,Z2657⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3991,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5406,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1922 u69 69),(R Z6134 u74 74),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R (R Z7148 u74 74) u108 108),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4727 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),(R Z6328 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),(R Z7734 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,Z4947,Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5752 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6530,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3491⟩,⟨⟨(R Z885 u20 20),(R (R Z5246 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,(R Z5970 u80 80),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6772,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R (R Z5297 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1790 u43 43),(R Z6014 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2771 u85 85),(R Z6870 u108 108),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨Z288,Z4303,Z288,Z288⟩,⟨(R u7 Z1148 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6202,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z7370,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z466,(R (R Z4825 u63 63) u127 127),Z466,Z466⟩,⟨Z1352,(R (R Z5646 u63 63) u127 127),Z1352,Z1352⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6386 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3337⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z4998,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R Z1602 u127 127),(R (R Z5827 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2560,Z6592,Z2560,Z2560⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5350,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1847 116),Z6058,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2831,(R Z6913 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4510 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z5495,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2059 104),Z6252,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3018,(R (R Z7508 u85 85) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z553,Z4885,Z553,Z553⟩,⟨Z1388,Z5689,Z1388,Z1388⟩,⟨(R Z2264 u43 43),(R Z6434 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3385⟩,⟨⟨(R u71 Z749 71),Z5042,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5852 u63 63) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2636 u52 52),Z6642,(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3606⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1032,Z5377,Z1032,Z1032⟩,⟨Z1897,(R Z6104 u74 74),Z1897,Z1897⟩,⟨Z2878,(R Z7046 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4671 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2081 104),(R Z6306 u80 80),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z3120 u108 108),(R (R Z7669 u85 85) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z606,Z4925,Z606,Z606⟩,⟨(R u84 Z1434 84),Z5736,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,Z3446⟩,⟨⟨(R u1 Z823 1),(R (R Z5207 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5918,Z1712,Z1712⟩,⟨(R u116 Z2694 116),(R Z6731 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4022,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1114,(R (R Z5414 u63 63) u127 127),Z1114,Z1114⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6142 u74 74),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4748,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5597 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z6346 u80 80),Z2151,Z2151⟩,⟨(R u126 Z3306 126),(R Z7740 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4965 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5772,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6542 u28 28),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3501⟩,⟨⟨(R u84 Z892 84),Z5256,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1750,Z5978,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6789 u80 80) u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z945 84),(R (R Z5306 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1802 107),Z6028,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2807 126),(R Z6887 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z292,Z4322,Z292,Z292⟩,⟨(R u71 Z1165 71),Z5466,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6212,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2962 121),(R Z7416 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4837 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1362 u28 28),Z5659,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6400,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3352⟩,⟨⟨(R u7 Z713 7),Z5008,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5833,Z1606,Z1606⟩,⟨(R (R Z2586 u52 52) u54 54),Z6606,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5356,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6066,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R Z2850 u63 63),(R Z6939 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4562,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),(R (R Z5505 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2068 104),Z6264,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z3043 u43 43) u63 63),Z7538,(R (R Z3043 u43 43) u63 63),(R (R Z3043 u43 43) u63 63)⟩⟩,⟨⟨Z561,Z4889,Z561,Z561⟩,⟨Z1392,(R (R Z5697 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2308,(R Z6452 u85 85),Z2308,Z2308⟩,Z3412⟩,⟨⟨Z772,(R (R Z5046 u63 63) u127 127),Z772,Z772⟩,⟨(R u1 Z1666 1),(R (R Z5859 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2643 116),(R Z6658 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5392,Z1046,Z1046⟩,⟨Z1903,(R Z6114 u74 74),Z1903,Z1903⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R Z7072 u28 28) u74 74) u80 80),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4691 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5562,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6314 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7696 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z620,Z4931,Z620,Z620⟩,⟨(R u84 Z1438 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2428 107),Z6504,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3455⟩,⟨⟨(R u65 Z847 65),(R (R Z5221 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,Z5954,Z1720,Z1720⟩,⟨(R u116 Z2698 116),(R (R Z6744 u74 74) u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4046 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1126 u85 85) u94 94),Z5418,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u104 Z1951 104),(R (R Z6154 u74 74) u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2946 57),(R Z7223 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4774,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,Z5615,Z1282,Z1282⟩,⟨(R Z2162 u46 46),Z6358,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3319,Z7769,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4977,Z652,Z652⟩,⟨Z1555,(R (R Z5778 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u57 Z2515 57),(R (R Z6553 u28 28) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3517⟩,⟨⟨Z899,(R (R Z5267 u63 63) u127 127),Z899,Z899⟩,⟨Z1757,Z5986,Z1757,Z1757⟩,⟨Z2735,(R Z6839 u28 28),Z2735,Z2735⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R (R Z5276 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1762,Z5996,Z1762,Z1762⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6852 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z265,(R (R Z4119 u63 63) u127 127),Z265,Z265⟩,⟨(R u7 Z1135 7),Z5431,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1963 104),(R Z6176 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2951 121),(R Z7287 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z452,Z4793,Z452,Z452⟩,⟨(R (R Z1314 u28 28) u30 30),Z5635,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z6368,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3324,(R Z7804 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4987,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1580,Z5784,Z1580,Z1580⟩,⟨(R u121 Z2541 121),Z6572,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),Z5315,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1820,Z6038,Z1820,Z1820⟩,⟨(R u126 Z2816 126),(R Z6892 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4419 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1182,(R (R Z5472 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z6234 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7444 u28 28) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4858 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1370,Z5668,Z1370,Z1370⟩,⟨Z2256,(R Z6412 u28 28),Z2256,Z2256⟩,Z3372⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5841,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6620,Z2613,Z2613⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5365,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1876,Z6076,Z1876,Z1876⟩,⟨Z2863,Z7001,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),Z4634,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,Z5513,Z1217,Z1217⟩,⟨(R u104 Z2074 104),Z6284,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7604,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R (R Z595 u74 74) u80 80) u108 108),Z4899,(R (R (R Z595 u74 74) u80 80) u108 108),(R (R (R Z595 u74 74) u80 80) u108 108)⟩,⟨(R u84 Z1425 84),(R (R Z5704 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6468 u85 85),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩,⟨⟨Z779,Z5054,Z779,Z779⟩,⟨(R u65 Z1694 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2649 116),(R Z6698 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,⟨Z1079,Z5401,Z1079,Z1079⟩,⟨(R Z1919 u69 69),(R Z6126 u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 Z2911 116),(R Z7137 u74 74),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4709,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1248 57),Z5577,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6322 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7719 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z629,(R (R Z4936 u63 63) u127 127),Z629,Z629⟩,⟨Z1464,(R (R Z5749 u63 63) u127 127),Z1464,Z1464⟩,⟨(R Z2451 u127 127),(R Z6520 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3471⟩,⟨⟨Z869,Z5233,Z869,Z869⟩,⟨Z1734,Z5964,Z1734,Z1734⟩,⟨(R u116 Z2704 116),Z6757,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,Z5293,Z928,Z928⟩,⟨(R Z1787 u43 43),Z6004,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2767 u85 85),(R Z6859 u108 108),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z270,(R (R Z4251 u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1143 7),Z5447,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6192,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z7303 u80 80) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,(R (R Z4798 u63 63) u127 127),Z460,Z460⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5642 u63 63) u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u107 Z2233 107),Z6376,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3331⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),Z4992,(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1591,(R (R Z5788 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u121 Z2548 121),Z6580,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1002 84),Z5323,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6048,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2826,(R (R Z6897 u74 74) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),Z4474,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,Z5490,Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6244,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7457 u80 80) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,Z4866,Z548,Z548⟩,⟨Z1375,Z5680,Z1375,Z1375⟩,⟨Z2260,Z6422,Z2260,Z2260⟩,Z3378⟩,⟨⟨(R u71 Z745 71),Z5037,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5846 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2631,Z6632,Z2631,Z2631⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z5372 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1893,Z6090,Z1893,Z1893⟩,⟨(R Z2875 u127 127),(R Z7018 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4654,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1222,Z5529,Z1222,Z1222⟩,⟨(R u104 Z2078 104),(R Z6298 u80 80),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7652 u85 85),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4903 u63 63) u127 127),Z599,Z599⟩,⟨Z1430,Z5715,Z1430,Z1430⟩,⟨(R Z2342 u110 110),(R Z6484 u85 85),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3441⟩,⟨⟨Z811,Z5202,Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6721 u28 28),Z2658,Z2658⟩,Z3635⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4002,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5407 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1923 u69 69),(R Z6136 u74 74),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 (R u104 Z2921 104) 116),(R (R Z7154 u74 74) u108 108),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4729 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5585 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R (R Z6334 u80 80) u108 108),Z2136,Z2136⟩,⟨(R u126 Z3303 126),(R Z7735 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z641,Z4948,Z641,Z641⟩,⟨Z1485,(R (R Z5767 u63 63) u127 127),Z1485,Z1485⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6532,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3495⟩,⟨⟨(R Z887 u20 20),Z5248,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,(R Z5972 u80 80),Z1744,Z1744⟩,⟨(R u116 Z2709 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),Z5299,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1791 u43 43),(R Z6016 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2800 126),(R Z6884 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z289,(R (R Z4309 u63 63) u127 127),Z289,Z289⟩,⟨(R u7 Z1149 7),Z5459,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6204,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z7373 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,Z4830,Z493,Z493⟩,⟨Z1355,(R (R Z5649 u63 63) u127 127),Z1355,Z1355⟩,⟨(R (R u107 Z2237 107) u108 108),Z6390,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3339⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨(R Z1603 u127 127),Z5828,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6600,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5351 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6060,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2832,Z6923,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4511 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),Z5497,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2061 104),(R Z6256 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3020 57),(R Z7518 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,Z4886,Z555,Z555⟩,⟨Z1389,Z5691,Z1389,Z1389⟩,⟨(R Z2266 u43 43),(R Z6436 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3386⟩,⟨⟨(R u71 Z751 71),Z5043,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5853,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2638 u52 52),Z6644,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,Z5378,Z1034,Z1034⟩,⟨Z1899,(R Z6108 u74 74),Z1899,Z1899⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7049 u74 74) u108 108),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4683,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),Z5545,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2082 104),(R Z6308 u80 80),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7689 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z609,Z4926,Z609,Z609⟩,⟨(R u84 Z1435 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2403,(R Z6496 u28 28),Z2403,Z2403⟩,Z3447⟩,⟨⟨(R u1 Z827 1),Z5211,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1714,Z5926,Z1714,Z1714⟩,⟨(R u116 Z2695 116),(R (R Z6733 u74 74) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4027,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1121,Z5415,Z1121,Z1121⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6144 u74 74),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7195 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4749,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5606,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),(R Z6348 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3315 u127 127),(R (R Z7744 u28 28) u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z649 u69 69),Z4966,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1499 u85 85),(R (R Z5773 u63 63) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2507,(R Z6544 u28 28),Z2507,Z2507⟩,Z3503⟩,⟨⟨(R u84 Z894 84),(R (R Z5257 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1753,Z5980,Z1753,Z1753⟩,⟨(R u116 Z2713 116),Z6810,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),Z5308,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1805 107),(R Z6029 u74 74),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2809 126),(R Z6888 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,(R (R Z4367 u63 63) u127 127),Z293,Z293⟩,⟨(R u71 Z1172 71),Z5467,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6218 u108 108),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2963 121),(R (R Z7427 u80 80) u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4839,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1363 u28 28),Z5661,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2241 107),(R Z6404 u85 85),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3353⟩,⟨⟨(R u7 Z714 7),Z5010,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R Z5834 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u116 Z2589 116),Z6608,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),Z5359,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1857 104),Z6068,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2851 u63 63),(R Z6955 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4578,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5507 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u104 Z2069 104),Z6266,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7584 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z564,Z4891,Z564,Z564⟩,⟨Z1393,Z5698,Z1393,Z1393⟩,⟨Z2310,(R (R Z6456 u28 28) u85 85),Z2310,Z2310⟩,Z3413⟩,⟨⟨Z774,Z5047,Z774,Z774⟩,⟨(R u1 Z1672 1),(R (R Z5861 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2644 116),(R Z6660 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z5395,Z1047,Z1047⟩,⟨Z1905,(R Z6116 u74 74),Z1905,Z1905⟩,⟨(R u116 Z2905 116),(R (R Z7073 u74 74) u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4693,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5565 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z6316 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3195 126),Z7697,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z621,Z4932,Z621,Z621⟩,⟨(R u84 Z1440 84),Z5743,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2432 107),Z6506,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3456⟩,⟨⟨(R u65 Z851 65),Z5222,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z5956,Z1723,Z1723⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6745 u74 74),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4047 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5423,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u104 Z1954 104),(R (R Z6156 u74 74) u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2947 57),(R Z7244 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4777,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R (R Z5616 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R Z2183 u108 108) u110 110),Z6360,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3320,(R Z7772 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z653,(R (R Z4978 u63 63) u127 127),Z653,Z653⟩,⟨Z1574,Z5779,Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3519⟩,⟨⟨(R u84 Z901 84),Z5270,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,Z5988,Z1758,Z1758⟩,⟨Z2738,(R Z6840 u28 28),Z2738,Z2738⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z5287,Z909,Z909⟩,⟨Z1764,Z5998,Z1764,Z1764⟩,⟨Z2746,Z6855,Z2746,Z2746⟩⟩,⟨⟨Z267,Z4211,Z267,Z267⟩,⟨(R u7 Z1137 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1966 104),Z6180,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2952 121),(R Z7289 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z453,Z4794,Z453,Z453⟩,⟨Z1316,(R (R Z5637 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u107 Z2228 107),Z6370,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3325,(R Z7812 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4988,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1581,(R (R Z5785 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6574,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),Z5316,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨(R u126 Z2818 126),(R Z6893 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4431,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1184,(R (R Z5487 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u71 Z2019 71),(R Z6236 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7445 u28 28) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z540,Z4861,Z540,Z540⟩,⟨Z1372,Z5669,Z1372,Z1372⟩,⟨Z2257,Z6416,Z2257,Z2257⟩,Z3373⟩,⟨⟨(R u7 Z723 7),(R (R Z5020 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R (R Z5842 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2625,Z6626,Z2625,Z2625⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5367,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1879,Z6078,Z1879,Z1879⟩,⟨Z2864,(R Z7005 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4646 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),Z5517,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2075 104),Z6292,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3071,(R Z7629 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R (R Z4900 u63 63) u127 127),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1426,(R (R Z5706 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2334,(R Z6472 u85 85),Z2334,Z2334⟩,Z3427⟩,⟨⟨Z780,(R (R Z5056 u63 63) u127 127),Z780,Z780⟩,⟨(R u65 Z1695 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R Z6700 u108 108),Z2651,Z2651⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3931,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,(R (R Z5402 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z1920 u69 69),(R Z6128 u74 74),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2913,(R (R Z7141 u74 74) u108 108),Z2913,Z2913⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4714,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1256,(R (R Z5580 u63 63) u127 127),Z1256,Z1256⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6324 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7729 u108 108),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z631,Z4941,Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),Z5750,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,Z6522,Z2454,Z2454⟩,Z3472⟩,⟨⟨Z882,(R (R Z5234 u63 63) u127 127),Z882,Z882⟩,⟨Z1735,Z5966,Z1735,Z1735⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6760 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),Z5294,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨(R Z2769 u85 85),Z6862,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z285,Z4263,Z285,Z285⟩,⟨(R u7 Z1145 7),Z5450,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z6196 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z7349 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z461,(R (R Z4812 u63 63) u127 127),Z461,Z461⟩,⟨(R (R Z1340 u74 74) u94 94),Z5643,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u107 Z2234 107),Z6378,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3333⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4994,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1600,Z5821,Z1600,Z1600⟩,⟨(R u121 Z2550 121),(R Z6586 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5326 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6052,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2828,(R Z6898 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z306 7),Z4490,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1198,Z5492,Z1198,Z1198⟩,⟨(R u104 Z2057 104),(R Z6248 u85 85),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z550,(R (R Z4867 u63 63) u127 127),Z550,Z550⟩,⟨Z1384,(R (R Z5686 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2261,Z6424,Z2261,Z2261⟩,Z3382⟩,⟨⟨(R u71 Z746 71),Z5039,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1654 u94 94),Z5848,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,(R Z6638 u108 108),Z2632,Z2632⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5375,Z1027,Z1027⟩,⟨Z1894,Z6092,Z1894,Z1894⟩,⟨(R Z2876 u127 127),(R (R Z7038 u74 74) u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z334,Z4663,Z334,Z334⟩,⟨Z1223,(R (R Z5531 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u104 Z2079 104),(R Z6300 u80 80),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7656 u85 85) u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z602,Z4921,Z602,Z602⟩,⟨(R u84 Z1431 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2344 u110 110),(R Z6490 u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3443⟩,⟨⟨(R u1 Z814 1),Z5204,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5890,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6723,Z2665,Z2665⟩,Z3642⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4006,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5411 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,(R Z6138 u74 74),Z1924,Z1924⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7155 u74 74),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4730 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),(R (R Z5586 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R (R Z6336 u80 80) u108 108),Z2138,Z2138⟩,⟨(R u126 Z3304 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z644,Z4950,Z644,Z644⟩,⟨(R (R Z1495 u85 85) u94 94),Z5768,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6536 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3498⟩,⟨⟨(R Z888 u20 20),Z5251,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,Z5974,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6785 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5301,Z943,Z943⟩,⟨(R u107 Z1793 107),Z6020,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2803 126),(R Z6885 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z290,(R (R Z4311 u63 63) u127 127),Z290,Z290⟩,⟨(R u71 Z1161 71),Z5462,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z6206,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z7379 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z514,Z4835,Z514,Z514⟩,⟨Z1358,(R (R Z5651 u63 63) u127 127),Z1358,Z1358⟩,⟨(R (R u107 Z2238 107) u108 108),Z6392,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3341⟩,⟨⟨(R u7 Z707 7),(R (R Z5001 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R (R Z5831 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6602,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z5353,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1851 104),(R Z6062 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2837,Z6925,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z317 7),Z4539,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R (R Z5498 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u104 Z2064 104),Z6260,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z3022 57),Z7531,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,Z4887,Z557,Z557⟩,⟨Z1390,(R (R Z5692 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,Z3388⟩,⟨⟨Z770,Z5044,Z770,Z770⟩,⟨Z1659,(R (R Z5856 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u116 Z2640 116),Z6650,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z5380,Z1038,Z1038⟩,⟨Z1900,(R (R Z6110 u74 74) u80 80),Z1900,Z1900⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7059 u74 74),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4686,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z5549,Z1228,Z1228⟩,⟨Z2083,(R (R Z6310 u28 28) u80 80),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7690 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z615,Z4927,Z615,Z615⟩,⟨Z1436,Z5739,Z1436,Z1436⟩,⟨Z2405,Z6500,Z2405,Z2405⟩,Z3451⟩,⟨⟨(R u65 Z840 65),Z5212,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,Z5930,Z1717,Z1717⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6740 u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3649⟩⟩,⟨⟨⟨Z189,Z4030,Z189,Z189⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5416 u63 63) u127 127),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6146 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R (R Z7198 u80 80) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4750 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5607 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z6352,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,(R (R Z7755 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z650 u69 69),Z4967,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1553,Z5775,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6546 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3505⟩,⟨⟨Z895,Z5258,Z895,Z895⟩,⟨Z1755,(R Z5982 u85 85),Z1755,Z1755⟩,⟨Z2719,(R Z6814 u108 108),Z2719,Z2719⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R (R Z5309 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u107 Z1808 107),(R Z6030 u74 74),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2812 126),(R (R Z6889 u74 74) u85 85),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4369,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z5468,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6220 u108 108),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2964 121),(R (R (R Z7430 u80 80) u85 85) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4842,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1364 u28 28),(R (R Z5662 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,Z6406,Z2253,Z2253⟩,Z3355⟩,⟨⟨(R u7 Z716 7),(R (R Z5011 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5836 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),(R Z6614 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3850,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5361,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6070,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2852,(R (R Z6978 u85 85) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z322 71),Z4582,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R (R Z5508 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u104 Z2070 104),Z6268,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3048 121),(R (R Z7593 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z580,Z4892,Z580,Z580⟩,⟨Z1421,Z5700,Z1421,Z1421⟩,⟨Z2313,(R Z6457 u85 85),Z2313,Z2313⟩,Z3415⟩,⟨⟨Z775,(R (R Z5050 u63 63) u127 127),Z775,Z775⟩,⟨(R u1 Z1674 1),(R (R Z5862 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2645 116),Z6664,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5396 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1909,(R Z6118 u74 74),Z1909,Z1909⟩,⟨Z2908,(R (R Z7075 u74 74) u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z363 71),Z4695,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R Z5571 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z6318 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z7701 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z623,Z4933,Z623,Z623⟩,⟨Z1443,Z5745,Z1443,Z1443⟩,⟨(R u107 Z2434 107),Z6508,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3458⟩,⟨⟨(R u65 Z853 65),Z5223,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z5958 u74 74),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6749 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4059,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),Z5427,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1957,(R Z6166 u74 74),Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7253 u28 28) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z436 u74 74),Z4782,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5628,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z6362 u28 28),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3321,(R Z7778 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z654,Z4979,Z654,Z654⟩,⟨(R Z1577 u63 63),Z5780,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2530,(R Z6560 u28 28),Z2530,Z2530⟩,Z3521⟩,⟨⟨(R u84 Z902 84),Z5271,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1759,(R Z5990 u28 28),Z1759,Z1759⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6844 u28 28) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,Z5288,Z910,Z910⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨Z2757,Z6856,Z2757,Z2757⟩⟩,⟨⟨Z268,Z4221,Z268,Z268⟩,⟨(R u7 Z1139 7),Z5444,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z6184,Z1969,Z1969⟩,⟨(R u121 Z2953 121),(R Z7298 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z456,Z4795,Z456,Z456⟩,⟨(R Z1336 u94 94),Z5638,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2230 107),Z6372,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3326,(R Z7837 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4989,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,Z5786,Z1582,Z1582⟩,⟨(R u121 Z2544 121),Z6576,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5317,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1827,(R Z6042 u80 80),Z1827,Z1827⟩,⟨Z2821,(R Z6894 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z303 7),Z4453,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1191,Z5488,Z1191,Z1191⟩,⟨(R u71 Z2021 71),Z6238,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7446 u28 28) u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z546,Z4862,Z546,Z546⟩,⟨Z1373,Z5670,Z1373,Z1373⟩,⟨Z2258,Z6418,Z2258,Z2258⟩,Z3375⟩,⟨⟨(R u7 Z725 7),(R (R Z5035 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,Z5844,Z1639,Z1639⟩,⟨Z2626,Z6628,Z2626,Z2626⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5369,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1885,Z6080,Z1885,Z1885⟩,⟨(R Z2872 u127 127),Z7008,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4647 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),(R (R Z5520 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2076 104),(R Z6294 u80 80),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7639 u85 85) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4901,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1428 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,(R (R Z6478 u85 85) u108 108),Z2336,Z2336⟩,Z3428⟩,⟨⟨Z782,Z5197,Z782,Z782⟩,⟨(R u65 Z1698 65),(R (R Z5870 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6708,Z2656,Z2656⟩,Z3632⟩⟩,⟨⟨⟨Z163,Z3974,Z163,Z163⟩,⟨Z1088,Z5404,Z1088,Z1088⟩,⟨(R Z1921 u69 69),(R (R Z6130 u28 28) u74 74),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u104 Z2914 104),(R Z7145 u74 74),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z387,(R (R Z4719 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1265 121),Z5581,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R Z6326 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3301 126),(R Z7733 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z632,Z4942,Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5751 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,Z6524,Z2461,Z2461⟩,Z3489⟩,⟨⟨Z883,Z5245,Z883,Z883⟩,⟨Z1736,Z5968,Z1736,Z1736⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6771,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3765,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5296,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1789 u43 43),Z6008,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2770 u85 85),(R Z6865 u108 108),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z287,Z4266,Z287,Z287⟩,⟨(R u7 Z1146 7),Z5452,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z6200,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7353 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,Z4824,Z462,Z462⟩,⟨Z1341,Z5644,Z1341,Z1341⟩,⟨(R u107 Z2235 107),Z6380,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3335⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4995,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1601 u127 127),(R (R Z5822 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2551 121),(R Z6588 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z5329,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1845 104),(R Z6056 u85 85),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2829,(R Z6900 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z313 7),Z4506,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1202,(R (R Z5493 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u104 Z2058 104),Z6250,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7468 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,(R (R Z4882 u63 63) u127 127),Z551,Z551⟩,⟨Z1386,Z5687,Z1386,Z1386⟩,⟨Z2262,Z6428,Z2262,Z2262⟩,Z3384⟩,⟨⟨(R u71 Z748 71),(R (R Z5041 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5849 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2635 u52 52),(R Z6640 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3596⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3866,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1030,Z5376,Z1030,Z1030⟩,⟨Z1895,Z6100,Z1895,Z1895⟩,⟨(R Z2877 u127 127),(R (R Z7043 u28 28) u74 74),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4666,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,Z5538,Z1224,Z1224⟩,⟨(R u104 Z2080 104),(R (R Z6304 u80 80) u85 85),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u116 Z3102 116),(R Z7659 u85 85),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z605,Z4923,Z605,Z605⟩,⟨Z1432,(R (R Z5731 u63 63) u127 127),Z1432,Z1432⟩,⟨(R Z2346 u110 110),(R Z6492 u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3445⟩,⟨⟨(R u1 Z817 1),Z5206,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z5902,Z1706,Z1706⟩,⟨(R u116 Z2693 116),(R Z6727 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4010,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5413,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,(R Z6141 u74 74),Z1931,Z1931⟩,⟨(R u104 Z2924 104),(R (R Z7167 u74 74) u108 108),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4731 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),Z5588,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,(R Z6340 u80 80),Z2145,Z2145⟩,⟨(R u126 Z3305 126),(R Z7738 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4951 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5769,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u104 Z2488 104),(R Z6538 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3500⟩,⟨⟨(R u84 Z891 84),Z5254,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1749,Z5976,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6786 u80 80),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z944 84),(R (R Z5302 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u107 Z1799 107),Z6026,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2806 126),(R (R Z6886 u74 74) u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z291,Z4313,Z291,Z291⟩,⟨(R u71 Z1163 71),(R (R Z5463 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6208,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7404 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4836,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1359,(R (R Z5652 u63 63) u127 127),Z1359,Z1359⟩,⟨(R (R u107 Z2239 107) u108 108),Z6398,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3351⟩,⟨⟨(R u7 Z710 7),Z5002,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),Z5832,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2585 u54 54),Z6604,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5355,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1854 116),(R Z6064 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2848,(R Z6937 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4551 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u20 20),(R (R Z5502 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2067 104),Z6262,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3033 57),(R Z7535 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z559,(R (R Z4888 u63 63) u127 127),Z559,Z559⟩,⟨Z1391,Z5696,Z1391,Z1391⟩,⟨Z2306,Z6448,Z2306,Z2306⟩,Z3390⟩,⟨⟨Z771,Z5045,Z771,Z771⟩,⟨(R u1 Z1663 1),Z5858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2642 116),Z6652,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R Z5381 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1902,(R (R Z6112 u74 74) u80 80),Z1902,Z1902⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7061 u74 74),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4689 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,(R (R Z5550 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u57 Z2089 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7693 u28 28) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z618,Z4929,Z618,Z618⟩,⟨(R u84 Z1437 84),Z5741,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6502,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3454⟩,⟨⟨(R u65 Z845 65),Z5218,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,Z5942,Z1718,Z1718⟩,⟨(R u116 Z2697 116),(R Z6741 u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z5417 u63 63) u127 127),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6148 u74 74),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7211 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4772,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5611,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),(R Z6356 u85 85),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3318,(R (R Z7765 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z651 u69 69),Z4971,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1554,Z5777,Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z6548 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3506⟩,⟨⟨Z897,Z5264,Z897,Z897⟩,⟨Z1756,(R Z5984 u85 85),Z1756,Z1756⟩,⟨Z2732,(R Z6835 u108 108),Z2732,Z2732⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5311 u63 63) u127 127),Z969,Z969⟩,⟨Z1814,(R Z6032 u74 74),Z1814,Z1814⟩,⟨(R u126 Z2813 126),(R Z6890 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z295 u69 69),Z4406,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1175 71),Z5469,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6224,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2965,(R (R Z7434 u28 28) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z526 107),Z4847,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1365 u28 28),Z5665,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z6408,Z2254,Z2254⟩,Z3357⟩,⟨⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5837 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z6616 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5362 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨Z2854,(R Z6988 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4587 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1213 84),Z5509,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2071 104),Z6272,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7597,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),(R (R Z4893 u63 63) u127 127),(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨(R u84 Z1422 84),(R (R Z5701 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6460 u85 85),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3422⟩,⟨⟨Z777,Z5052,Z777,Z777⟩,⟨(R u65 Z1689 65),Z5864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2646 116),Z6672,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5398,Z1076,Z1076⟩,⟨Z1911,(R Z6120 u74 74),Z1911,Z1911⟩,⟨(R u116 Z2909 116),(R (R (R Z7078 u74 74) u80 80) u108 108),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4706 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1244 57),Z5575,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R Z6320 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),Z7704,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z625,Z4934,Z625,Z625⟩,⟨Z1447,(R (R Z5746 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u107 Z2438 107),Z6512,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3469⟩,⟨⟨(R Z859 u85 85),Z5227,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1726,(R Z5960 u74 74),Z1726,Z1726⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6754 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3663⟩⟩,⟨⟨⟨Z247,Z4071,Z247,Z247⟩,⟨Z1129,Z5429,Z1129,Z1129⟩,⟨Z1960,(R Z6168 u74 74),Z1960,Z1960⟩,⟨(R u121 Z2949 121),(R Z7268 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z446,(R (R Z4783 u63 63) u127 127),Z446,Z446⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5631 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6364 u28 28),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3322,(R Z7783 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨(R Z1578 u63 63),Z5781,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2535 121),(R Z6568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3522⟩,⟨⟨(R u84 Z903 84),Z5273,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1760,(R Z5992 u28 28),Z1760,Z1760⟩,⟨(R (R Z2741 u54 54) u61 61),Z6848,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31772 ok31772)
