import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22977 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8486367063997741006900) (lf 155659) (lf 155659)) (node (lf 4228243495) (lf 1103489671851704356) (lf 4228243495) (lf 4228243495)) (node (lf 1827015) (lf 936849889374634032) (lf 1827015) (lf 1827015)) (lf 774702701744422923)) (node (node (lf 5435957261) (lf 136351656689718) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 6125057697579801018376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892579) (lf 119855223881739)) (node (node (lf 85232590957989897410068490) (lf 1035944469373550664) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362469408) (lf 8191264172823892541452) (lf 4362469408) (lf 4362469408)) (lf 974947) (lf 136349642981400)) (node (node (lf 1482917) (lf 136354475147360) (lf 1482917) (lf 1482917)) (node (lf 114912724033677) (lf 882806692369694746) (lf 114912724033677) (lf 114912724033677)) (lf 3162383) (lf 8265123215508996046876))) (node (node (node (lf 1613989) (lf 8412670159695316156468) (lf 1613989) (lf 1613989)) (node (lf 35737416605713) (lf 134702523875376) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711950549) (lf 909835988728627270) (lf 16711950549) (lf 16711950549)) (lf 864785690750451723)) (node (node (lf 3422724115) (lf 1117012566838296634) (lf 3422724115) (lf 3422724115)) (node (lf 12953526425) (lf 7231979435594699227144) (lf 12953526425) (lf 12953526425)) (lf 15504007367) (lf 7822122132363240767512)) (node (node (lf 15944663597068) (lf 8456634440) (lf 15944663597068) (lf 15944663597068)) (node (lf 55531042021443) (lf 855785094202769428) (lf 55531042021443) (lf 55531042021443)) (lf 1108019663920054450) (lf 981868289167409176)) (node (node (lf 126456052433063) (lf 1103478674856214536) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375989319) (lf 108863999754272) (lf 6375989319) (lf 6375989319)) (lf 3178785) (lf 136349911859228))) (node (node (node (lf 1155085) (lf 1035926877858742324) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1103490773510832196) (lf 3691421747) (lf 3691421747)) (lf 1826911) (lf 136351521865735)) (node (node (lf 14295441557) (lf 7822338327135587500096) (lf 14295441557) (lf 14295441557)) (node (lf 102816283967642) (lf 7453151215494289850380) (lf 102816283967642) (lf 102816283967642)) (lf 16040878283) (lf 8486313005409049673752)) (node (node (lf 4228112407) (lf 8486484175180238897236) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 7674611229068567592982) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2039993) (lf 8412490002516081475612)) (node (node (lf 828759099600830600) (lf 1103496267310956556) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62127843418185) (lf 936849888569327652) (lf 62127843418185) (lf 62127843418185)) (lf 3211569) (lf 1008900880974020652))) (node (node (node (lf 385035) (lf 100063074910262) (lf 385035) (lf 385035)) (node (lf 1098979476296319124) (lf 7231799291609604079624) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1843297) (lf 981890277923356683)) (node (node (lf 18143619768341) (lf 8486511185782886891584) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 828752500785184780) (lf 106115691405487) (lf 106115691405487)) (lf 69826572574823) (lf 1116994972370288664)) (node (node (lf 87046200935750735069642768) (lf 8486511200076538052698) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698537163) (lf 8781541974282720559126) (lf 14698537163) (lf 14698537163)) (lf 3195139) (lf 8043645193033766928412)) (node (node (lf 26391299309580) (lf 1103496267982045206) (lf 26391299309580) (lf 26391299309580)) (node (lf 123159329734800) (lf 7305793449980110340134) (lf 123159329734800) (lf 123159329734800)) (lf 3178833) (lf 1117018063456993324)))) (node (node (node (node (lf 548883) (lf 981883680853655604) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 1103503965503078436) (lf 11879702695) (lf 11879702695)) (node (lf 2023575) (lf 7453340386469849055280) (lf 2023575) (lf 2023575)) (lf 136349642588171)) (node (node (lf 3288604689) (lf 918836583665827898) (lf 3288604689) (lf 3288604689)) (node (lf 101717107974297) (lf 7305658325498614562824) (lf 101717107974297) (lf 101717107974297)) (lf 55531914428452) (lf 123153758814219)) (node (node (lf 120409073901723) (lf 1026940568519524424) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231119024) (lf 7674521155976508391444) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 811059) (lf 8412634115505134338072)) (node (node (lf 125906229502117) (lf 136354743582820) (lf 125906229502117) (lf 125906229502117)) (node (lf 936861435992506508) (lf 7453376403172240179226) (lf 936861435992506508) (lf 936861435992506508)) (lf 3293455) (lf 1117012564825030684))) (node (node (node (lf 319495) (lf 954862085505450036) (lf 319495) (lf 319495)) (node (lf 11215908654132681342992) (lf 1103492971191943216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 1071971072872398928) (lf 1794139) (lf 1794139)) (lf 1008900880973791243)) (node (node (lf 29139004465171) (lf 1117018064396517434) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 7674728314962298044424) (lf 1531963) (lf 1531963)) (lf 15503777959) (lf 8486204919017992585240)) (node (node (lf 10537353364) (lf 1117009269511323724) (lf 10537353364) (lf 10537353364)) (node (lf 55531042086981) (lf 7231979442191768993812) (lf 55531042086981) (lf 55531042086981)) (lf 2007221) (lf 8486511163792654336024)) (node (node (lf 11879637129) (lf 1103490769484300296) (lf 11879637129) (lf 11879637129)) (node (lf 14027448519) (lf 882809985133166624) (lf 14027448519) (lf 14027448519)) (lf 3195173) (lf 1116991675177533484))) (node (node (node (lf 9887797121270329483274) (lf 98964503134260) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3959873587) (lf 1103492972668338246) (lf 3959873587) (lf 3959873587)) (lf 69825498701855) (lf 864791188308672523)) (node (node (lf 14295670933) (lf 8265096213702441074752) (lf 14295670933) (lf 14295670933)) (node (lf 35738356244527) (lf 7674521151578461880332) (lf 35738356244527) (lf 35738356244527)) (lf 130857723248842) (lf 6863008534118911098904)) (node (node (lf 12819095707) (lf 8412724220483030745172) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 7674638250666331865110) (lf 44535120453701) (lf 44535120453701)) (lf 17181868268) (lf 8043591149838238384156)) (node (node (lf 10994520702000933650442) (lf 1103473178103300116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843385361) (lf 828755801064947750) (lf 62127843385361) (lf 62127843385361)) (lf 3162431) (lf 136350985158700))) (node (node (node (lf 81605370723245044590002182) (lf 8265096208204882935862) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 6051225685288554807304) (lf 34638307581975) (lf 34638307581975)) (lf 53332622835744) (lf 136352327270411)) (node (node (lf 17593863929864) (lf 1026926275673751616) (lf 17593863929864) (lf 17593863929864)) (node (lf 105015911309487) (lf 7010528436916257636364) (lf 105015911309487) (lf 105015911309487)) (lf 69826438291503) (lf 8265006119719660945432)) (node (node (lf 2885984291) (lf 1026940569324912730) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 855768595756744730) (lf 44535388921869) (lf 44535388921869)) (lf 3178761) (lf 864776897878818844)) (node (node (lf 1062946280693907620) (lf 134701180551200) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 891813892698193962) (lf 14698586323) (lf 14698586323)) (lf 3162463) (lf 819754093060210740)))) (node (node (node (node (lf 1220745) (lf 98963563282484) (lf 1220745) (lf 1220745)) (node (lf 12819226795) (lf 1103489671985922086) (lf 12819226795) (lf 12819226795)) (node (lf 14966907031) (lf 909831590682116158) (lf 14966907031) (lf 14966907031)) (lf 864776894657298443)) (node (node (lf 11879456909) (lf 136351924682810) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 7305703361494888349704) (lf 136902151184567) (lf 136902151184567)) (lf 9003074083391570215076) (lf 126451354222603)) (node (node (lf 119859250970779) (lf 123152819290184) (lf 119859250970779) (lf 119859250970779)) (node (lf 4765294659) (lf 855765297221861396) (lf 4765294659) (lf 4765294659)) (lf 2007267) (lf 8265096191712208519192)) (node (node (lf 56628540203047) (lf 136354877915238) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 101166210138144) (lf 1695823) (lf 1695823)) (lf 3211543) (lf 1117015863359963164))) (node (node (node (lf 9740205143287027277830) (lf 1117012566435643444) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 106114751783085) (lf 134702926594110) (lf 106114751783085) (lf 106114751783085)) (node (lf 51683154018330) (lf 8781532989073698357310) (lf 51683154018330) (lf 51683154018330)) (lf 136350984929291)) (node (node (lf 46732801155093) (lf 136351925125178) (lf 46732801155093) (lf 46732801155093)) (node (lf 32438948806682) (lf 6051198665889813790732) (lf 32438948806682) (lf 32438948806682)) (lf 1892581) (lf 6715389545532692463640)) (node (node (lf 1302559) (lf 8412724216084984234060) (lf 1302559) (lf 1302559)) (node (lf 14295867589) (lf 6493947550754970746902) (lf 14295867589) (lf 14295867589)) (lf 1684415537855905846) (lf 1026904285441196056)) (node (node (lf 12416589989) (lf 1103512759717183496) (lf 12416589989) (lf 12416589989)) (node (lf 14966972619) (lf 909835981346619424) (lf 14966972619) (lf 14966972619)) (lf 3227943) (lf 1116994973712465964))) (node (node (node (lf 11611119757) (lf 864791188845625398) (lf 11611119757) (lf 11611119757)) (node (lf 102266796671155) (lf 5460866824533992112136) (lf 102266796671155) (lf 102266796671155)) (lf 12913288357932668928030) (lf 864793387331960843)) (node (node (lf 10256632915856673923078) (lf 1117009268706017344) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956087) (lf 7231817308207136849932) (lf 69823350956087) (lf 69823350956087)) (lf 130857051963562) (lf 7822239225953552613400)) (node (node (lf 14966841503) (lf 1008922873220038740) (lf 14966841503) (lf 14966841503)) (node (lf 43985364631620) (lf 891813891356016662) (lf 43985364631620) (lf 43985364631620)) (lf 69826907979838) (lf 1116991674103791644)) (node (node (lf 12550791339) (lf 1103490770289606676) (lf 12550791339) (lf 12550791339)) (node (lf 101553901350691461298454544) (lf 855785095410728998) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3162439) (lf 1117009267363840044))) (node (node (node (lf 1433759) (lf 8265123229802647207990) (lf 1433759) (lf 1433759)) (node (lf 531458844581478422) (lf 7674539163777948139528) (lf 531458844581478422) (lf 531458844581478422)) (lf 17248821457) (lf 1026932871938015243)) (node (node (lf 12416393367) (lf 1117019164310814784) (lf 12416393367) (lf 12416393367)) (node (lf 864796144299327646) (lf 7010555458514021908492) (lf 864796144299327646) (lf 864796144299327646)) (lf 16040911055) (lf 1116998270905221144)) (node (node (lf 55528894275619) (lf 136354072494170) (lf 55528894275619) (lf 55528894275619)) (node (lf 43985633099788) (lf 6494001596149522546714) (lf 43985633099788) (lf 43985633099788)) (lf 3293449) (lf 85770363273244)) (node (node (lf 1433647) (lf 134703328296992) (lf 1433647) (lf 1433647)) (node (lf 5704925252) (lf 7231979454286396899370) (lf 5704925252) (lf 5704925252)) (lf 3342687) (lf 837768491569725492)))) (node (node (node (node (lf 1351821) (lf 918833287546896436) (lf 1351821) (lf 1351821)) (node (lf 16040583343) (lf 1103503965637296166) (lf 16040583343) (lf 16040583343)) (node (lf 1745049) (lf 909834889216999492) (lf 1745049) (lf 1745049)) (lf 85769423388683)) (node (node (lf 14027202705) (lf 8265096210403906191418) (lf 14027202705) (lf 14027202705)) (node (lf 12953526453) (lf 909828288926007304) (lf 12953526453) (lf 12953526453)) (lf 531485236082262086) (lf 8456634379)) (node (node (lf 15944730714125) (lf 136354743484488) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 828752501322055700) (lf 1613893) (lf 1613893)) (lf 2023603) (lf 1117009266021662744)) (node (node (lf 88859811120685952352403462) (lf 1103464381204840456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 101166881308704) (lf 7449747535) (lf 7449747535)) (lf 3162395) (lf 1117018062383251484))) (node (node (node (lf 106507) (lf 1117015864970575924) (lf 106507) (lf 106507)) (node (lf 106114751766673) (lf 134705074077790) (lf 106114751766673) (lf 106114751766673)) (lf 122060489244874) (lf 98960878764043)) (node (node (lf 10182981059645553180693) (lf 1035933474257174592) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 102816351084699) (lf 828743704692031500) (lf 102816351084699) (lf 102816351084699)) (lf 16040960227) (lf 810731500642664472)) (node (node (lf 6375612447) (lf 136353132970060) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 6494001593950499291158) (lf 1630279) (lf 1630279)) (lf 16577781943) (lf 136349643309080)) (node (node (lf 1351817) (lf 1103473177566429196) (lf 1351817) (lf 1351817)) (node (lf 16040845519) (lf 828759099465662500) (lf 16040845519) (lf 16040845519)) (lf 3195179) (lf 864785693971841068))) (node (node (node (lf 918828892453732493) (lf 918834384642572342) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 29140413874196) (lf 7305577260705321746440) (lf 29140413874196) (lf 29140413874196)) (lf 15101321375) (lf 136351924568075)) (node (node (lf 12282175639) (lf 8486484164185122619456) (lf 12282175639) (lf 12282175639)) (node (lf 69823216672815) (lf 101164465258508) (lf 69823216672815) (lf 69823216672815)) (lf 15906676941) (lf 7084387477402337886232)) (node (node (lf 53330676293661) (lf 1035944470984310868) (lf 53330676293661) (lf 53330676293661)) (node (lf 12175202411205714526218) (lf 7674701301061115166742) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17248821441) (lf 1116992773615435804)) (node (node (lf 26941055131661) (lf 1103473178237517846) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 936849888703545382) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293511) (lf 8486484153190006341676))) (node (node (node (lf 1187857) (lf 1117015865104793654) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 855758700152094728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6778806339) (lf 116556688949259)) (node (node (lf 1269787) (lf 112157702848584) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7231979437793722482700) (lf 1581121) (lf 1581121)) (lf 7584202832) (lf 1008889885857742872)) (node (node (lf 1315106070263537698) (lf 1117018066946654304) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130306155323595) (lf 7010528444612839030810) (lf 130306155323595) (lf 130306155323595)) (lf 3244301) (lf 8486457122796149047324)) (node (node (lf 7449485359) (lf 1103473179177041956) (lf 7449485359) (lf 7449485359)) (node (lf 14295802005) (lf 7453376411968333201450) (lf 14295802005) (lf 14295802005)) (lf 3162487) (lf 864790089333997620))))) (node (node (node (node (node (lf 286731) (lf 864790092018352180) (lf 286731) (lf 286731)) (node (lf 7449468967) (lf 1103490771363348516) (lf 7449468967) (lf 7449468967)) (node (lf 1826967) (lf 999900284157935664) (lf 1826967) (lf 1826967)) (lf 837753097467133963)) (node (node (lf 2214731785) (lf 864793387868880954) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 7010501413119470108680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 1026943867054456843)) (node (node (lf 102815008792731) (lf 116555749425224) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 828744804740546580) (lf 106115691389105) (lf 106115691389105)) (lf 974931) (lf 83571340017688)) (node (node (lf 15369412773) (lf 136354475262048) (lf 15369412773) (lf 15369412773)) (node (lf 130306155323533) (lf 891813891624452122) (lf 130306155323533) (lf 130306155323533)) (lf 3211535) (lf 8412697168098940895260))) (node (node (node (lf 882795696851353736) (lf 8486457135990288580660) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 62126769446957) (lf 1103486374122078256) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101239449) (lf 936857586492899398) (lf 15101239449) (lf 15101239449)) (lf 94562832187399)) (node (node (lf 5570207763) (lf 8412724206189379584058) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 7305766411889671651336) (lf 16711688377) (lf 16711688377)) (lf 16040911047) (lf 8043483061248158040088)) (node (node (lf 17594132365324) (lf 16644030536) (lf 17594132365324) (lf 17594132365324)) (node (lf 46734412161093) (lf 882806691967041556) (lf 46734412161093) (lf 46734412161093)) (lf 2040053) (lf 1117012564556595224)) (node (node (lf 12416508069) (lf 134702523547656) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 111063023042592) (lf 7449731143) (lf 7449731143)) (lf 3211553) (lf 810742495758942252))) (node (node (node (lf 42334217805837) (lf 1117019163505508404) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 1103496271069052996) (lf 3959857203) (lf 3959857203)) (lf 53332690034767) (lf 136351521865739)) (node (node (lf 12147990677) (lf 918839884616663104) (lf 12147990677) (lf 12147990677)) (node (lf 855786745484361882) (lf 7674512144379207122956) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040878251) (lf 810731503327019032)) (node (node (lf 6375596055) (lf 981901274516242516) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 828759098526138390) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2105589) (lf 774704905331245084)) (node (node (lf 1400875) (lf 1103512759985618956) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 7231979450987862016036) (lf 62128917192781) (lf 62128917192781)) (lf 3244337) (lf 1026915279751938092))) (node (node (node (lf 385055) (lf 136351656247350) (lf 385055) (lf 385055)) (node (lf 1098977826827436180) (lf 7305586267904576503816) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 53332689952801) (lf 1008911876090232843)) (node (node (lf 13745439023113) (lf 1008911877164236864) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405471) (lf 7010501415318493364236) (lf 106115691405471) (lf 106115691405471)) (lf 62129856897071) (lf 837753102030815256)) (node (node (lf 87046201075363972919820304) (lf 1008926170815397978) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119860593524939) (lf 8781559988681230073878) (lf 119860593524939) (lf 119860593524939)) (lf 3252619) (lf 8265006121918684200988)) (node (node (lf 24741830492172) (lf 1103503964563554326) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728595) (lf 7674728331454972461094) (lf 1728595) (lf 1728595)) (lf 3211601) (lf 1117019162968637484)))) (node (node (node (node (lf 548899) (lf 1008905279020531764) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 1103512761596231716) (lf 12819243183) (lf 12819243183)) (node (lf 14967005383) (lf 7453376415266868084784) (lf 14967005383) (lf 14967005383)) (lf 83571339624459)) (node (node (lf 5436088337) (lf 1008908577555415098) (lf 5436088337) (lf 5436088337)) (node (lf 136901614297269) (lf 7674593206973476683784) (lf 136901614297269) (lf 136901614297269)) (lf 6778552356) (lf 1035953265466703883)) (node (node (lf 102265185861787) (lf 136354072313928) (lf 102265185861787) (lf 102265185861787)) (node (lf 140750441922744) (lf 828747003763834900) (lf 140750441922744) (lf 140750441922744)) (lf 679987) (lf 918817894384107544)) (node (node (lf 15369347237) (lf 125352782200932) (lf 15369347237) (lf 15369347237)) (node (lf 1062963875027697804) (lf 7674737332057157451802) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3326223) (lf 8412724189696705167388))) (node (node (node (lf 581639) (lf 8412697181293080428596) (lf 581639) (lf 581639)) (node (lf 11216124826914795126800) (lf 1103496269726875696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 7305793463174249873470) (lf 52232909840411) (lf 52232909840411)) (lf 1035922479140667403)) (node (node (lf 46732801122323) (lf 1117019163908161594) (lf 46732801122323) (lf 46732801122323)) (node (lf 34088820293674) (lf 5534689831825006821388) (lf 34088820293674) (lf 34088820293674)) (lf 131407143297191) (lf 702645112269930520)) (node (node (lf 10537353356) (lf 8265123241897275113548) (lf 10537353356) (lf 10537353356)) (node (lf 11953868503918762827842) (lf 7674701299961603538964) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 8523800679) (lf 1008889886931681304)) (node (node (lf 1450151) (lf 1103492968507588616) (lf 1450151) (lf 1450151)) (node (lf 14966989007) (lf 909831583300042784) (lf 14966989007) (lf 14966989007)) (lf 3227941) (lf 8043600165833586163756))) (node (node (node (lf 11611021453) (lf 136351522471988) (lf 11611021453) (lf 11611021453)) (node (lf 12282405043) (lf 1103496271203270726) (lf 12282405043) (lf 12282405043)) (lf 69825364451407) (lf 981884780365135883)) (node (node (lf 954862087519273109) (lf 8412670166292385923136) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 35738356244511) (lf 6272586616372495335436) (lf 35738356244511) (lf 35738356244511)) (lf 130857723248810) (lf 7084369463003828371480)) (node (node (lf 14966579355) (lf 8486511196778003169364) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 8781442895090918227990) (lf 40136939708425) (lf 40136939708425)) (lf 69826438225983) (lf 8412526031313100505116)) (node (node (lf 102816082665643) (lf 1103478675661520916) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 828759099599880230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244351) (lf 94566456295468))) (node (node (node (lf 1302673) (lf 954863184077553718) (lf 1302673) (lf 1302673)) (node (lf 279253416822489110) (lf 6125012661583527231496) (lf 279253416822489110) (lf 279253416822489110)) (lf 6510215200) (lf 105561572507659)) (node (node (lf 101715094462613) (lf 1117018064799170624) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309471) (lf 8191120057635816423436) (lf 105015911309471) (lf 105015911309471)) (lf 13503521126143398363182) (lf 8412580072309605793816)) (node (node (lf 2886000675) (lf 1117018066544001114) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 882790193923620890) (lf 42336231399437) (lf 42336231399437)) (lf 3211529) (lf 1116998271173656604)) (node (node (lf 1062946280693907596) (lf 134701314785312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794259) (lf 909828291207708714) (lf 1794259) (lf 1794259)) (lf 3244383) (lf 8043600170231632674868)))) (node (node (node (node (lf 1351817) (lf 136351522029620) (lf 1351817) (lf 1351817)) (node (lf 16040452267) (lf 1103490771497566246) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568218308758) (lf 936853188446388286) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 918820090991050763)) (node (node (lf 14026940557) (lf 102263037689914) (lf 14026940557) (lf 14026940557)) (node (lf 12416639129) (lf 855785093397463048) (lf 12416639129) (lf 12416639129)) (lf 1892455) (lf 136354877718535)) (node (node (lf 1286173) (lf 136354475016264) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 882786895388737556) (lf 5033730115) (lf 5033730115)) (lf 2007251) (lf 8412670144302153367576)) (node (node (lf 10846928735012479320070) (lf 16644030576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 101166478606368) (lf 5436465227) (lf 5436465227)) (lf 3227927) (lf 1008892086894460956))) (node (node (node (lf 1188989885118226438) (lf 981883683269722164) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12953460911) (lf 134703329247300) (lf 12953460911) (lf 12953460911)) (node (lf 50033282596890) (lf 7674737351848366751806) (lf 50033282596890) (lf 50033282596890)) (lf 94566456066059)) (node (node (lf 46732801187861) (lf 918839882200711232) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 6124985642184786214924) (lf 105015911276715) (lf 105015911276715)) (lf 2040039) (lf 774702703623634968)) (node (node (lf 2214846491) (lf 1117015866581188684) (lf 2214846491) (lf 2214846491)) (node (lf 15369609413) (lf 7674539171474529533974) (lf 15369609413) (lf 15369609413)) (lf 2040055) (lf 1117018062114816024)) (node (node (lf 11879620745) (lf 1103463281961631756) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 936857579513495584) (lf 16040714443) (lf 16040714443)) (lf 3260711) (lf 864785691287486508))) (node (node (node (lf 13758603405) (lf 7822284278442500816950) (lf 13758603405) (lf 13758603405)) (node (lf 1482805) (lf 828743704423596040) (lf 1482805) (lf 1482805)) (lf 15101321435) (lf 954865381221548043)) (node (node (lf 10256632915856606773254) (lf 954868682575216704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956079) (lf 7453178237092054122508) (lf 69823350956079) (lf 69823350956079)) (lf 1941733) (lf 8412535036313332006936)) (node (node (lf 35736342749213) (lf 1026937270790029396) (lf 35736342749213) (lf 35736342749213)) (node (lf 43985364615176) (lf 936849887629803542) (lf 43985364615176) (lf 43985364615176)) (lf 69826371108926) (lf 810733703289798684)) (node (node (lf 102266259734699) (lf 1103503964429336596) (lf 102266259734699) (lf 102266259734699)) (node (lf 123709085573325) (lf 882806693175001126) (lf 123709085573325) (lf 123709085573325)) (lf 3211591) (lf 954857687458938924))) (node (node (node (lf 1695903) (lf 981884781841825846) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 738665108095631368) (lf 101717107957911) (lf 101717107957911)) (lf 140752589668560) (lf 136353132675083)) (node (node (lf 10268876937) (lf 136352327663680) (lf 10268876937) (lf 10268876937)) (node (lf 864796144299262110) (lf 891813890684928012) (lf 864796144299262110) (lf 864796144299262110)) (lf 16040911023) (lf 864774699795087384)) (node (node (lf 55528894341157) (lf 136354072608858) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336164282380) (lf 828753601236353050) (lf 42336164282380) (lf 42336164282380)) (lf 3326217) (lf 1117004868243521564)) (node (node (lf 3288719403) (lf 134703462531104) (lf 3288719403) (lf 3288719403)) (node (lf 5704925204) (lf 7453340383171314171946) (lf 5704925204) (lf 5704925204)) (lf 3162467) (lf 8043618184630142189620)))) (node (node (node (node (lf 1613965) (lf 1117004869854134324) (lf 1613965) (lf 1613965)) (node (lf 1450033) (lf 1103512761730449446) (lf 1450033) (lf 1450033)) (node (lf 2040033) (lf 936856486981271620) (lf 2040033) (lf 2040033)) (lf 136349911056395)) (node (node (lf 936845489248239752) (lf 1117009268303364154) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 136902151184565) (lf 936849886690279432) (lf 136902151184565) (lf 136902151184565)) (lf 531485236082262054) (lf 16644030475)) (node (node (lf 18143888187405) (lf 125352782102600) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530236715075) (lf 828753600833699860) (lf 55530236715075) (lf 55530236715075)) (lf 1859795) (lf 954846692342661144)) (node (node (lf 12282355879) (lf 134699301470216) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 891809487940616224) (lf 5302214727) (lf 5302214727)) (lf 3195163) (lf 1026906485403975708))) (node (node (node (lf 221195) (lf 1008905281033994292) (lf 221195) (lf 221195)) (node (lf 12953460881) (lf 134706147819630) (lf 12953460881) (lf 12953460881)) (lf 122060489244826) (lf 918833285130780683)) (node (node (lf 10537345173) (lf 105560633049152) (lf 10537345173) (lf 10537345173)) (node (lf 104466155454634) (lf 7010429357724455305228) (lf 104466155454634) (lf 104466155454634)) (lf 16040960203) (lf 7822230218754297856024)) (node (node (lf 2080595991) (lf 112158642667596) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 828753600967917590) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2023607) (lf 136349643423768)) (node (node (lf 1515697) (lf 134702523580428) (lf 1515697) (lf 1515697)) (node (lf 1712209) (lf 7010555471708161441828) (lf 1712209) (lf 1712209)) (lf 3260715) (lf 1116998272247398444))) (node (node (node (lf 385041) (lf 1008906378532159542) (lf 385041) (lf 385041)) (node (lf 3557064724) (lf 7674512142180183867400) (lf 3557064724) (lf 3557064724)) (lf 14967070927) (lf 102263037575179)) (node (node (lf 12282224791) (lf 981890279399964736) (lf 12282224791) (lf 12282224791)) (node (lf 96111964126363120197550110) (lf 855760899175350284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906676909) (lf 837753098406936600)) (node (node (lf 53328528744465) (lf 136353669840980) (lf 53328528744465) (lf 53328528744465)) (node (lf 12175256455500754599946) (lf 7305793441184017317910) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 141303889002688) (lf 837755297430192156)) (node (node (lf 24741897609229) (lf 1103478675795738646) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 999900283486847014) (lf 114912791199888) (lf 114912791199888)) (lf 3342663) (lf 981879284283686956))) (node (node (node (lf 1140957193) (lf 1117018064128081974) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 882780298318970888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6778806307) (lf 1008926169741606923)) (node (node (lf 50031738724379) (lf 136353132675144) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 7453340366678639755276) (lf 35738356162593) (lf 35738356162593)) (lf 7584202800) (lf 1026904284635660312)) (node (node (lf 12148121765) (lf 1026943868799320160) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082829) (lf 828759098794573850) (lf 114912724082829) (lf 114912724082829)) (lf 3260685) (lf 954848890426392604)) (node (node (lf 3154468903) (lf 1103478676735262756) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 7674737340853250474026) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3252619) (lf 7822284277342989189172))))) (node (node (node (node (node (lf 548875) (lf 1116998272784269364) (lf 548875) (lf 548875)) (node (lf 7449600047) (lf 1103492970386636836) (lf 7449600047) (lf 7449600047)) (node (lf 2023623) (lf 1071957878195994672) (lf 2023623) (lf 2023623)) (lf 864774695634010123)) (node (node (lf 3288473609) (lf 8043645209526441345082) (lf 3288473609) (lf 3288473609)) (node (lf 106115288719541) (lf 828753600028393480) (lf 106115288719541) (lf 106115288719541)) (lf 6778798148) (lf 123152819290123)) (node (node (lf 120407194837147) (lf 136353669611592) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744825) (lf 7231799298206673846292) (lf 141300197744825) (lf 141300197744825)) (lf 974899) (lf 7822338305145354944536)) (node (node (lf 1876133) (lf 1117019166726733924) (lf 1876133) (lf 1876133)) (node (lf 130305886822541) (lf 909828290133966874) (lf 130305886822541) (lf 130305886822541)) (lf 3244303) (lf 8486484144393913319452))) (node (node (node (lf 73735) (lf 954862084565925940) (lf 73735) (lf 73735)) (node (lf 62125695672337) (lf 1103489672657010736) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711852185) (lf 999907981276201030) (lf 16711852185) (lf 16711852185)) (lf 918828887084204043)) (node (node (lf 1812127763) (lf 8486511182484352008250) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184537) (lf 7674701293364533772296) (lf 136902151184537) (lf 136902151184537)) (lf 16040911015) (lf 8264843990133075312664)) (node (node (lf 86322065875085) (lf 8043735291414593568844) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 936849887495585812) (lf 55530505183301) (lf 55530505183301)) (lf 2007269) (lf 981868290106933272)) (node (node (lf 1368229) (lf 1103486371437723656) (lf 1368229) (lf 1368229)) (node (lf 7449862223) (lf 114361557975072) (lf 7449862223) (lf 7449862223)) (lf 3244321) (lf 8043591158634331406380))) (node (node (node (lf 9887652997286160605194) (lf 1035926878798266420) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3557187619) (lf 1103503967650562116) (lf 3557187619) (lf 3557187619)) (lf 69825498701915) (lf 98964502642699)) (node (node (lf 14295474325) (lf 1117004870659440704) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 8191020978444014092300) (lf 1564735) (lf 1564735)) (lf 16040681643) (lf 1116991673835356184)) (node (node (lf 6375858207) (lf 1117012568583127124) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 7305703369191469744150) (lf 15503843527) (lf 15503843527)) (lf 2105581) (lf 1116987276057215004)) (node (node (lf 90067113590792198824411146) (lf 1103464382010146836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418129) (lf 7453376408669798318116) (lf 62127843418129) (lf 62127843418129)) (lf 3260721) (lf 1035922479140896812))) (node (node (node (lf 647199) (lf 100064014434358) (lf 647199) (lf 647199)) (node (lf 1098979476296204436) (lf 7674521149379438624776) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510329936) (lf 1035933474257109003)) (node (node (lf 18143619768329) (lf 1117015865775882304) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372719) (lf 828753600296828940) (lf 106115691372719) (lf 106115691372719)) (lf 69826572574767) (lf 864774696171208728)) (node (node (lf 87046201075363972919787536) (lf 1117015867520712794) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 8781587010278994346006) (lf 1679437) (lf 1679437)) (lf 3318163) (lf 8412580074508629049372)) (node (node (lf 26391299260428) (lf 1103473178505953306) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107603027) (lf 7674737338654227218470) (lf 6107603027) (lf 6107603027)) (lf 3244369) (lf 136350985486380)))) (node (node (node (node (lf 9518817198302440800262) (lf 1026919677798449204) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 16040468655) (lf 1103478676869480486) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 882809992917844030) (lf 14161600663) (lf 14161600663)) (lf 774704900767711243)) (node (node (lf 5436219409) (lf 1026922976333332538) (lf 5436219409) (lf 5436219409)) (node (lf 12953526455) (lf 828759097586614280) (lf 12953526455) (lf 12953526455)) (lf 15369789637) (lf 125351842578443)) (node (node (lf 119857371906203) (lf 119855223881800) (lf 119857371906203) (lf 119857371906203)) (node (lf 140750441922736) (lf 7010456383720266088468) (lf 140750441922736) (lf 140750441922736)) (lf 64877763379250) (lf 1117004867975086104)) (node (node (lf 15369412773) (lf 136354743697508) (lf 15369412773) (lf 15369412773)) (node (lf 1062962225558880396) (lf 8781587012478017601562) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195157) (lf 8486511165991677591580))) (node (node (node (lf 1122313) (lf 8486484157588052852788) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678096) (lf 1103503966308384816) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083914) (lf 7674728344649111994430) (lf 51683154083914) (lf 51683154083914)) (lf 94565516541963)) (node (node (lf 29139004497941) (lf 136351925010490) (lf 29139004497941) (lf 29139004497941)) (node (lf 34088820293658) (lf 5682263784414951669772) (lf 34088820293658) (lf 34088820293658)) (lf 9076870067985174806694) (lf 1116978479695626264)) (node (node (lf 86321998758028) (lf 8412697194487219961932) (lf 86321998758028) (lf 86321998758028)) (node (lf 11953940565910847266882) (lf 7453376399873705295892) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 8523800631) (lf 1117015863091527704)) (node (node (lf 1515687) (lf 1103496267042521096) (lf 1515687) (lf 1515687)) (node (lf 16040730831) (lf 891820483057057824) (lf 16040730831) (lf 16040730831)) (lf 3162407) (lf 1116992774689177644))) (node (node (node (lf 95118293082253) (lf 837769591081353270) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550840499) (lf 1103503967784779846) (lf 12550840499) (lf 12550840499)) (lf 12913153249393756454942) (lf 136351656099851)) (node (node (lf 84022336846697872777953286) (lf 8486457142587358347328) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956091) (lf 828747003226963980) (lf 69823350956091) (lf 69823350956091)) (lf 130857723052202) (lf 819738699897421848)) (node (node (lf 12819095703) (lf 1008922872280514644) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 855785094336987158) (lf 44535120453641) (lf 44535120453641)) (lf 69826908110942) (lf 8486313007608072929308)) (node (node (lf 11745468587) (lf 134702523645972) (lf 11745468587) (lf 11745468587)) (node (lf 101553901283135817486237712) (lf 7305703377987562766374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3350935) (lf 1117004869317263404))) (node (node (node (lf 1433745) (lf 1117009268034928694) (lf 1433745) (lf 1433745)) (node (lf 531458844581576742) (lf 828747002958528520) (lf 531458844581576742) (lf 531458844581576742)) (lf 15101321425) (lf 125351037042699)) (node (node (lf 10268893333) (lf 1026926276613275712) (lf 10268893333) (lf 10268893333)) (node (lf 7084410014100092207262) (lf 8781415867995595816972) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 13503584177088541343790) (lf 8486367048604578218008)) (node (node (lf 1351717) (lf 1026940570264436826) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 909811792090497050) (lf 44535388872717) (lf 44535388872717)) (lf 3227913) (lf 1026906483658915868)) (node (node (lf 1062944631225090188) (lf 134701985955872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 936849888971980842) (lf 1744981) (lf 1744981)) (lf 3277151) (lf 8264961099116549947444)))) (node (node (node (node (lf 1613961) (lf 98964502806580) (lf 1613961) (lf 1613961)) (node (lf 12819226791) (lf 1103492970520854566) (lf 12819226791) (lf 12819226791)) (node (lf 1843413) (lf 1071961177267748926) (lf 1843413) (lf 1843413)) (lf 981870486713761803)) (node (node (lf 11879456905) (lf 918836586081779770) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 882806691161735176) (lf 16711622839) (lf 16711622839)) (lf 61029808365607) (lf 136354877718539)) (node (node (lf 18143888236565) (lf 1035953265466703944) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 891794094777696276) (lf 5033746499) (lf 5033746499)) (lf 2007219) (lf 8486457120597125791768)) (node (node (lf 10847144907794593103878) (lf 1103458883646619656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 855777391849848864) (lf 5436465223) (lf 5436465223)) (lf 3277079) (lf 8486529180390187106332))) (node (node (node (lf 9740205143287027277830) (lf 8486511179185817124916) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953460909) (lf 134703463465030) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 8781587032269226901566) (lf 122610245001371) (lf 122610245001371)) (lf 837768490630152203)) (node (node (lf 10182836931263069331474) (lf 954868679756546112) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 105015911276699) (lf 6272559594774731063308) (lf 105015911276699) (lf 105015911276699)) (lf 2040037) (lf 8043555118842196099096)) (node (node (lf 2214846487) (lf 1117018065604477004) (lf 2214846487) (lf 2214846487)) (node (lf 15369674949) (lf 101165136347158) (lf 15369674949) (lf 15369674949)) (lf 16712130743) (lf 1026904286380720152)) (node (node (lf 1450149) (lf 1103464381473275916) (lf 1450149) (lf 1450149)) (node (lf 14966972615) (lf 828753601907441700) (lf 14966972615) (lf 14966972615)) (lf 3309863) (lf 7822284272944942678060))) (node (node (node (lf 13758734477) (lf 8043645207327418089526) (lf 13758734477) (lf 13758734477)) (node (lf 3557179428) (lf 7010429355525432049672) (lf 3557179428) (lf 3557179428)) (lf 123710025195727) (lf 102262098051083)) (node (node (lf 100615985504407) (lf 8265123235300205346880) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823350956063) (lf 8191048000041778364428) (lf 69823350956063) (lf 69823350956063)) (lf 1941709) (lf 1116992773347000344)) (node (node (lf 35736342732825) (lf 1117018066141347924) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 999900282413105174) (lf 1663051) (lf 1663051)) (lf 17249018081) (lf 8043600157037493141532)) (node (node (lf 1417261) (lf 134700240994326) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 891813892429758502) (lf 123709085556881) (lf 123709085556881)) (lf 3227975) (lf 8265123224305089069100))) (node (node (node (lf 1695919) (lf 1117012566569861174) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 747672307484590088) (lf 105015777091735) (lf 105015777091735)) (lf 1859683) (lf 1026937269984591883)) (node (node (lf 12416393365) (lf 136352327778368) (lf 12416393365) (lf 12416393365)) (node (lf 864796144030826654) (lf 909828289194442764) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407076245678) (lf 918817891968155672)) (node (node (lf 1315079681447600162) (lf 8486529217773582450784) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 43985633050636) (lf 6494019610548032061466) (lf 43985633050636) (lf 43985633050636)) (lf 3178765) (lf 8043735265026314502172)) (node (node (lf 3288719399) (lf 134704133701664) (lf 3288719399) (lf 3288719399)) (node (lf 46734747664404) (lf 7674701312056231444522) (lf 46734747664404) (lf 46734747664404)) (lf 3285391) (lf 8264979113515059462196)))) (node (node (node (node (lf 1351829) (lf 8043735278220454035508) (lf 1351829) (lf 1351829)) (node (lf 35737416622125) (lf 1103490771766001706) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843353) (lf 999906881764573252) (lf 1843353) (lf 1843353)) (lf 85770362912779)) (node (node (lf 1543675923) (lf 8412697184591615311930) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 999900281473581064) (lf 12416622745) (lf 12416622745)) (lf 495452590436827174) (lf 6715317487938654404632)) (node (node (lf 17594132414484) (lf 136354877718600) (lf 17594132414484) (lf 17594132414484)) (node (lf 46734412128323) (lf 8191120062033862934548) (lf 46734412128323) (lf 46734412128323)) (lf 1859763) (lf 8412697165899917639704)) (node (node (lf 15503581351) (lf 1103472077786349576) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 104465953177632) (lf 6375989323) (lf 6375989323)) (lf 3244315) (lf 1117019161894895644))) (node (node (node (lf 352267) (lf 1117018063993864244) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 1103489673596534846) (lf 864788446912544912) (lf 864788446912544912)) (lf 122060489179290) (lf 1035926877187244043)) (node (node (lf 99516339658901) (lf 136352327336000) (lf 99516339658901) (lf 99516339658901)) (node (lf 104466155454618) (lf 7231790286609372577804) (lf 104466155454618) (lf 104466155454618)) (lf 15906660523) (lf 8043591147639215128600)) (node (node (lf 4228112411) (lf 136353133084748) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 8781397859094644441110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2105593) (lf 7822194192156302082076)) (node (node (lf 1450121) (lf 1103489670241091596) (lf 1450121) (lf 1450121)) (node (lf 62127843434569) (lf 855785095276511268) (lf 62127843434569) (lf 62127843434569)) (lf 3309867) (lf 918828887084433452))) (node (node (node (lf 647185) (lf 1026920777310076982) (lf 647185) (lf 647185)) (node (lf 101716973740181) (lf 6051207670890045292552) (lf 101716973740181) (lf 101716973740181)) (lf 14967070879) (lf 918839882200645643)) (node (node (lf 100066162573463) (lf 1117012567240949824) (lf 100066162573463) (lf 100066162573463)) (node (lf 96114251522628260181950494) (lf 882782497342226444) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15906480301) (lf 7822257240352062128152)) (node (node (lf 53330676293657) (lf 136353669955668) (lf 53330676293657) (lf 53330676293657)) (node (lf 13893214411) (lf 7674728322658879438870) (lf 13893214411) (lf 13893214411)) (lf 3162371) (lf 8043618171436002656284)) (node (node (lf 26941055082509) (lf 134702523662358) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322190992) (lf 1071957877524906022) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162443) (lf 1117012565898772524))) (node (node (node (lf 2214731789) (lf 1117019163639726134) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 891787497707929608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13060754226330580041762) (lf 119854284357643)) (node (node (lf 85231410240267290920763402) (lf 112158642372680) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362584112) (lf 7453376395475658784780) (lf 4362584112) (lf 4362584112)) (lf 62129789599792) (lf 1035911484024619032)) (node (node (lf 1417381) (lf 1117019166458298464) (lf 1417381) (lf 1417381)) (node (lf 112713566560397) (lf 7305703371390492999706) (lf 112713566560397) (lf 112713566560397)) (lf 3293453) (lf 1117009266290098204)) (node (node (lf 4228243499) (lf 134702523777060) (lf 4228243499) (lf 4228243499)) (node (lf 1728711) (lf 891813893100847152) (lf 1728711) (lf 1728711)) (lf 3187075) (lf 8043645206227906461748))))) (node (node (node (node (node (lf 286739) (lf 918833285130944564) (lf 286739) (lf 286739)) (node (lf 11879702699) (lf 1103496268921569316) (lf 11879702699) (lf 11879702699)) (node (lf 1630359) (lf 7231979457584931782704) (lf 1630359) (lf 1630359)) (lf 136349642588167)) (node (node (lf 5435957257) (lf 1116998273186922554) (lf 5435957257) (lf 5435957257)) (node (lf 12416639157) (lf 7231871349203642138632) (lf 12416639157) (lf 12416639157)) (lf 6778798116) (lf 136354475016203)) (node (node (lf 120409073885339) (lf 116556688949320) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115624272048) (lf 7305586274501646270484) (lf 106115624272048) (lf 106115624272048)) (lf 811091) (lf 8265060162915189489688)) (node (node (lf 12148121765) (lf 1035953267077333092) (lf 12148121765) (lf 12148121765)) (node (lf 1062963875027697860) (lf 936849887898239002) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3260687) (lf 981870488190664732))) (node (node (node (lf 188423) (lf 1117009267900710964) (lf 188423) (lf 188423)) (node (lf 62126769446929) (lf 1103490772168654896) (lf 62126769446929) (lf 62126769446929)) (node (lf 136354475966616) (lf 1071965575314260038) (lf 136354475966616) (lf 136354475966616)) (lf 954857684640038923)) (node (node (lf 1220629) (lf 1117015865373229114) (lf 1220629) (lf 1220629)) (node (lf 9150449853405433594008) (lf 8781505937789120135176) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16577781959) (lf 8412417942723020161048)) (node (node (lf 86321998758028) (lf 954875278705459276) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042054213) (lf 1071957876316946452) (lf 55531042054213) (lf 55531042054213)) (lf 2007253) (lf 8412724187497681911832)) (node (node (lf 12416589991) (lf 1103489669972656136) (lf 12416589991) (lf 12416589991)) (node (lf 14027448523) (lf 122058139484192) (lf 14027448523) (lf 14027448523)) (lf 3277089) (lf 8264952087519248678956))) (node (node (node (lf 9887797112474236461066) (lf 136351522357300) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3557187603) (lf 1103512763743715396) (lf 3557187603) (lf 3557187603)) (lf 69825498701903) (lf 837769590141796363)) (node (node (lf 117110136348821) (lf 918839885556187200) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356244535) (lf 8781316788803793485836) (lf 35738356244535) (lf 35738356244535)) (lf 15235375275) (lf 810731504266543128)) (node (node (lf 10671579287) (lf 981901275455766612) (lf 10671579287) (lf 10671579287)) (node (lf 15436726471) (lf 7453277321781414592534) (lf 15436726471) (lf 15436726471)) (lf 2007277) (lf 810733699665920028)) (node (node (lf 10994466657705893576714) (lf 1103472078591655956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192777) (lf 6494019617145101828134) (lf 62128917192777) (lf 62128917192777)) (lf 3309873) (lf 94565516771372))) (node (node (node (lf 647215) (lf 1117004869988352054) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 693629111553441800) (lf 1499191) (lf 1499191)) (lf 6510329888) (lf 105560632983563)) (node (node (lf 18143619751945) (lf 8486529200181396406336) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691372703) (lf 828755799320117260) (lf 106115691372703) (lf 106115691372703)) (lf 69826438291535) (lf 7822284261949826400280)) (node (node (lf 2617548835) (lf 8486529214475047567450) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 101165404782618) (lf 44535388921925) (lf 44535388921925)) (lf 3350935) (lf 8486367050803601473564)) (node (node (lf 97318390292621) (lf 1103478676064174106) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 828759099868315690) (lf 1745107) (lf 1745107)) (lf 3342673) (lf 136350985601068)))) (node (node (node (node (lf 1155209) (lf 1035926877187407924) (lf 1155209) (lf 1155209)) (node (lf 11745452199) (lf 1103486373450989606) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 891817192172601406) (lf 16577716423) (lf 16577716423)) (lf 837755296490422283)) (node (node (lf 9731940489) (lf 102262098165818) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719513) (lf 7010555456314998652936) (lf 106115288719513) (lf 106115288719513)) (lf 15369543845) (lf 136354743484427)) (node (node (lf 119859250954395) (lf 1026943867054456904) (lf 119859250954395) (lf 119859250954395)) (node (lf 140750441873584) (lf 101165002129428) (lf 140750441873584) (lf 140750441873584)) (lf 2023669) (lf 8043735262827291246616)) (node (node (lf 1368103) (lf 136354877800550) (lf 1368103) (lf 1368103)) (node (lf 1062963875027648652) (lf 101166075904032) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3162391) (lf 1008892085954936860))) (node (node (node (lf 1188963496839159814) (lf 981883682330198068) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879702701) (lf 1103512762401538096) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083866) (lf 8191237178713918963774) (lf 51683154083866) (lf 51683154083866)) (lf 136350984929287)) (node (node (lf 46731190542357) (lf 102263038017594) (lf 46731190542357) (lf 46731190542357)) (node (lf 34088820228122) (lf 666609712812425228) (lf 34088820228122) (lf 34088820228122)) (lf 16711999717) (lf 702645113209454616)) (node (node (lf 10537304204) (lf 1117012568046256204) (lf 10537304204) (lf 10537304204)) (node (lf 125908377247941) (lf 6272586621870053474326) (lf 125908377247941) (lf 125908377247941)) (lf 7986798647) (lf 8486529178191163850776)) (node (node (lf 1368201) (lf 1103503963624030216) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 936856480001851424) (lf 13893198023) (lf 13893198023)) (lf 3211559) (lf 819749698637578284))) (node (node (node (lf 112710479126669) (lf 1116994974383554614) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856883) (lf 1103512764146368586) (lf 12550856883) (lf 12550856883)) (lf 105785658228184424664121374) (lf 100064014286859)) (node (node (lf 10256524826167014998022) (lf 954868681635692608) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356211759) (lf 7010456379322219577356) (lf 35738356211759) (lf 35738356211759)) (lf 129757540335786) (lf 7527091320773662916632)) (node (node (lf 14966579351) (lf 1117015867118059604) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 882806692101259286) (lf 44535120437257) (lf 44535120437257)) (lf 69826908110910) (lf 810733702350274588)) (node (node (lf 12550774955) (lf 1103486372243030036) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461298487312) (lf 8781442903887011250214) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195205) (lf 8265096202707324796972))) (node (node (node (lf 1695889) (lf 954863185017077814) (lf 1695889) (lf 1695889)) (node (lf 531458844581576726) (lf 7010456377123196321800) (lf 531458844581576726) (lf 531458844581576726)) (lf 141302345490641) (lf 1008918473160097803)) (node (node (lf 10268893321) (lf 1035933474928508992) (lf 10268893321) (lf 10268893321)) (node (lf 864796144299327662) (lf 828759097855049740) (lf 864796144299327662) (lf 864796144299327662)) (lf 110621361578709332299202606) (lf 864774698855563288)) (node (node (lf 29140078338083) (lf 1117019166055645274) (lf 29140078338083) (lf 29140078338083)) (node (lf 43985633099844) (lf 6272640667264605274138) (lf 43985633099844) (lf 43985633099844)) (lf 3260681) (lf 136349911416860)) (node (node (lf 1062946280693858444) (lf 16443179040) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 999900283755282474) (lf 46734814781461) (lf 46734814781461)) (lf 3318163) (lf 1116992775226048564)))) (node (node (node (node (lf 1220749) (lf 8265060178308352278580) (lf 1220749) (lf 1220749)) (node (lf 16040452263) (lf 1103496269055787046) (lf 16040452263) (lf 16040452263)) (node (lf 2040021) (lf 891820490707484740) (lf 2040021) (lf 2040021)) (lf 1008892084880637963)) (node (node (lf 14026940553) (lf 1117004870256787514) (lf 14026940553) (lf 14026940553)) (node (lf 136901614297241) (lf 891813890416492552) (lf 136901614297241) (lf 136901614297241)) (lf 61029808136231) (lf 16643915787)) (node (node (lf 18143888236557) (lf 125351842578504) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 936830091722489876) (lf 5570617411) (lf 5570617411)) (lf 2023651) (lf 954846691403137048)) (node (node (lf 10847144912193109417990) (lf 1103463281693196296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 999892582073188384) (lf 6376005711) (lf 6376005711)) (lf 3326231) (lf 1026906484464451612))) (node (node (node (lf 1253513) (lf 1008905280094470196) (lf 1253513) (lf 1253513)) (node (lf 11879686289) (lf 134704134553680) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 8191291225207982391364) (lf 120410684874907) (lf 120410684874907)) (lf 864790088797028363)) (node (node (lf 10182981046451145187346) (lf 1026926274868215872) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 105015911211163) (lf 6493920523659648335884) (lf 105015911211163) (lf 105015911211163)) (lf 16644882660) (lf 1116987275788779544)) (node (node (lf 4228128799) (lf 1117019165116121164) (lf 4228128799) (lf 4228128799)) (node (lf 125358554316997) (lf 936831191234117654) (lf 125358554316997) (lf 125358554316997)) (lf 2023655) (lf 1117019161626460184)) (node (node (lf 1515685) (lf 1103472078054785036) (lf 1515685) (lf 1515685)) (node (lf 16040714439) (lf 828755800930730020) (lf 16040714439) (lf 16040714439)) (lf 3162411) (lf 8043645201829859950636))) (node (node (node (lf 112711552966797) (lf 1116998272918487094) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557179412) (lf 7231790284410349322248) (lf 3557179412) (lf 3557179412)) (lf 15101321423) (lf 136351924568071)) (node (node (lf 10671562903) (lf 8412697187890150195264) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705591) (lf 8781343810401557757964) (lf 69823216705591) (lf 69823216705591)) (lf 1941677) (lf 819738703521300504)) (node (node (lf 53328528777241) (lf 1117019165652992084) (lf 53328528777241) (lf 53328528777241)) (node (lf 99739700883462732043010058) (lf 7231979443291280621590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249018049) (lf 8264961085922410414108)) (node (node (lf 26941055131685) (lf 1103472078725873686) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751244) (lf 909828290939273254) (lf 123159329751244) (lf 123159329751244)) (lf 3260743) (lf 8412697176895033917484))) (node (node (node (lf 113261375897744) (lf 8412724203990356328502) (lf 113261375897744) (lf 113261375897744)) (node (lf 101717107859607) (lf 101164196823048) (lf 101717107859607) (lf 101717107859607)) (lf 6913040483) (lf 136353669611531)) (node (node (lf 828746454143238280) (lf 1035940071326974024) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 860289795624386718) (lf 936849886958714892) (lf 860289795624386718) (lf 860289795624386718)) (lf 62129856716849) (lf 954846689523990552)) (node (node (lf 1315106069726666786) (lf 1026943867859796064) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 114912724082885) (lf 828755800259641370) (lf 114912724082885) (lf 114912724082885)) (lf 3195149) (lf 8412670146501176623132)) (node (node (lf 4228259887) (lf 134705073340448) (lf 4228259887) (lf 4228259887)) (node (lf 5704810516) (lf 8191210146121038413866) (lf 5704810516) (lf 5704810516)) (lf 3309935) (lf 1116994974249336884)))) (node (node (node (node (lf 1613973) (lf 8265096207105371308084) (lf 1613973) (lf 1613973)) (node (lf 62126769446959) (lf 1103503965905731626) (lf 62126769446959) (lf 62126769446959)) (node (lf 2039961) (lf 1071964475802632260) (lf 2039961) (lf 2039961)) (lf 837764092583575563)) (node (node (lf 1812111379) (lf 981886980865081402) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 1071957875511640072) (lf 16711622837) (lf 16711622837)) (lf 531485236082032678) (lf 702645109585575960)) (node (node (lf 17594132414476) (lf 16643915848) (lf 17594132414476) (lf 17594132414476)) (node (lf 55530505150531) (lf 828759098391920660) (lf 55530505150531) (lf 55530505150531)) (lf 1728691) (lf 8486484142194890063896)) (node (node (lf 15503646887) (lf 1103473177297993736) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 107764488110112) (lf 7449731147) (lf 7449731147)) (lf 3277083) (lf 136349911744540))) (node (node (node (lf 614411) (lf 1026919679543509044) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 1103490773108179006) (lf 1466419) (lf 1466419)) (lf 120410617757850) (lf 98963563118603)) (node (node (lf 12147957909) (lf 105561572573248) (lf 12147957909) (lf 12147957909)) (node (lf 104466155389082) (lf 7305577262904345001996) (lf 104466155389082) (lf 104466155389082)) (lf 15906463915) (lf 8412526029114077249560)) (node (node (lf 6375596059) (lf 8412697198885266473044) (lf 6375596059) (lf 6375596059)) (node (lf 12027736542807803314182) (lf 6494019608349008805910) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17249018041) (lf 8043555121041219354652)) (node (node (lf 1515657) (lf 1103490769752735756) (lf 1515657) (lf 1515657)) (node (lf 53331750395977) (lf 891813892295540772) (lf 53331750395977) (lf 53331750395977)) (lf 3178801) (lf 954857684640268332))) (node (node (node (lf 253963) (lf 1035927976699035702) (lf 253963) (lf 253963)) (node (lf 1098979476296319140) (lf 828744803935240200) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1008928926708908190) (lf 954868679756480523)) (node (node (lf 1253401) (lf 8412724209487914467392) (lf 1253401) (lf 1253401)) (node (lf 106115691405495) (lf 909804095509102604) (lf 106115691405495) (lf 106115691405495)) (lf 1957999) (lf 8412553050711841521688)) (node (node (lf 87045020344130017658339344) (lf 8412724223781565628506) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14698520779) (lf 7674737329858134196246) (lf 14698520779) (lf 14698520779)) (lf 3187075) (lf 1116994972638724124)) (node (node (lf 26391299309604) (lf 1103489670912180246) (lf 26391299309604) (lf 26391299309604)) (node (lf 123159329751184) (lf 7231979452087373643814) (lf 123159329751184) (lf 123159329751184)) (lf 3195211) (lf 1117015864433705004))) (node (node (node (lf 3288473613) (lf 136351656575030) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 936823494652723208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1876195) (lf 136354072313867)) (node (node (lf 85232590831888008332066826) (lf 1026937269984591944) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362584096) (lf 7674755338759085572108) (lf 4362584096) (lf 4362584096)) (lf 7583957040) (lf 83570400493592)) (node (node (lf 15369347237) (lf 1035951068054077536) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323589) (lf 8781442897289941483546) (lf 130306155323589) (lf 130306155323589)) (lf 3326221) (lf 954848891365916700)) (node (node (lf 7449468971) (lf 1103486373316771876) (lf 7449468971) (lf 7449468971)) (node (lf 1728663) (lf 909828291610361904) (lf 1728663) (lf 1728663)) (lf 3219847) (lf 8265006135112823734324))))))
set_option maxRecDepth 524288 in
private def p22977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x354608d80449a9f12042644d4d99ca00d26a5c45b1a930fac21c4d47828e042a6a2c4dd0719350e126810a9a830bec09b802e9a7f050413480cc9a7b0fac22984389a7702041b680489a2b134c68a4d3980ae04aa69bc20b0479331e1348cc70b2a064a69ac1bd1531322e0b38cd51916064a699c24b04bd34c61cb85ee9a5f053403b4d2d869e0db401a8cc9008d34ae0a780dc9a5313542674c978b1e325a683c1fb02d600f40148cab0b1232bc2de8d069a4f11dc2444d2580f63352691c07507b134861798d1f85ea093c1604d1d85c601da68dc20b02a233a262ec15118b93466188833a99e705346794d178772342262ec21918b9345623f84ce9a27101c6104ca7994e05822bec1db0af934461b680469a1f0ea41ec4d0d84860aaa685c2490559342610c84f49a0f064c0e4826705520bb2682c56d0065340e1db83469a0314a429182a699ff135c0f44cfd829a037267dc13b014a033a67cc21905e533de26a854899eb0b1417f4ce185520be41764cdb8ada335266bc133022a00ba669ccd5199f15a42c785f48afb05a4022857d038d32b610c82f4995307d464ec07f03ba3272652c3c106dd0a062d98c6101a509e613c85190501328e654833c993b00e46514c8f807232b2641c029190516b601585ac98fb04d464e45ff810e33822fec397191d17ee0fb8cce8bf30e7465245f7826a31f22fac13519b517ce09a8cd28b7307ec2dc4033804a00ca0c9c0290325012601c8048838f00f40e340ff807603fa080c03b02010cfe015833e867b00ac19e4045807201121acc03f06b10cee015833a868700ac1a1434180560d020ccc0290331065e014819681a7009c06940cf804e033a068c02701a1033601380cc86af00fc1ab40478072011a2f8c3c306dd072601e81c886b700fc1ad45ab8bf616aa298c5fd0a6111f62fe847c8bdf17f466b455d8bfa15722eec5fd0bb917362e685f08bcf17342f345ed8bde17da2e7c5f50bd9169e2fa85a6801b17fc00645a98bfe173a2b0c5ff0b5114c62fc853088fb17cc23e400d8ac200322aec55d001900be0418025005d32060148c8081fb04cc07e42638a52098a248c52509210fee29383fa84c314a413042658a52099212fc52904bd03ae0758cb298bf14a462f4cf3843232d2665c52f0a1900be665802e99e3101c60540fd8076027c08a80fc998707dc04482fb045104f609e8cc71986057a663c13d005209a46634cef88be0fac21f45cb89ae07aa2d8c5b10bf6172a2ccc5fd0b3133b601c807f03ba011263ec09d01c20332034c06909ee31f20cac0290329161e2c3806899d702641d4807699d302641d58076995b32b40244ce7846601da1e6c4f7079933962e885688ba7166c2e94c8183f63202671c5d30bbf17fc2ef4581804a157a018c0690b0217f42b4803099c30d3c1e54cdf84d216d266ec46108a1162e2c580688abf01a42af858099b7009407280ce98af118c62b4cd98ada179266bc58100d131f663e822c9907320c0ca4cd5804a00ba2e1c56d0b8500d6012803499a7039404181f50b6933460128c7a999f0bec1164c8f88c60f422dac025199e17bc2da8193000e323a667c0250ae200ba666c02501ca03422cecc9f0b3932660068069193215822dec5ef0b7932b665680688b07160c0344c5780d20f4462b85809997329c0af4cc98ada15e2663c0a50199071601e81c4998b0b3417e4cc3993e16922bfc5e70b9a15fa2bec5bd0bde15f22b3c5670bcd16262c480689983090c12b4cbf84860ac265ec1bb04f532ee0a482f6997311142334cb784920b5c1564cb5875a01da659c14d04ea0372658c24304a916de2fe85b68b8f01a42e38c80995f17ec2d84ca78b4a15b62fd856c8b2703940af4563804e158a2c2c07305ed158e03485850ac6164c06945778bfe15da2dcc03d005205ac65381c70b5e17fc2dc45c78b8e16c2656c5810bfa15d2115c07f03ba08aa2edc5db0acf01a42b3858a8b5b16b42afc55f0ad200ca655c58500d117562fd85d4995316d42f785d8994f05ac0ca4ca5862a0d0a651c045045217062bb85ff0b8132861d38076993f17ec2c945c78bf616122b2c5650b8d163e2fe858e9927009c6494c9d804e020c0728c7b805e01a463d85688b3f17d42cf4c8b991616b264dc5fd0b59166e2ff859a8ba317f42e84c998bfe160a64bc5a102c13256044815f00d231ec2d04c93814a324603485850ac6164c06745958b2a17d42d94c8f819a00bc646c58f191717f42b44c898b4616362ff858c990f15942da4c858116057a641c5b500d215942c44c8182d6064a63fc22900d231f62df8c7b8bfa1602178c52b0a9d0bbe178807105dd31e603982f298ef036413f4c75809e0e3a639c0fb023931be2948c6e98e3086c17e4c6f84960982636c3e5085d31ae296855098d3029c12b4c6782b20bfa1f0c21103a50f5e1eb806f07c1319629682d104d917262fe85c898c7175c630c5f50b29129e1a384a1094e148262fc24d04bd31761dc80768bd317f42f44c5b87560f7a62cc5d118af17f42f04c55841a13d2629c3af06c511be237854898a315642a44c4f87520d1a626c3a907bd312e1bb8c49874e0d8a623c4dd0a913116029854507aa0e3c621c01f025d31062558c3a987f088c27f4c3d84920b1c1554c3b841e068261cc22303bd24ce1e083c71265) (q (ReplayFast.packedGroup 6 0x39026c1c14b1d0112ae10b84aa8c73054465645f7804e17da144c4d31b0502f605e82888c5b083c0e946258c4a134c346863909ae18b40b98039007a078c3164ea9892e16b2753c10708793a860838d9f8876147c1604675807600f465f466d8772189e10980768c4b18e431286271aca3a9a313c6390c4a1054313867509a600fc01c8ea10cd919d66cf86248c4f00e401e84d709a6189c75286749d4f00e401e84d709a618a475286828ce3029c12d462589a6189426a86708c4b3a9c26b86249d4f00f401c8ea582e6078a312c4d50c493a8e127827a8c77086c18746398c7600fc01c86390c7e3a861e083708c77135431d4031806200146a64e9f8bde3a76002833a9b7b36f42654e4981ca3922646cc8d00693a6e0738d409d33093415e4cc38126016252cc1d7198516b652c85ac9d2f0ee40a8845e9d2b203447f80b30ed93a4e4ab8329126d3a461f4843a9d1f052c0854e8d8946340a664c07b1992335221bc437022132ee13a8cba9c830ec47204e8b829a0bd2744c1cf03d116762ce81009d0f15842d74d3b86220e5469d85790baa0cea742c2410a19386e24b8e1a9d07149c29184269d0310d40864e7f8a26143c2094e77826a39da73ec26705d939ee23683de9cf307e42f74e778112324273ac1351ce702740674e718286033a2d5c1dd02ce07d464e8e7105f215e42d58caf1b8e064c1298267054d39c60ee8044819b050c0664cdf83ea021466f4e6f84460c02736c1411c9139ae09a802e99a70274073808319a539a609a8ca78106329a733c11b00fa011a732c51b07f529ee53d8a7f069229f2731c34914c9398613485f2994f03946538cd48b9b07740244597889a17342cb45678ace0f3a2c5c58b0b9a113272fc1670325397627082d105e1396e23885489cb3147c28c84129caf02140fa8c7a9cab292c1a78a409ca705ac6414e5182e6096a66fc14119bd393e0838e1e9c9b2e941a68ba0975b2eb41a68bae9c970f9c1fd4e498402337a5a7cb4f01ca2e7a723c34b183539165f481d917f9355e1018d569b230f9c6c84e4386be1322720c43508bd38fe26e8057071d176e2ed83429c7b059c7104357862a0d5a649c13b192538ee1f283f09c7305cc2454d55982e2a5a52cc00b1aa9295e52c834914ad305e1a6834f182d38de2b485d1067538d626d85489c6702c41fb419199aa15a40c885ee9c6314ac717c4e10a9938b60708a5e960738b407280e7160538b658780e316690a0614081989c5729940708a5a9c5303945d34e2785a231aa712c10702512c2607280e71611368626d81891b42097a711c56f069a00d2068cc8d01a138860fa8c828b5b16b40ca4e1f849e0af270ec1671c37080c0ca4d05879634142f24e1983f201fc6554e178856040270ac02702861622709c43518a5384619a801d09212086088812a8eef055417f474b851a0c2a358c6b10e961a9c05887768e9702b405987128d631afc3a580af10411a7635880430d39383e1f38e0d8a761482705c50904b1382628183f285130a246374e0787d610e46d784129c0b0c942424e038256005c0944e0186be0e326ffc477090937f602183749b3b367412b4dfb888a10b26fcc2d105fd37de1848df5843613ea6f9ca8517a60d2c5ea4df182f609926f7c17303bd37b60ee8ae69bd70f9419183f09bd30ca42454de7878213e26f2c4770a19378e1e384f89bc312cc0d04ddf878611926eec3290909376e26f854e96172c3c58581171571373e12080ad04ad2eee120825695e3076c0eb8af095c72b8c0ec8bba96d30f9405883f2962305b46584b0d888231aa56dcb0d1b9e2c4408c8ada961b2c345b44dd9888a10ba6ebc5290a91375610d84fc9ba70f941f94dd1877613fa586cb0d02362b3a6e7c115022e2aea6e6c03d03e616221adc39b062a0d0c671835a9b97125c1a04dc9807e0e742f74dc782ce05d26e2c0bf04c9370e0a482b702153706270891e9b7f088c17e4d4d9a9a0cea6dec4d109aa0d8a138c4b3068d09ae135850504e136ee1b48046895712ac0d0459f8b3e15ec0234b3d834e2cf26dcccdb0af1332666480449b6f084403b4db589aa132a6d9c09d014a2ab26d8c20b05e932460138c909b5f0ebc1a342ed82920adc10882ec9b5b0adc1f04dab858a070c15d4da985be093c15d4da780ae04ba6d2c3b918a91a5623b84868d2305ec12f468b8aae1522332c03f007610c2315c6950a4618ac2a4853d0d2918f610882f48c571a2c26b862b0a8a1a4434a8039007a078c0f081730436088c31e866505360c3a1eec09307b91a2e34584b50d29368e12082549b4314742484d3d86be34f26cfc03f00720ca41b94d9d8a1212126cdc3e907f5366616682ae9b2f00e401e8d6e9b2b09341314d9389be15326c8c32f07f5363e29d84129b1b14ec13e4d8b84820b441374d89865e12426c3c53b01b209f26c2c1cf0581360e23f84c89b030d7c21c4431888a10c26bfc03b007e356a6bec21105e535ee0ae846a9af303141fd4d7787d210e26bac1071ae70fac21d4d71818e098a6b7c22303c135b605981209ad7073c2654d698a4e15226b3c1cf0575359601f80391ac1358e11a83089ac30f0c1b84d5f807600e46aec159023d356e1f284329977084415b8cba9ab300a42ec85d5190e32ac00181949aaf00fc1cf85ee9aab0cf46a9cce50065) (ReplayFast.packedGroup 6 0x132a806c3c308d1402e0428032a0130b2417e4c8d810632342fb4e29890235aa5aacb551c522a72651c3a302ce328a803c3550991145e12182ac84ff147428b827ea00b0924163826ca00735ac0e78f2e9ad7135c6b542a58aae0a9273ac0e11ce9351602b8d44831713740c54d8989b236222e6c07f0b99380626a8e009aa301f46a845ab80f616aa0c8c0290321386e106823c9947125c6518e1aa0030d3c01a4d4d8ade3352578c0e515e20d3463085f500123532649c03b19253cfe0768fe084733cfc1804231847208c403b4fff87ca0fce05783f29ffb006c00f81269ff70e7421583569ff30b343f84ff78b3615aa1fac3e507e91b2616686c89feb10e421f8d4b029601da7f9cd7d029204aa7f8c01d025d3f767ee88f49c5b114c6b94b03960629dc7168a529fdf070c07c82ae9bdb2f9c6f68bb69fdb117c7208feb82a20af27f4c4411ae538361f58e0c9fcf081c10684ca9fcb081c0e94f7f80d63dfa7f1c95d1c7738ec4b94261849a09827f0c14701b9317623f8c5c9fbf0b146c64d8b8a5a362a7eec8b1058e22027ebc2cd05fd39367268a76820b041421d4fcf9f9e3f5a426c2cd10993f6e13985209fb310241ff852098bb31742654e578052395a7ebc88705ae215a7eac2cd0aa13f4e1df83749fa3036413c46e3858e1b8a018c02b00613f3e16882cd109d0d6e215835a9f9b036c6c74fcb859a0aaa49dc921077e24ea62ec47f09ae133c1d9817f18b93f262a08c1a9b3f0b341784821878213fa026c04d1041348622c80db082531760f484b118a9123e23f84d7039e132c2478c5d020e367c15f821902a2348262ecc5d1f91206640c83bf1021317626b81cf00ae05fc0f6448f88fe135c0e784cb16b6123c0838d9f18ba0afa247cfc90a4a3f140e7847f09ae133c26583b316b6015c0f6848f07be0e3a7e4c1cf08fe135c26784cb07660d8a68ec2e11a393f1e08182be9f8b135c6284b5b809a08e40f54a6196ba29841a68b5a9f87041c21f456789ee159a7e0c06d00d60bd27dfc7e302e6210a682c3671a091d2e2ac82df0e953ef60c0825e9f630ca47d84fbb814e3eb22bfc4531ae90f3e2bf83ce9f731f940b988469f6f0a6c1854fb582da12227d9c2d11b7d3ec619388fa9f5f0f541e980769f5b01040974fab847e095a7d4c1731f4f096c12a80a70a123e2c1fd4fa5868a12b263bc53b18ed3e8e22287229f4314b479c4f9f86b217742ba48f986520c9c47c4f9d80a604ba7cdc4410aa13e6607c81289f2f140c2174f95878611aa7c9c46306013e460588e889f1f0b146df4f8d84463daa7c5c319091131a663481289bc337840e04f8989661f127c3c1731f0b095428484869f070f1c2324f8181622eea7bfc07307b13df60ae86b49ef703e46ec4f79844613f27bbc15d08cd0636061818d04c518f6160863d05793dd605882569ee702c412d4f71840e0aea7b0cf610fdd3dbe2a2830e9edb0f0c61f4c77852631da7b5c15d06013da605887009ecf0c8c7194f5385be3d4a2d8c52d0a9d0b6e2d882da9ecb01041ba4f6387860f1c4034f618a5a15327afc3c106e93d761c6809307bd322605b8c8902c13d6e20b855a9eb30f0c27c4f57896a25c27aac44508c93d4e29d8ea292c312bc4b04f179e2e09527a8c54506153ae60538eb89e9f142412a4f4d88ea121a7a5c2231e213d261628e1e86e30f0c02183709e8f0f0c27f4f4589be13ea7a1c4e11e83088c27d4f3f83ba096a79ec0f91e0d3cee18c8e4a9e7311142a84f3782ae047279ac7df1e1621e2799cbbb10f13cc60298331071d3cbe28e82ba9e5b093c7074f2b815a3c926aec0431ab93ca629b85209e4f0a4c7824f2588321cca791c0891c793c861f48f1f804200741fd4f1d85a20bf278dc2f505750b0e12782c29e330c9c1f84f05833e3c12282c50504a93c5e11f82ba9e2b0ca41f846c7815e1b1a68fc10d1a3e0afa13dc535052209ea665c24119953c461808f1103c93c4e1628c709e23046c12d4f0f8a7209fa786c1731d653c2e0b98da29bd305cc6f44f09820e1524289843a9e0f093c16f82bc9e0b14e47514f038086078a780c04306e53bfe1208efc9df702cc77d4efd82da095277dc32907ed3be61df836e9def0efc2354d1f821a347a77ac2c11de70aec0a4810c9de30e9c1ef4eef82b205543934eed82ae11aa775c15708cd1bae37587649dd301cc17a4d79866235e2773c28d04f13b96108814905e53b8e0538cc09dc303e465f4edf8482096276ec5231db715542a44ed98a5a0b442a74ed78a6e12b276ac0fb197d3b4e0598cc09da30b142a74ecf84fa3b360a3810c9d970f9475e4ec982b2048a758c2351d613b1e3fc82d10fd1300e6008b9908c6300a152c2a506151abe05980b10d5d3b161f28dfa9bb30f946ec468b8a461a2a761c2cd11513b0611a81ee9d7f02cc5dd4ebd81660fca0c5c3330316124275dc79f0166256a178c4e105e13ae60b6825a9d6f02cc12b4eb5816202cc3524eb38166096a758c17f03dd1bae0ab86ea9d5f02cc1fb4ead878e11aa755c15911e53a261f98e238a16095a682c0871a092bc60438e2295c72bc45714e1980723862663c201198d3a0626b8e889c2f04fc70b4e0f8a4e383a6e5c3a31b9534460408d109a5b02046964cd781ce335a2fec08b0bf917ee04485fa8bf300ac2fc4e418296))) (q (ReplayFast.packedGroup 6 0x3942e18aab04ea2aec09b8c82957b39c4562805d20f1167655c909305022adc55c81bf14a207d45579097075a0f7c230846d158a39c409c859d1556398463e8ca7157600f401d8113156a189e6e18aac8b3b0eb4014820301e216742e3c6271569167601e82030806037456282671ce204e42e344b982723722207c2fb02c9102e04c8abc80bb080c02e820d19d101765578a51156e085c1c8805d15660c1625284f480bb085c072805d00ca080c2f98e611572099c55d863905ee0be418282a9081636cc556840f08c2428483a440f80ca3a5c214859d0be9102e4d982b521562b041cd8abf0816103c29084b90a9142ae0978d82842f085c10c8ab31cc22aea854c135155d356624b8c839ab2320c1a141a7834e2aca853c3b5075e2b142158ac0a09f17548094cb588062b12649c34d2129315e09c8c5699170f2c1b28c53089b10a42264abd841a32d2101d09519162b0c84e8abd157e41c45598073068e100424984a3080e2b145638aab1ce2413c101819919262aec0a48aaca147100455f509d810e425255ed0711566428c555814d157608046458ac3155e022c55e8a51069a0e542d68497158e01cc038909c957b41c4559802919162b0c8518aab155e022c1ca8147155a00ec098814d1576080465585d5002a2af4852c3491a31428e6458ac3155e0e540458af12129427624984f49ce30e847388abe9917322c84a4e71874a3a345634c8b99162aec0a48aaf01060544562814d155636cc84e8e7118c23532645c4ef19162abc041813100e601ac17d90a302ca11841ef50a399162abc04190a18b4e3532645cc8b15562abc0418147155a00ec0a78ac520e22acc10083bb005204c48278ab9080e2afc1d085ef0b7e06ec55b84f90bf5322e645909f81ca2aba645d071156609a41008aaf010639846458ab1036a2ada84ec14d21372abc0728aaa9c93392455750999b5e2b0284bc085212b2e4c528504f955e2ae48279093835a2aca827d09101ca2aac2038abf010604c4012814d157608140a38aad007632ac65785d52126413c1a15093892e158e2038abe834f069c55c44ef956e0a060dd8ab8841f2b1c27b8399011a124c0f884071556009c0a081991566083c55a8dcd0bda13bc2a5908e833305040138269000632ac2b18caf000e0662001c00100060a02710c03d02d63882848c3a3074a2afc847c401158941d62e1816499c302645618395072e41d455f45c381be039406e8aaa838b07cc0eb85c319c2071262bc39718ad068e55c81a3156142360038194a11704dc0fb85eea11300f40fe8caaa10f2ae413b8aaaa10b07d41ca802b011a0ee41d98ac5158200fc5578139195617548098349002a2af2841c007032542060438032a0ff09dc55c507d87460d02729c03d1ca541ee55a82ed155941e62018aaa96d70234101834d16d541de0eb85b8a0eb10445624ec39d862ae2839cab320e306b455c4fdd81e22ae2761caaf02662ab466ec0f11fc12e4e0df8ab89617104456283df074a152c0a28cdc8de7118c5c9431f863e2c2a371cec311d5101620283fd0a411b5e36386e30de51b1e36386d69f9f3f3c7ee45938106164a663c8d10ed602cc40247539d7e22023a6c6af0e35177e5a78a9486b3178c2ef83588d97059c66346c98582052415d46a98d521de4058874c8d8f1b2436546af8d5e1b1c3a9506f82da3a02426c2d110993ca61f38f289d63136c7584e45973a03945a64e1782b20c02579ce4515e517e608b81608ba717e42e98e169ccb0cbc7328d8883cf079c10582c1029201da836c17b03d141ae12380a904ad41a609c802ea0cf1cb41e1870ca0bb41744135065869a280a831c5250a46067c25b5061895a12da82fc39500614176194881aa0b7021c0428a2a99cb3394809505986f6024c1d383daa0af05cc34a4da9839e36a23c9c1ab06111d8e3b18792a0ab080c0fa8a2ea0a7059c828c1f50329413e0058194a09b06dc4d1504b83420702824c1411ce540060439000a08f1e44059894ea08b1b140b98732a0871df40588750a0831cdc058884285b702440974069811a01a20cbc20104d20b6c0cb503f8a720a0a81ec52d05ae153a81dc4d7206f12042654d638546358a747c43f1d1e10e27f5c08519a93e5e1af8ea69aaf052c7f5416388c6058a64ec2fb03ee32722e1c5c319a9322604e8135191134ce16b824905550c7e7cb8d57206d05de0ee800b0b5e15dc2b085cd02ee11e418f8484850f0a1c6994f97823640da754c201032d2dae1d18ea895bb11147cb854c95a32b4408c811515b92b46568811b16d540e60de830ea06f2b6408a8acc9aaf04645b345a19aae16822e2c5a70b8940d61d8843506c5170e2e18228a06708042f7433d862a0e6c19e503180d601cc1ed502f80861ada565c03d00762b2a034c1f900d140b6249816703291e3626b8edc8ecf1e34354815d0ecd320e002800b190540ae1d2839908c9403e269900ea053003c0e0502786be10fa812c3b106c5408e26a868aa03f070c6864763a03e1d8a810c2351d01407e3c7879109661e342708df5203d37de1628df6a03f1e4425982a30aae1e3418482c505e21e3a80ec28f060d0a161428c6ea0370a146995019811a0e5c63f43dd86f60f721e6c08d0799405e092810ca02b050c739501387360c5419d5011813e04cc07f500f88fe) (q (ReplayFast.packedGroup 6 0x10e22c0c04103b237b22b1c6a90ac602bc05986c08ac71c5405688228abf0b1c16b88be85cb3f6c1ca8e3683370a4c0cd82e51fa113be26b868a85170a2c637420d80ea08341038dbc89db1354721406980fa045c03444a789ae073c0f6445186620fea208c4dd03dd0ed61da80af01621d3a1dac77b015a20921d7c3af0eea02b440e43af815e02c43a443438fca1f7c1e187cc867f1e7c05688468607093c08842ed8ab20c2a13dc145203108b6240847f096d085e2ab879304f5083e04c8c5a8407136c24841fb89be403a0e2c4d7039e133a0d3c35f1a51068e06482628323014c198838c82d70224730413b8d8e1b5c16882d70db103fe13485f70b2a3aa2068c08106d210ac034c59f01fd01960458d3080bb13d41d984ce80630d74005c4d51a9d00068398ab9000207d40dd8ab6800300c45c980d10002026c02e8ac1155e04ec55f800b155629440328ab3041e15a42c78c9b1b5e124c84685f480bb002c5558b93073e0e7402e40658346002c5558b9314a203940688ab700ca000403c806d040633542b485710b6e15940b58ab514b201a455d416b80ca00c409d8abf095230ea068c031000202640b58ac280cb00c4133806500162aac00080791726294455780e501a233520b5c13b157e0e5c847413b80162aac5c9839507460e84561805d958e01745624031806241ca034c169038900c6034800b1556000403c806d1726294410181fb1562059c10785690ade16dc64d85a70326099c018816b156e071455a813b05f22abc09a859318fa044c01d862682772e4c528820303f62ac40b3800100f201b4034820f0ad2326c0c98267006216dc0b58ab7038a2ad40ca800b1556069c176819102762ab2107cb9314a2002c555800100f2427c66a41fb836e2ae20d3c00b1556000403c8b9314a200f401d805f156a2ab473e85b482d701a40058aab000201e45c98a51155e04d42da8ab904ce0c0c0b5803d007641ea0b5c00b15560004557813500f22e4c6688a5080d341cc0058aab1576050400080791726392452840319726294484d800b800201e45c98a51004a080c005809915862abc03485d102d600c42e18ca715722acc13a840715762afc09b8201069a3a7a0b5c00119c2002a080c46308a100c600581a70ac601a42e8800100162abc04c8ac300f22e4c528834d072a372c8098ac71582131455a81fb006204e465a40698016069c2b4800100162abc04c8ac300f22e4c528840708062afc562834d072a04e401a816b01be080455c8cb31575002e2b18ab702022acc0fa820f0ad2174464d8069042e16040ca800b067d085e5c9809b000101a61078569156e040455981f5172629441a68ac30b02100c0348ac4841f2adc0808ab3196a07d41d08ccf02d7000403c8b9314a2320c2c08fdb158504061018fdd20fe0372034c3a10ba2000403c8b9314a200941a18005199e17ba000c0010abe2afc208855f0ac500060348ab500022b0c10b855f157e13bc8388ab303ea2e4c5289097004a080c0808cab007e2b041d78db700ee2aec109820f0abe2afc01f9098820301a455a80011586157c55f84ef040604041a38db700ee2aec109820e820332bc5c98a51004a13bc84b821720e22acc0fa855f157e0ebc560803f0b06166c1da8ac51b9216fc0008ac3076e2b1c27b822d05f201d40348ab5040605ac55d82f51afa099c15482b703262ab400390a7020105ae2779071156607d484b8b9314a200942af8abf075e2b041da8ac51b9216fc0008ac3076e2b1c27b85fb155d01a60008ac3042e157c55f84ef20e22acc0fa8b9314a2425c0128203007a05ac7298dcd092616f42f68d03068e2b1c03a84f700d2072427682f9059a341c55d440d869e4202000c0010abe2afc2d684ef20e22acc0fa9097081a2b0401f8b9314a2009410b855f157e101c84d8c7a881b157c55f8daf09262b1c2e38abb0abe2afc10b84ef212e41c455981f503322aac20683a9172629444d984a716d635342e78b0a96d7080c06f80dd04e62ae22e3c55f157e0ea410b84ef20e22acc84b82031b6e2ad46d784931c4216b6203841188022aac0a18ac4842f104455584ef172629441019091158e16b45628397073a2b0c5608ca1042e2aba2d6c55f214510462af8abf082239c4562455f8abe16b45558403199e2b122d6d0a90abd160624b8001158d157e2779071156607d484b855f158e0e8c6ac455f8abe0004561455f867213bc8388ab3172629441018b6b19262b1c2e3907115662e4c52884ef03ea0e5484b834d0b5a124c5b58ac70672324c2af8abb043216047618d2f15553b0e0a18d17158916068388ab3007a0e545c98a51069a13bc0fa90970b01157e8388ab302d600f41ca8b9314a20d3427781f5212e00942af8b9314a20d342779071156607d47618193193615a48054ec382822aac1338ec2a0eb0ddc1ed4fdb869a4202730c1f91955324e55f8ab319262b1c5b590949b67354c8094c9383ea0ecc56083b9158a324c01f909d072242145288581199f04e45574ca781ca421a55ec079006516766d784c8850311fc248400185022adc55c859d035a2acc0db809714a22ac45578abd1d1a2afc2a081f5212e080c4d98ca7092612dc23f8ce91556039463e8cd50002333a674c0f101ba0ffc2048fda994f059c0fa90970406065464d856919aa) (ReplayFast.packedGroup 6 0x1aac1da87168f1f1fd441d4769878e24c2375cddb1dcd1a9e3b4815d0f1d0f463538eef0dd6237a030c08d07a1011603d8044800701840014101872e04020b1c08b02c516d604185b48f17155c6b1476580762b4a10bc291042d16061918ef8820b0fac08242e5869a0b9202fc21b0b01000e02f800283330224845406582720192080c139020104fe100819881a304fc06841638272058a0cbc141032d11e626b8c5c86370c6c23c84848d4f1d94353815d0f1542fe1e08c3e9e37396c1c746c98d923c6a743ce8703291c1619383250e0942f67d78472a177060485cc01f04c942de027812ea16b0324859c18104c942c60538d9aa15f08d48404d578206074403b45d38856390a052c0a50ba5061e0c3804b03dd10fe084843f087a147c6ab443f821210fa367c1810186099234ec69d0d9d428e85181e8a15b0c8c1fb50ab8302317a854cc611ce5429e00c8ff0a14b136c6284fd189b63f423fac7f5059a1ffa06ac28f05ce035413c47298ece05540ac872899f3052467c50a3803207aa850c1d309993f361f5845d1f99427e17482eb00ed1d6e3ad8159111542760568155161d426e5a980e515353c1e0a880769d9f093c16f8ecf1e0d426616f830a88ab11541b08438a12f0b7c1468f04a12b088c66250939a42104a848cf0b0f8d423e1508426a1030a847cc4c8981c23222667c481199d3e8616b8fa09107220c43189231122423c4858c6b85ae31ac22090811a15423e44882d70a5a105479c8912a10303e47485029846a40a47604fe98ab20c32441c8831246218c44882d70a5a32dc647c0f91fd21542441c923120a218c448890b0a5a092416b83e50a1a11d42a782ab09be070c26584d5210121462408db4909b13c427980768abf2134428884d0abe220a426cc8f058e2134432508d9e161f12796c4811e592afe55f8e3ea10f05342095085801e04ba673c23b19cd420e0488058a1033c241f8507f89661bf283dc3290de941e65dd80a71b4d41d648f88bd20e736fc3e44e178446385a838c4dd0d1541ae5578516a087137402b81eca04f107c37d501181260f6a31cc51d049e18e42654f2f839e3cbc0e24e11866a38441fd500b803600641404d17812208f20d3c1a7056e409a677c3b919dd069e26a835f034e13342408d169f6336047cb851b06be069c6e1843c9e1324147d889189d4f3a9c78484bf1d4140160ac86f883f7070c0fd4ff784363fd615083069fdb070c0f04fdd89ae15225f1c34b17c53f6e188832a99470c446514fd1831207ba40ec4d510393ede0b686949f3315641874eab9d56098a6b8c0c71d5635c27baca77153a118c54d4ab1888a2ac2794c4d709952ece1a58bb29dcf031c1fd4ec388520d8a755c51f07f5381e2298e068823015c2084ea98272058274fc0df084d39f6276851b1b0132b60e78d85057e14741278151195a35aa738c5210572074a44ac1a520c1222644a88890786223a44ac3bf078e2252735c543061d39864b5844512f12b860eb8ae095a700e401f8ad286070c0c15d81109ca70ca41ba43d1873213dc1e84e49803a007c2484e45838a0ecc6b5420388fe080a556c739115a23cc55689929c87324c7fb8e208b97073c2e54e3781c605da15ac149056a042a63dc085004a07e41d18c7a9c6b01ac03983de9c4705cc65846c385e21f8a355c3b50d5602cc3614e218106039c66a4e1b807a07cc6554e0181320f7a671c35719c6404a6edc51f030235c26e9c38b00360e1a101c17f040537461af800a9b9b12d44af4dcb864e37fa2e0c0d905263632115c5cd0b8208aa647c84d11251d360408c8e8d7b03ec65b46af8d5e1d343bf80ad1051171635e85a482cb022411485c502c91af664f8cfa875f0ebc38780b30d79323e1b48393191d02be6e59043015e02b44134dcb8e321ab405986c4867f0cfc39c4dc9810639b26dbc2c71a1535660ac8fd69aab02b471183f2969b090c7ba4b2196422e740708b4c9a9b206c05687729a8f2e7c5d08a77174a393418882e49a7f1cac37781590d5534ee4c08eab0f3d34c608a8fd69a43100c6a38d729a0f0b3428b4ce185ae31aa2fcc1330bf1333609a8ccc999f149c79443cd87320f321abc39b06ad05d604c8174996b0e548524caf8132386a653c07b00690f761d383dc992704548084acb80722b2a61dc14702212e4e1a48d3a96d70ec47f64b0b8a7634822cbc5971ce517e603e85f895e3327c65790831a7d01160ec8044958f0e9c83a4ac5829236da561cd5518452b0610f84e309f52afe10d8dd095770c9c55cc3f10a0e121255bc54117492ad613e8ecd05792ace07d842e95630f946e9842f155f029c7cc4aad82aa3f5a555c19f1dcd29661dd847294a3149471a49b3a00a16e461e49278166047247cce45152505de01c802500f631ea0bac3ad07bd00360b3802903ba00e42d781770aee15840068ced20d605d2082cff506c201dc22e8104904b007c00b8e009047133c264821309e920762ac8dd68f27138427c474f882e1efa36ccb911676039454246d783821b1e10a81a08d83052417a46a98a7a1522313c4771bb917ee16f824f1b0d0a0626982808b9f0fac6c045c788ea14046ed84ca8b8723e44818325124d16f611d830e8b6b0e5457845ad826a05822cfc0e51cd5166e26c8281003238022cac5571f6d164e085810f0296)))) (q (q (ReplayFast.packedGroup 6 0x434131851d1b2a220c7e782ef00b23b5c52d84df066e34f47e7810f032e164a087c73312aa25ac7ff879880b3004c05f829f034606dc0d6810d0376098c251851d047e36544418fcf05de016419b801b1a7a043c56d885b049501661a28407080236541778fcf092611842ce86c70046016426b903b039a061c02a8d4f00ee16546298131185e2a845d48b5708520e94072859680b33f3c02c8d3d1b6a092c0e18abb1039065e2fb829a80b33f3c17780590b2a01b45ef81d30b71043600981ad036e06ec0d180bf053e0a7420a825d0a52007c08682ef11063f3c2508a5b08e2396c7e7853704ba14a42408cf709ae148476b83eb09be18f2086c25d0a52128412e825f055214dc00f84930a52120474085211dae005c1f584df021a0e248188339150e1b5c31e8269032e21fc7a087ac8c7b165442c8fe30bef153c55d852d10d9164e39d85b10da90e2626a8f1a86731c041c4876f0eee22f20d1c013053e068c25b40c981921ab20d1c013053e02fc31e8013053e0a742138013036e06b405f829f053a068c0638d71049b006c09741a3849a17dc472801b03460c6444182ef090214dc667825d1f9e164c256833906a224cc383879f0eee23ca2c9c4df0976164c56d879f126613e2472ceab04ba333a126c24d199d1bde37b907b0df522e67f084031d21216e55d877c8b732f0c5f885b920ee420c603481d8556226a2dcc81d0b722fc242cc93513121f8485f88ea904b3bc41c6430994ee0c245cf481d97e22f0c0ed8af88eb71cdc270873a8deb0e2483a46cf80ea3ba2009c6cf00251b1e5958a55069e2ca235ec18305011a4625184b68c7b14a42ad8cf689eb01b403784f48b3b2a9c618834f186916562ca859d12a917de2ad8dd680270604009459d86460c9c49a4595864a0c9c49440139b8a004a2c2c93317c9157e26a838e88b3055c0aa88e481931cb40ac86f08027004c85580c8871322f443182d1124503268598389083603221c4c389030642e41404389803e0e24064852909aa396c00b838e87130e244418459017e220c05382ef1f9e23e438c90ad0e19116605f82ef080e03747e7903114b50e2620a80c886130d2c5d04189a00a1b92064c0c90d2205ec6f884d70a3e146428e824d0026165485c8189002e07b40f78237017e0bbc213830908b212cc2af83890b09157e62d8c4f08250e261c48daf1585116621383d708b22b0c2598e8d0b3911661eb82ef0abe23e437a86f715461bec1948c2c8613086c05f82ef080e037471a8309071213140d58ac30abe2ef46068bd1181e328c60a430981ba38d420381c308b22b0c18485f7187a1d6c6a345f7916e22cc45c86271169165606484d7017e3d6c6eb40c9830203222c2c55f11f2305a182c5f714ed0996038806b04790436086863c84bf3f8467e82bc841b1ca437640c9819242e41328011017e317c177825f0a3a146428f820d00da01ac03781d301ba0c1441283d708b20d1c2c2813b0d7916161eb82ef0b0911662598426860b36f421384b309e90836177820d104a0f5c18285950276109c259845900ea0d1c35eca5b182d16561eb82ef084e12cc22c8075068e1616561855f11f1116611e904a860b3f846958d72841b0c1406e8427041a01d411e8de0841b117c03b8413041a06741a3430580e201cc0e9823d1b7a0c140e042f783a6017214dc97312ba3ffc3d042998a32147c0a8908684e30d846a5424b84962632009c01304e102fe14c80bf037202fc138c01104c902fe05f82990d9d02fe05f855905320c3c0da80bf05323e6414c80bf04e208cc2ac881d05ee40c422c847284e30a6417680be84971e644b588a90d7a21ea0cec4a9038102fe05f829904963ef205fc0bf033a0a6c14c8c5f0b0a09c2184c86109fe218442d8858833b067405f829b836a0a6a0cec299017e097c28e851f18be12cc1848233047608d40e985330b0a01dc62a8dbd08ba424a064c0c904c902fe0ce8299216a06d413280bf084d06760ce8595030612da2cac2990b2a07020cec6c7053242cc00e85370532097c0e0851f033a12a4183842701da104c0a882f68d8f0a6485a45958d8e0c1a2c2c5850b29034604f80d0894312842024a5b94b6298c1a5834f1865296e6168aa1069a30aa52bc6d714b629ec0708a5695932b245a081d91691296e0718b05160d295e52b8a5a960f2c4c1a58b14960b039c0728b0506962c1a17bd01b18be0bda5f2c91f11f60f0c4894aa38dfe1bd41e186f88347147c0d14a6395460d24552470b894a0702383c70b0e560f04383485b8786216a530cbe515091b5e53086d71cc6298a385c3bf078e1c2a6d0c4d71d81305e37f86fd0e06138460b43098aae12cc1844c178db61b3481e870297cb2f541a68bd880bb0174265429b85362f8e2ab830e97c30cdc56145f78bee2e92543cbe1150d2a261d48e00950f2a2c543834915112f865f1834f069a2f825f1cbe317c91b5e1a7834b16bd0c2636b830895872b0c60b8e471535358e0b3800d20a134c61df8938982f305c1a48a948b0b01d42c245f7869e2e7a0c4cda1031242e22edc2fb0bee2ce218bc02b062e176a683cd071a62330264ac4df1e8103060608e6498bb0b5c1784ad382da399255fc3c31eb23e546ef84ff205607e409c8c949263055435347f581f20ac238bcabf08211aae18882e4876b) (q (ReplayFast.packedGroup 6 0x2b6a1dcc40b077211ca3e3c28d05d90b7e16f828d0f8e0c1a430cbfd1b662ffa408cb130f511f1e0d58f528dff3e8c39d418b88fe062a2e1c91f083e1bfc2e180bf10221f1c447821718be21823e3c41f0dfe02fc4088c5d1981170e20d8911083e1bfc45d815d05fe12d448b89210b86218416888bb017e204484889210b8621841688c568b870b142e1888f082e240c3e386ff00263e4440847c7849e0a5c6c345c3896a245c49082cd117602fc408841f0dfe105c48180b11ca20fdc3e390710b8531ce266828098bb02c462e4c5f9f02317620b890298af0b143c588ba987b370448e4c35815a055c6394c31852a3c12617cdbf185b36ac0ef4c2b924622f41668890982f073c68f4c159ff21fe2066c09d019924c6015803f073632aa471c1f51cbd217e04481dd19da0554114485b8a8a0e3a3b3c90f02ba22da31cc0df0ece18e40ab88e08d4f1a9c0ab893111c511be54c8a9d085629b2027c04f10b510fe6c2851d038905ee284817b0b8d013e26a835f10be3e5c21f85130a3611bc0274b3782e62cda603c1731a4d2cde00987ee8bff38040f7407f80fe386a1c9c39306ce17fa47ec01f16051af648d86bd11f92c5e0368d2294ff2c5c53f80e3166d2fc645e876f0e0242744094be5874a0e8c6124bdf83ea003472f4bc39cd227725a0d0450d6d12b667584ac95a32f541d08bda8b730ed435784e10ac5117e1d8845e8b57419c39c42039d62006c10144558b72109a1f9c0551d610f6648e87e3131e42fc49b429f8a4a115420d853b0962105420e80af01961ddc14f824f16823b3a14fc3d90b560a7a1ecc76f0f3a1e7c3d086c30ee50a7e14f900b00010a7e1ec83f307ca0a7c3ee43f395a2010c1f9870c95a30fcc35b47778a4a136462844558ab22b4484c84550eed2ef62ac854d0a9e110416284731fea0eec6ea4bb3863205b41404bad88fe01725d4c35f1d1d2e7e6c9828896af0ccc1404b4188fe3832595c91b088a2422594c355099d2c564ab80b30f392c4e3e880b30e892c261aa8ec4904b20941eb4b0789be3742582c17d0dc52be63a280ad0d6d03ee07d883095e33da440944a186ba12848504217849e0b7c10b4ae3818a3ff41fd4adb909a3e9222ac55908a90f4e26a835d07a6374a22acf9915a211546734ad185ce0c2a553c24f1acd16162c289811a62247a551c3c70f2511561f584549543067c78742db85b608f22cac0510b2909ee100827a951f13547984a7b803e3e72336c01f1b4d013e26a838b099234a4027866c94c7172c0da84a690b7217c28d885a94af015c26a8ff11d8129567058486926713541ae83ad070d23e60628f9c827b022c09e48e581763e7242fc35f1f85216e1af84ed1f2e041c21f8cee90b32d6c68e481d85420c3a405d06b198114de29b84130a3606b476b47778222380a3b4c055094d1d6e11f816d0e51069e1af81c51e5e146c0d344f3839e38a427986c88e53359c7898e808e27423442f47099eca3682383c47709c2126a382c7090e260c8c37d46f78e0a1bda375c2690dd51bd60458c568c730be439442b3856618e20d3c1a71f610ebe08983ae8dd708045784069826601a20f3c09103cd1b8e02884a68307073c26681831b361b8c28e8ef31b091b8e0e28e4506c51b1e2938fc48d8713846f346bd86520c94483456783f2159a31ecde7194a17de26f90068b730cd414045ab8a763484703459d80ea31e22cbc24f0b811656062812e8b27134c2928c50862f0e8418b451987823d8c405416583ee0bec0b244cd8036129a250c3ad1ba511661aa845888e303c4209445989be0a221ecc92900861f421c4c1430b2d0ce60e183551a290aae4bc879902b223aa14fc043125d0a7604c83d88537006c1fd42879f5e0e2a131c3c10ed1097e3ad873884bb1654784424b8dc626320d1c7d11252010c3be4197961238aa0c3c3630999060e00b84a683031c1c551401383020a1c0094167831e04ee23b849a821b1164086815d0f21043637884590ed5016645e89231bf2218a011cbad069e2eca009c023030602fc009829f0d7a06ec0b382ef021a23cc43f89931f9e22b4124813b0fca01640bdc1c31f9504ee09d801b15c504ee1248fca821b02fc0b3801303760a7c7e7810d116223d444082491b7e1f9c02c81c30555043605f8013053e059c01184b10d7a06ec14e810d1f9e04ec0bd80511fa105ee6df86c2827704347e7813b00363f4209dcdbf0fc604ec3a2416780461af40c1801f1b2904ee72e86d50f5a0554737410d91e2215c62e88868187010c0f0402380260a7c01184b680b3135c8364023802606fc011805901860932011c0bf00260a7c011817b021a365444182ef00b20754375849304a606ec0d684111f9e16545e18bdf180e371c0b381f51d0d043e04c8d371ee208f2011c10d090201643758013053a0a7c05f81bb036e06b41318519021e008c27883a90959008e01180532021043e6ca82ef0dea043c52d813b02523f8452b410f9b2a0bbc37a84a30046014c2038fcf0b2a16743638c2d15422d5c08780e30e71043e27b8c07069e2a3a086c0c300b3016420a81a280b302fc009829f036e04346ca888305de06b40dd81a3053a14a47e7826300b2396c26a84d7066e16548188cc316522f7c5508c071786350c57c8ad10b55016605f8013053e0a740d181b7035a) (ReplayFast.packedGroup 6 0x15945ed8099179607e404b8a85004a024c5728039172201e42b481530bde04cc5b945658b7e02645e581f909be025c542802501262b9401c8b9100f20e9409c8e190baa15b41148df319a2025c1a0c4070db108a65428ca70db2101c1a08bd482a715ac2bb85690b7e2f4c04c8bcb03f2025c542802501262b9401c8b9100f2054c0cc85ef17a204d459d822906d62f5c21a8d831876044c022839f856e2f22114c049008e07640898dc31791054e03c8099012e024c5728b910b7e2f4c0a9856b0aee0e8c1cf8bd517ae384c1b28e67003a2c6a0a9c5710aca15ac2bb856d179607e45428025176a173467681dd06d6044c08b822917ae2dcc0a98e191b060e945ed45bf972216fc350c139026a2f6c2018b3a8b7f1a4c5ea83a301322f2c0fc8097150a00940498ae500722e4403c85830bde15dc2df8cd110be00845da469381322f2c0fc8097150a024c5728039172201e4200840717b61b641d2813919a118e638881590d4117de16b903d09be2c3473e45d98966252a1d8c12d03863b821c6c107039e0ec219ec4d700a207ba169c05306660e32152c6a71a7d083631c820c848f3aec423405d854a01741238b1505a61e742e3895685a7091c02e8957130a004c4218b1507ee0c9c48e42ad882a156a02ec99100ba0b4c47882470f3a0ab4455841512fa05646338df9058a0cf2234c54b08d1175e7f390a285a7091c3ce87e305a6255c0098843162a3c344c285c787ee2ecc75942d380ba23c43f182d30446263a169c01310861f8c02e88f1048e1e7416989851f7e3c42169c18505a624dc00988430fc6017447882470f3a03047328737014e11560aa83d98472048a169c05d11e20d941ec4247855a22ac169805d11e2263c3f18223048e261400988431f7e37bc17e844b83860b1478b43b1995a3a82169c2ad160a22aa123c98f055a22ac24787e300ba23c4292824712fa156c67b8f6d126d091e152898f055a22ac1d882c500ba23c44c882d110fa093c15d82bd01f20b5416985c712de115421784330a96112c1238985091e3d043f1445587ca1152189c4d30a91091e02e88f10386094c15688ab0d2618ac0e787e31f7e37bc12a82210a1209141238c99062612222e3c2c5055a22ac02e88f11c9e21f416889908763263c02e88f10bae17644c282fd043636fc3f183b100ba23c46df84d70fc50ec615688ab13220ec40e78e810b8e3ed22ecc05d11e20ab4455898f1b7e123c3f145d780ba23c44c78dbf0fc6171617e821b1b4e3ae420844979dc6369a156c991054a017447882cd10160ab219ecaa710f90ab63ce805d1a0e23c2142c3271c65017615682851156017426b81cf20063cbc1d982f798aa428a02ec28511560ab4170805d130a136c0e78bac80bb0a1445582e1055a135c0e782f71e9a0172142c2ad050a21f419e896f0026210c24b873713223e844be86c71f02255a24bc991067a25bc156828510fa3e84857897c867b0cf44ab8991050a31ac43e433d854a264424b828510fa0cf45578cb6867b0a1443e8249067a0ab224bc3ed050a21f412482ad162a264419ec259067a34ca173c2d71e710ab624b82ad0f3a0a1443e80131086373c1734497854a0ab458a8285177621f21d8c4151d250cc62228ec50bee1532156c7e30026210c142887d0662263c0098843055a24dc142887d09a611fc6d1816d05020c6431e891c855b004c3f182ad10850cc67858984855b0a1443e88e50e6e3e045dd8f0b12ae029c6c88984850b0ab416f88ab07620a1405e884319623efc1018984855b0b7c45583b1050a02f44218243046a31a480e80f9058a0ab2142c2a5050a0b7c66088aa850b264448e849712fa0a144b7844508ca0f1c4c74285892e25f405382852082255c6cd8319066224dc2e280411fa624722e2c0a7025e0ec2198c0a7050a41044ab83311b35125e05382852082115620a89568763004c42182df1156090c3ce8257162a02b4173433d83860bde0b6823519fd0b9e20c8736854b004c42142699dc604a20d4c52f0a5622020a7c759016621b209ecec7102903561d58f06804706f42008023054208ec06a8ac30806007c07b4023854208ec01180d59a360bb462d40238046035415081bd14ed008e06a82a1004606f42008a9680470354150823b027a008c0de8a9f092e06ac542402384760a84011813d01aa037c08982f9067a175c2ec85a7190e053c6428135037a100c52f414f953630a40d481b317b238745e0413d9b4a21340a58e028047035401182a11a690356201802d054202ec07b40238542037c1d88ce7026205440a5814f05da0a94095801b07ba04f40d580d500461004173826916a62cec5a880870402417a134c26917aa2e442da8bd884d309a44314023805a10040118a870dae372452d413d837a0be408982a10762339c09881510296053c176812b07ba06ac06f813d05ee297c22a8a6714de29ac64286eb0b4911562e28c8514f21b2c53a42f795162a9453286cb14e104f615083b119ce053c17c815102960bb409583dd0356037c54d8113036a2a0c5408a5d14d204f45394203840612d414f82f7030a115217bc4d308fe0b7c0cd84b105ed0d0668c8341183e125c5e942e7981e30343558c12853f1f1c173841b117608ec673888f096e004c45d828d046a0a7a45dc28d1f31223e29d8481033e))) (q (ReplayFast.packedGroup 6 0x33641c9406f80fe023c20e841500dd023e047801715c9023e04885be80f701ec0328ca7011e15bc5ed85a71d510246048807d1721024603f80951676004418c811308c201940228a851a5a2f645c880910b59025618c807f02261184032804508062f6c0088a851a5a2f645c8813902c202462d285a30ada15dc65380471be60d941d483da811f022c0328ca70ad615bc2bb85a7008e36ec2fc8365011d01fe5c8801100fe019404f8091017e033c20f8094819f062434f4091813e0254048841f0195027e0088a85003e2f4c0328113013e2f6400b8d2d15c9027e0228011150a020c04f8b73019e03b42b485dd18b60f5c1ef83dd17b60ea45eb8bd506ca3fea076c011150a019403f8034819f04ac04fc01f17a60044542811300ca0494572809f008e15e42b6807f194d027e022836506d63dfc58b8ca117ad0256048842701e62a145c8808301da2cec053806500fe00d42b4858f199a004c04a407f803e2f4c022807f1be631345ec40959776204a048c09117b2027c20b84190129027e20c809117b20fe45e9807f07da019437c8011150a40042b4856b0b1e16a47ed832b17aa00242008703080e2f6c22480cf167501fe1a7807e812b0fe45e9806506da2b940078a85069e1c02048c3d706ca0fb41fc8bd300222a140228b91012231346f940918106019401a85690ad6163c2d48fdb06562f5400484070bea2cea032cb9100ca2a140488b3b01c20402048c065150a02445ec801517a6101c0dc81bd17aa003c5da8bcb15ca07745c9409180ca2a1402281b90022003c0de8bb516362b945e5803900fa046c64e8ced17a215d4203840319e62f545ed8ad117ba00ac09c8e7880ff00445424065805a1b64203806480df004c0654065805a054c5688bd501ce2c6c041801f17a637cc6a98d1880c3101c59d404580c201945ea807f15ca01bc048804517a501a62ea8cb4808b01145ec836d012a2f2c1e7806917ba0f342f18577026501a6015804517b20e541b6809f17a20f3c03c80691d2e11841e58c591969027e5c88095179600e40cc8575026501a60228bd906da0f3c214806916e610d46718bd680d301145ec836d172201a404f810180222c6a048c01500df01840328bd517222a14022806f17b1023e5b9903517ad01fe0228bd900c201945ea808f150a2e44037c4030b6a2cea032c40100c301840228bd917b6018e2318b9080c32f6c0318bd500c22b945c88039005601145ec8397079e01e409c806f00ca32ac2f0809107962a141b684f480df01fc0228bd9072e0f3c0378a85012a2f2c0f98bc9020217942ea86a682030f3c0228bd900f20f2c1b4869280df04e40228bd9072e0f3c03c806f012217942f583cb06ca0da45eb844d06c502461e7804517b217542b68ca701ce2c6c65a85be80ff01145ec8397079e01e403f8bd7062a0da41ac83ca80ff2f7403f8bcb012a2e4401583cf008a2f6404882290bfa17942f0815f0bd213a40804229972204e40228bd9072e0f3c03c806f09c613940af85e50bd60f2c22783651d85057e1e785d520f902465428b91027200e40228bd9072e0f3c03c8065195615a42ea8ca701ce2c6c00f822880ff00e4015804517b20f3c0fc84f70dea2e42030c06317aa2f6c0308bd7011e2a140228bd917b60f3c19d83971a0901865c8813901222f2c015804517b20e5c1e7807900fe01845ee84c51792386c18885d502bd0c46188833b80362f4a0afc3cf008a2f641cb833a80ff2e44015804517b20e5c1e785e50bc2175403f8e9d00c9018e5ed815f09d62f5c0318ae500ff024403f406397b6057c2758bd700c62a1404a807f979607e40f9807f17b9018e2758bd700c601145ec8397079e01e41a085690ae617a42f38c8a868300b41e7834089d701145ec8397079e15942f2856d09d62f2c048809515ca2a141a0c341194d15961e7804517b201e41e5836915ca02445e584eb83f215920afc4eb15ca023c0488bcb02be2a141e78079068217942b6803482bf0f3c0228bd900c2057c5ee44eb808a2f645ed8397079e01e401c84071676009c0a184ea8acb3a345ee44eb8bde162c2f0842907960d941b48c5317ad0f3e2b28e8d0aca01145ec807900de2f742b88bdb079e2f4c1a38493080e2cec0a1801509d62f2c0488ae517221b6423186a1003e2c6a350c11b192e39d2275c4eb0bdb006c57244eb808a2f645ee84f703f22f6c1cc8079007238542f684ea879f15c45ed804517b20e6403c834f150a02540478bcb15ca2e4427b836d0266118c1e74571880215960228bd914c22f541a484f5802a2f4a099c5cd03722ed203fc4c517910116049809715ca2a142b88d250ae204cc5ee8097150a2e440498ae501322f2c1dd807900fe1a840228b1b1d1a15920afc4a309e901fe5c8813317ba1a84746807e808b15bc2d3856b0aee15a4012811b1aa205840af8045043a2f24262846509722f5a03fcbd50ad2163c2b8813317ba025c542802501262b9404c8bcb00fe0e6c5688bd708da100c59d8cfb1c822dca03fc5690ba215b403f8bc90d4f404c349c4c517ad15c604b8a8517221b640738b1b080e100c5ea8ad10ae22af42b485d11a3216fe00f8bd28ae3025c5428b910db2039c58d84070acb007c6f94133812e2a1403c85bf0aca2f6c3498df3026600d40a9c4030db104ce3498bd50746) (q (ReplayFast.packedGroup 6 0x2be43d444f1878e3bb2277c029206513ae1bf83d689c737dc2a744958026211a238c6390dcd113e23f85d71759113609c83a502d5112622486df0dc2105c1d88abb0db9112625a86e0879b135c1a042a780260a9a1d8c5c30e0212d429183cd0aae3f7435980bf01e60ec41ab4435a0ae0f5625a8356879b1b941e687030966397437e43cd879a1acc00980f306b20ec60b983b0879b1b3437280130e060f3436d82cd09ae03cc1e7c2fd1962086c0b6901f03d10f365538b05058a1a7c633841b0df10f2e222855287631a5483f436d85a23c7417f822706d90eae05f80f2873f038c646428f851e17ea018c4f100610e56238842687272ab43cf426d892a09b21bec1c3187105ee166817a86b30d641be8356871322f411187c886fb0df425a84b105be061463985c3124622f43e48c3d1e810df625a837d082a224449189050486170c129825715e212c402e8c3d0a56367c5de88bc86fb080c2ad85c3117a30ac528907286d7341c45e435986ae12d4431435786ae22dc05f880d06b2217448c8217111a090c12b8357116e02fc406891906d623fc058902686d7105c48c43599232105c1ab88b7017e203447f8919083e3e0437d435786d6243c1ac8919123621741ab801306fa1db471384411aea2caa1bec80d02262eec20b8e9486b30dac1ac4357911a0d5c1be4359921e0be448d837d049e0d641c4876702b21bec3b68e4f057a242407c8dd9083223fa1c4c5c306b2093c7378d670f850df6446891b059a0be417f8767204e24621acc2c51236170c178835912290db61208ed91c4e368c63283a5027238f21b5c41b12310d5e2e1891b06ae42543e14359896624621abc78d12310cee14f8882865720e419584ef06750d06702832508ea18f219dc839067612cc41a433b90761ffc41b8e5d05e21fb419582c5154e1e3a195c33b0ffe20dc19588350f4e3d0c41d433b906e0cac41a88392046205c28c879310750cae259883886230a340cf84d7205108a60b98f4a83e7229c25a81f283ff1c5c6d38319014e36720f9c8a71146222c25988a5082e372c01a4189866e3f220afc6b70f5202c43e8415387820c946fe4133a0de095203fc07f0f5904560568790820335dc1aa8e9101f20fa46c0870d1f2a17c465f831907f6145c6b080a703fa01f42be825a81e71b1420b86b9020203cc35f4101896a1b12079cabb0d7503b60768a7d01122a42076c08501062e6a067c0131025027e0a787ee812b1c3481786ac81231ec43f382cd0f75023e5dd887a80ff2cdc43d407b80aa07ba037c84d1c5101a60bf8c7280cb1494852406387aa31d202dc0f91e91011602b83b1208500d64a78045119212cc25a8035129101164a785d9129e004c40f82f9129a011402d406183f6077a02dc4b5129101164648f8502da05cc3e7804510d2016c44c824f0e51016e6cf8950808b3e140b9816d048214bc5dd804511320b1c68582fd05fe09bc1138115191101163e787291d02147410d8f451ad500d64a58951129a01143e78035129d01160099057103d00d64a584e10a563b443c5402b972200ac0348ae5067600ac0348ae501222f64231806117ae019403f81328057027c5e9809100c22f5c0378b1b006a2b941b58e670af215dc64f802b00c62f5201ac09f006a2f54022800f1be500d601a806117ae02441ce8139007e101c0318b3b18c2009c2c380830265011601a8091027201845eb808f209e24c2015c03500c22f5c048839d027200fc015808f0b0500d602d809f00c22f5c032809516760114542840717aa37cc01a4045812a2cec03d804503ee07e45e88cf317b902560308bd700de2c6c73a8095150a03b4079409598c215bc04a409f80de2c6c04f8b3b1cea31842b780151c422a1204fc06117ae02441ce8139007e019400a8a85010604045b98147013e10a461d8cd1008a07c403b83ad17ba08140ff839f17a1027e2038bd5002a2a14041806f1636033c0308bd71c4215a42b785dd0b4e0d5c04f836507ad0406542806f163601845eb85d30121033e0378b1b023617b2048cbdb08020244067806914c203ce0078ae4819f2f6c02283ab1cf502460488bda80d301bc58d811b00d102462008bd500c22f5c0378b1b0806404c0808b3a80c301845728b9100de2c6c08d8069074e0244067406181e60dec0304133801e2a12080cc631ce903ce067806197b201845e98065001e2a14800856900c22f4c2e8858f196a2f54200806317b5018600d806115c9023e0418089150a01ee0de8bca806b339401a406997b20204032807b150a01a45eb8db91b7501a6030806880f70054034cbd917a601946968a8500d201ec5ea40699a2201a42bc407b88022f6c03185910aee344427a406380de2c6c0328407011d0186030806317b20ddc067406380c60054542406380c62f540798b3b08062f6c5c8806f1636046c231807a81e716d45c8406387760054530406188022f6c022806118a610a40318ac717b1018e0378b1b00ca0e5c2038b3b00c60e22030c36506fa2b94030806f163601940a18e730b2215dc7338b9081db01bc58d8e750b2215dc733836b09e902460378b1b008a0dec0488ae50af601f408d85a7013e0f7a067c3a7008a0f6a04fc06508c211b40b0813917b502560378e21163502460378b1b06ca0dec7338ae4811f405459d407fa002) (ReplayFast.packedGroup 6 0x3f945ff4207852a2e120f6c03b007e081c5c2829703da2db2103c03f007a081c772829517d5081e01f8c11052e2eac0f6c15d08910416001806b007e00e401e82ef020a07b430f865b0c8e0b445f98afb0caa088c60482071a2d07b6082803b046e15f4082c03b0ca207b4335400380760bcc00181050ca207b665b8648820b041422082f300060abc713864680070bcc035801306c6000c30f81ed1fad0d8e32886750c6d000e2c182f300d6000c0828e41088200ec157865504463dac30182971fca2dea179c06b0cd618cc01c803d05b335bc34c42379b6e193a001c1051c8200ec01e80030cd6196c16c82ef0c9e0b1c5bc4003820a390401d803d000608dc328803b007a0bbc32482d716f1000e0828e41007600f400182d905de191c1688b788007110401d803d1faa0b34295852d16f20bbc0a882f3042a2ddc5b7827500062cba082c583007a12fc08284cd00722bac5cb83630cd607340ae8bf70c1610dc1774363807a12fc0828b9706c619440ae8603086e0bbc32382d117ed10de14b8bee86c700f408284bf099a00e45758125163a0d8c20b865f086e0bbc32482d717ed10de145841f0c6e02c43024363820a0abe7ea852b0b1507b6314862102ba107c3004105820a162a0e6c1250399041625f84cd007a0abc08281ed0b22160c27183dd052a05220f6c4cd020a049425f81ed05de0d8a0f6c523007a0a2c312854907ba160c29f81498de62fb2082c4cd097e0abc2498039007a041457482ef029207b421b8ae7196636bc6c741058b220414271459185a20b5c32844e38c920b343234105807200f408242af807200f415785910b462ba408284e28b4700e401e810505dd0abe32d803b007a04940e682ae8b23196c3358039007a2bb467c8ae9058e041432741cd8cd6196c163864f051607321b1c03d172a0f741b18bf489c7152c335865b058e193a266c4cd097f12fc29186a8899b1334291801309c5162e259862a899b00ec01e853f16ed0b6601e803b046f0a545bb4105852a2b9a035c2d9020a2c14028806b0eca08dc01f8039160204447bf8adf15fe0d8e231858285b30b64035805109ba0e2c6a280210bfd0b660828b0500a201ac3b28073022101ae11b8b05020a01ac03a807307660bcc16c835d099901ae11b8b05020a0144035836308bf05f48214363899a2b2a035cb05020a13140358d7d02220b6611b810500a200ec01f803915aa2b5c567854b0537105c2c5406b85b2135c0358051025e007c14d42d9820a0d8a11bc051046e052c0954237820a2c14028845f02221d920f6c039007a0a5c57341cd8cea1912082c4d700a208dc08281cd03d908de11b82d883db3fc40f6458b8d02356c33c45879aca19722c1c6890cc600ec01e8d9903e515f601d803d1b31133661d8c530a66104c1b18073086d0d660098314861312d43464305860a106c18443158c4a3b72184c359060a15d4184861b060a156401d80391ada375c3214309860a00ec01e8309099a004c3218fc50a220c542bdce450af3135c0e788588aeb105433b44cd8c620c142c9868f00260a7c3218f0b0c990c261828fe9046a18c41828fe9043600e401e81e0860b133418483050ae719fc01d803f08621a6a271c6250a9113361848687074f19ec20b8d7f00690c261828308871f18946b4435980261892184c3090c361a1c1ac804f0ce6359434b43598026190c33a865886130c2419ec0130c850c2601d8039067a18c46b6867702420c24858433d8d0e00fc01c86971ac219cc01d803d034e0c5665f865886130c6401f8039007a3a943478f01065e19ca182c0130c4a1a2a16cd0a70679098626a8053071d034e293842681a3138427140978c763d1a040c359102501260f7830900910166799832a809301242ca841508320322024c04903de016420a83d7003e0044182404983de165420a8419054e03241308ad9012e2e840688ba3062a0e6c0ea83d7174a02041b48f9f009103460f78595082a034420c80c9054e098404b83e707f60d8c625801500ea01cc60b8e4d1105034620a841901920a9c45c8d9b217600545818bf10e5a3bdc3864097882a07bc0ea84070802025c6298daf199e366c85d8021099a094204bcb35174e050c587809d15b200e45d1839d01a2343c03c80991f82025c5cc8b9d160607dc64840d197462cd45d38143161e02740138ad901a22e94040874d06d207c40248579193e39cc06982d90d822c8216cc2d9059e231a068c31f161e2e945d38ad916ce03445d14261802e07bc130830988320a9a130c4150b2a07bc20c800f00360324184888304c22fc2184c3050612024c687429b80ae209471f4197832e29fa07dc0fb0fed09c643d897912d626347d088a8846338fc6a28411074e3802116cb11089107be20b81ef003a005c20a84d70a4e08b42a441ef89ae10540f784171b3635a4790801b045b36842ad41ef83de135c116851d07ce11446298e8d099107be0be83e7053636841f383fb002a004c20a841908a208b41278595082e07bc2b9851d09ae032411884c909be15d2118d025189239641398e4c83df105c20a84d71f9a366c6b482711e42006c0f782310ab515d62c284f9072515ce48583b1102622444898c350edd08b670784170459043665880f2819304340644571815e095a2b2cfd91b1914664e6854889eb))))) (q (q (q (ReplayFast.packedGroup 6 0x116427c40a980d61ccc26980430de21494628872d03221ab4035873301521c3439c806902021adc04a816d06e20ce40f14191815216ac396873900d61ccc386801301e604040b6825b014e389437f84648203134c23f8281063218f41d840a980861bc403587330eee1cb400980a90b360c64197804f0e3202bc1fb40a98e721cec03587330dfe38c408f406b8e76000c39c801301e6181c03586ad0202069c12d8191015215342a7814507620c6c27c848709f60f241de847b03ee32620d3c01309062d040b680430de208d474084490202069c81e83110da9040603586ad02021c3426a8483002603cc26f825f1ba2120439184cb0386081c5a081cf1daa1122103c01301e6096c05380af1e76122a035c1010e1a135424180430de2004c07981a70902295c35b8b4104b6029c0c8806b09be132c0e18fad03c50646009850501e501ae080870d00861bc40098a570d6e0644079854d0882360437f872d053e01aa0d3c0030e72004c07980430c0e017412f82f108ee14ac3c9849b1c62415c13d84fa83230f8c080870d11f21c6478c870082a713546e884c916121c8a086c4d506be0642080c10d09ae1adc39c81010d5a054c3804101834e004c079810d09ae120c5a0854506ca1cb42d581010e320ca40e6cf4f091104060898739002603cc23284410dfe3a9c0808448834f004c079810d09ae120c5a080430de20a7c6d186d4825b073c240806f0af63f1a086c73906820ec2035cf0b0da9010e08684b700861c3439c806b0dc201a435b90bf0761043610380430e72004c07984830e1a3e141d883cd168101ae00980f300d632c45a084d7079e0b3439d406b80861c3423f84d3021a05b414083190e7218f438040438086112439c806b0e750436009810c80d7004c079806b092e04b2035c01300d603ca021c0430e71018634a805c8087018426a80430e46069c38c81cd046e117c35b42379b7e0b1415f82bb01f214745948d5a839b004c0e181cf0d6e088c0ef816d16ae2d020d3c4d51ad20be42ad852700c2135472d8f3080c3004c07986ad034e1c6439c81cd00ba018439982290d2a1adc0b680390e51018639c81a70e3211fc0c58d890d6e05b411180611e8107360e6820789621cca0e6c7390026069c38c80430d5a03cc11486b7039e00e477a41a78d5a004c07981a70e663c3435b8eb70eb63aca0d3c01301e602cc2e3404380861cea0a4ceb70a163af2021c01301e605243998739039a1ab411486b700861b840d3870d1df61c641f48fa702da060a0e6c2f900861b840838149002603cc1c68b410ce204a20a4c2f90a4a05242ad831282930524021857f0dc1052602186e100d21ce435b801301e61ab40a484150e3202bc2e3414985f20324737412da12a1ada08fc4b100b9010e00980f3008601ae68386ac80870b34009880b01e500fe40d875100861ea201ec385188500ee26a835d1266132201cc51f047e095c0538450800b073c22740038026000c035803a8007000c01f8039000a357c31440058836001201cc11f000a00e401e8d971d4a0c2208fc0131b2e18fa082cf0d06ad000e18280030c2200fc3068d970c3100ee0018305007600e430886371ada197a035c417000900fe01f806b000a0e9c3c68004807f01ac001803b007e041430e84310c2904160358005007600fc14d8d5f00d60c1401d803f08621982035c06b020a047c0358005060a19ac09685551abe1a22096c06b060a19ac08f8253007604b43448159071e249c33c412d84a60c54002411f80d6000c30e410580261912035c00300d6069c1f58ba880d701ac18286670b0e0412035c1051abe0414001803f007201ac0d386131ac21862082c4d7000a148c18281051db6198a082c4d7000a000c08281a700d23b7433786830c2e00ec01f803906e6048418c8329014e366c01a410589ae0014001857d0c1e07cc2aa8dd70c6a00ec01c8d6d0842194a035c003060a00ec01e860f1b321842002c3050cd2000c30d803b0072047c6af81550d0e182421186771ada0cf2001c00300d618c4182800480d70414182838d000601ac33f41058006041432c406b80d6000c01d803f1ab615d2082c003002619d4321406b80060cf4001868700d618c400186750cb20c141c6857280d70c1400180058cd200e401e8d6f0d2d000e18283590006073408280050c961a04259862b1cba19f2002c10500d600e401e80050c5235bc3424005807200f433282d90c65000e2918003049e04b40a484c7000a0adc14a8564825b05240018005056e08dc0e8810500d600fc16d829518222e8c17d8bfe800b00ec01f8207046e04b40e6800f00a6314c6248295000a00ec5368b8305ca2e1a11bc003039a08dc14a803b007e00e45c28af50206405a11bc0030292093c291803b0072131c00b8295159a0adc2b24149800601ac0e68013052a093c01f8039007a2fac5738b6b17de08dc5db80530036312414081490d0618a40b9832a846f00f401c801915cd07b60588034839b049400141058006198c0828661009e19746b28666820b04143314125820e380a082c03b007e10c43354003820a0a540e68105000600ec01f803915ea2e14092828b06c50736082800303da0a5401d803f007200f457a8b8517d63b9460882cd039907b6082800300d600fc01e81f303da0a545f58ba305f6) (q (ReplayFast.packedGroup 6 0x234210ecde30069081e288852520c1000e001836c83fb000c2b341f180062afa0ecc003062d075e0018c7a83a7000c7914199800606620b5c00302d507260018cd0834f000c80c4195800638f20c8c0031ced05e60018e5682ef000c70a416f800616220a9c00318f9051e0018c7e82370f5c19b858504ba306a07ecb0301ee010a066c8bf0ee202b412b8cc1047e1ca444940b99ec6206205bceff020102d6270903700b902ae20f83aa81531edc7be87d4814312d438e409d896a25a204dc4b3105901f675b894480cf24344b9841f12e61c9420b84b512da004c4198285128d017e6f6805f03b62ee2004c39d0742002420384c500ce2874513807d03ae0064501406787420e74004840700ce026c13984c11fb1026e1d0839d0012101c03380f11966037404a84bb1cb638d204ac543061a340203ec9bf143a07645134067898a2ff45f48af303ae00645df40099a26101c6058009080e302c0ea806717f207640eb8afd00322f12033c40907fe03c465984071492130c10981d31ce23a645c48bb119ae2cb470180ca8013101c524841500122fe42618e3519d100260ec81d715fa2f1400d801d1c95001e073807d023604e46648e210ad615bc2bb858d0b4e399c0b0800900ce0e742c0820703b6001a033c0030136064409c811b00fa38842b785a702c2118c230856b0aee399c1b28cc9005e15a40bb821d05fa03f466984ef03e206ec06640079c4215ac2bb8139023601f42b785a702c2399c664802f0012026c0c8846308c20d942c685691936163c2e480250722019c1d08447073a110c73a85811c8602dc05c8cbf000e028c11b82fd05ba099c050809d032a124c665809508ea02a414e814716fd02a666e8b8c8143009408d8cc9027200bc71085690ad616342bb8e6700fa15bc2d3816108c600241ce8581017208dc1c8809b032211841b280a9053a301204ec0cd053a2e3466e8b648013000c0c88139023601f4710856f0b4e05842b585771cce15842c6856919363324017856d015602d405c8009000e027405180a11e2a05e40a982fd043a33441d0844702de09bc135852f032905be64d819302dd054e09c802f193616dc0128d4103be42241d0844702a60b1c640816f82de127c280849c82df11f4298850c82a707f40e440ab8272046c03e8e210ade169c0b0846302a6026c0c8856b0aee399c2c685a90ad21724664802f0ada009411b82fd01fa334c0d380ab03b607f48448cb11b46111c16e40ab9bde077c0b780aa834f118c1b784b90402033459e80f1076103365bf8b4b034e2f3a055c0cd001202ac19640cd8006033405b4237800601f408d81dd043a081c12a84b9015609141b780cd863a157204dc0030272046c03e8e210ade169c0b084630ad615dc73383650b1a15a42c78cc9005e00940168041019a086c0ee81d91d36087466884b907220e842218e751c86081c2c0815308c20f5c04d8237080e2d645648ac5166508de6198b5f17f632ec5c54207816e02e40508254819b04e408d807d1c4215bc2d3816108c611842b585771cce0d9406681f187ae02a2066c11b027200bc17e81bb01fa04e408d807d1c4215bc2d3816108c611842b585771cce0d942b4858f005e15b40f880cd07420e7473a8207046e2cc2103c25f028e130467840cd8006163c012817709de42241678bc716ea03340d38b3e81fb000c09c811b00fa38842b785a702c215a42cc802f01fa324c164844319a107c600184c31c4204e403e8569004a07c410084ef1cda12e41d08207028e08de2038b7c828f051c6748407144d081e2628b4683e304e408d8e210ad2163c66481d5005e08dc1d08e7503e2081c1338c41080e2ce211bc139023601f4710856f0b4e058423184610ad615dc73383650ad2163c66481d5005e029c0bb82cf019a08f4261823706ca069c12fc3d7169108f6020812716622dc413b80f10d39081e10384071661081e2618207046f176c506822d828e33a2103c4c30c5a12ac15c827713b610120f8cbcd168a2df40d3c27719b90646001813902363884017856d004a0e9422681a702ed054e0548139023633240178153043a06440d3c20505f9064610e807d0322301417e82cf03fa0e7c5f38b43098a101c430419183e20be40ea80990479054e00180a90272046c03e8e210ade169c0b08569005e332401280a719a212e41d283a10886390c0168191080e308417c8152832303dc1d8415383aa0104204840707fe28d46138b83195e130457982131ce102a609c811b00fa38842b785a702c238842b485990b1e046c6648139005e07542208153043a300c05482fc82a7000c71085690b1e01f409c8cd10742308c73a840716a502a651b82cf059207f410280cd01fa2fb46148b53170e3f9426182b91fb102561ce83a116c636bc5b0406b977621fa021c013034e0644396804300d61ccc140831902a61ce4054832f07621c3404a8f5e8153054c00980f3015211240f1c2430ae1010e02186f102a61ab40548449002603cc3638ed30e310646035873305020c640a986ad002603cc23f873902021c346c48eaf0e31054e035873308fe1ce402186f10b261cb40c8870d0e7623e438c83b115460f1c02e84f909be054a0d3c0f3015208b20c8c73900861bc403587330b261cb400980f3015211241218efd02030f0c14083190be2) (ReplayFast.packedGroup 6 0x112066c5250a461a4204bc0d113b9021e0d581bd012e08cc0708045010e01cc1a2813b03760332043c09719ce038402281bd012e033c06f82a1083a38d40438a36819f06f404b823b0466150c74184610376268c067830b13de044c6978bc2819f150c29185270a8e14a406580ce812f034c28a852301ae06ec0828099021e34dc04b4087836a124c4d1802b13fa021c1a68cd5146a15a42518c9b1c3a28ea082c0e1008a06f40d581bb01ae034c2498a37134600ac043834d020a28d451884a3080e28ec4ee8399027d04161328db081af0414069813d029a06ec0de80d70a4627744d189ef01ca010a06bc045083a38d406b80f7146e268c1a7801f146504f611782f4820b06ec07080d30a4628c428a84f31f9d034e06980db01c2145408240d38a1e1454069820b041232f2096c3651ccd034e07085150a46067c63b813b01a6150c096847282771444287840b095904b60708515080604160dd8aa081c3148c29284b681a3268c07289ee819f02bc28c40cd9346028e51b834d1469025e7e78a30808b09ec022404f859a0f3a022c04f012e011409689011f22107c1d84097809e004c02284b3101d011605180cf012e22fc0688045049e1ca40828fb706ad011606780970026205408283570146224c12186951bfe095c0b680a7019a01142ca86bc819b004c40a804f0ee2033475b83b1084a241a068c0cf10ca033c0098815048214bc08283571bfe37945dd831907de0f8c05383fb120d033e06780970b86138429580a300261fe472e854f0fd20b145538c14819f077c2e184e10a56028c0ea86950f26153c2a68171028a04ec27d8029040209dc1228003190e064a04bc04f012e1a2a051c10506ae04f405190570f95028e1ab826b0c4604f406880a30b86033c27084fb05e22b04113823d05aa321c0b740a38a5611dc7428ed917760b446c582ff1e3a028c27484e701c20642135c35720ae04f60688013102a1e8c7a185c281a3013c09e8557017e09ac40a852b054603442e1427b882e013a135c04f07aa170c13586230f9609de270852b0a9e13e42a68145027613ec10081a684d710d4027413d8f6604141ab801320ae1fe2067c47709c214ac24c83a11c61025e2e1801304ee025c2a2804f0a4633da04bc0cf012e1fe409e822309ae1e8a09ec4d7019e1e8c04b87f904f63e3c06787a3100e09ac09e824f009e14d429182bb057a070c0e884bd01f239c41f180c30e8e393c217880884f7025c06787f904f6152c7a0427b819e025c6df87f8827b025c06787f909ae1e8c09e8dbe84ef033c40a426b89ae025c06780130ff21fc43d18815059a36fc2e140cf83be135c0678f870f95033e04b80cf04d61354459426b8b86033c26b826b09aa1ef2135cf41019e138426a804f096623da067c5c309ae033c02784b31f0e1f14313804f0f8210843df40cf8786135c02784f909c23e1c7c4409789ae013c05f85450546170c0679023100e09ac04b832a84d7106c02740cf819e013c259810506ae1c4c0828357009e408c82b87bd1bfe0ca43a741df820a0d5a096c4b3009d041625a804e819f0a7c2e184d306ae013c26b9023052215140678f870f7a025c3e040cf817e013c2e19023052215141958097100d020605c832a809f033c02788bd01021dbc08284d7160a09aa001ce5d0005041602785c3025a0d5c3e4838902e60412096c04f117a04b426d81df04d7224461583ce83bf02043b7848f025b1f2402785c3071204140b6826b117904162e1804f117a32c46df81df08962242060c12f0082079405bc16d16ad02060408923009e0daa040c89101021f2413b8863049e013c45e817d0e51020602788bd0b8608a413b82530101013e05f8813009e1dbc09687c9016e2414082848301662eec1458862816f170c05f8813009e1dbc13d83570516218c6e78da3008605b4060842311f602dc489428b817e099c040427b817e204c0968f870f9104b6027876f017e204c0968905016609ec660889084f702fc40982df1776218a096c04f0ede02fc40981ef10c601865dd80ad0832010a027c04f06ae0a2c44880bf10260b7c43180611e161f22030c1cf0dc6135c5ad816d025a0182027c28b1122170c14b8913017e204c10184d308fe218c12080b711f6013c48589230a5a095c198827a851702fc409829705360a2c2e189130406218c05b88fb12463e842fb890a85170a2c3e4429b817e204c658816d00a2368214bc2970b260cea14bc0bf10260a5c3e4874b10c6164c7858356852f0a5c49182c50b860bc402e85790902391214bc2ed05421d2c43180bf10260ec47c0841512090a2e711835684f7368c0538ad3120909de6e78ebf008610644824115822a0caa139c8a902e61fda02fcded00be2b84577402380462072135c26b1e8212c402e84e1124509ae135826f9e82138408f426b844609ac410893c84d70a0418c847f1b1225747a084df09da38ea12fc46909f1022676c8e27074a0b4412082fd05fe368c63280890272065210ec8d1043a12cc4664245811a0e5c0b7421d91a6087445a423d8a56138423b869511c6126a10ec8cf09c2087420d88d0843b08744674237919e214c45a8237119a2344291823d119609142aa88d309c2379c4608c470f6a004c78587fa848b22d44678035046e233455188d2847b12d446842378966))) (q (ReplayFast.packedGroup 6 0x4c418806100da080c4b5406d82e61a54658805d212e2282030c03300da21d43c4801300c220c2036c033002601b441840859546019a03cc0450d86047a036c78910ea3afc4a240338836107c0228013082e00cc1958781006a3abc1938dcc8067105c022801300da00cc3a481571d5a20ba019c04500f21dd4142803280f301140ab807909e2027203cc0451d5a0a144a1406d80ce0114259871f15461c82019c4b50f050096046815b08d5002601a8eb50655001e00481bf000d00260438a21000e149429184b7035e06e4249802b13fa358c00789ba800f011401280090a4a148c019899f000e269c036899d096e124c6b1801b132901b6019904c800f00cc8268007006626b41a489a90a4a148c25b84a313620e642498025011a00244cf899d080e06544cc8135133500ce0128009000e021c292852320b600cc50b806d14860d2c52584b7092628dc0db8407140e27848298c9b0ad2335407289f480db001c019806d036e28da036c5250a46001c25b84930012285c0128a071ac6006c4e04033804a00242928527069e0d340198a1114260cdc00d80211d1a0d944dc89f9143607e427b822a80670d3c01981b701a500ce01281f5069e001c2928523096e00cc0368a0100363a342008407003e26dc5058a0913ae271c1cc81431c6d00ce24981f5069a0d3c043905b20a616bc64d8c870aee15a466a80331caa128c2038a470802277c1cc8177148900ce2928527066e0d942e68033003626fa019c01f0036000420380e3136900960048007010e14942918a2b1342283482d80250ad2326c022834f069a289451380211d1a12dc4fd9055205900960198087081a28941a68a27003e272c66a840701c6276a004c0e10012001c25481ad004901b68328a06804b028c02240078a4a148c25b809500da1104003807901a2021c24980251cd607044f78a21033a28ec8318215010604e40fc8be51d16025c0e44025810e03ac0d68407004a27b45178a0d13b60e9482a8152804b009404280a513d2282c4eb8139074a05ac0728cda814b02941d2839d1436293c6b190591385029604280a513d627540a18194814b021409c8195143627640fc8152812b01b4003807901a2021c1d68d090e160eb468484410a1e148c2938513019a12941ca8095014a03c465940a5875a34242498219010e145407680df21020bbc17a82a90d920adc09884c501ae029450189f3142629241ce81d2814b02141d080a513ae06544ec40a5874205e450a80a513c9035e0438a2713b6279c0528a28812b0a4c13a80ec80db001c03c80d101ae01b404a40eb8a1e148c0d6820680db001c06880870a4a148c0368075042208541ef846d096e28245168a19143e124c83b40d781a2021c291852704ce418c0e0829304ea109c2368a2d13ee28642f989e2812b021c2928523012a035c5048a2d13ee12dc0d684931432414c64d85691fd6388407289d301d6278a06bc5230a4e0544236908f05e902560438e6b1472054417a4079800e03444cd807908da26bc00481390a4a148c25b849301a2267404389a1133e358c0e98995073a41644d540799336149429184b70926267404389a10a4e109c06f8079133204d400481c1133e03d48298997215216ca03cc08701e2036473581c1042a3a2a003c00701a226744d2808713420384249899b026e00244cf8d6303a626541c8809320b20f7c4d5846d073a26ba004c1ad1345001e00380e1092603440438009012a01e4230846d01ae03dc0ce80ec81af021c2a1830d0a1e14540d682831a02037c06b80ff010a3fac2b4856f1936169c8298a1913d6283c0a2840e81ff021c51189ed141a03fc4ed40798a46149c1eb84271d3e0d9407b81ad01ae01e41ef8c5b020901e60438079012633542b4856b0b1e326c2bb810f144641244ed410fa0a617344dc4105875239fa04ac0a7010e143c28a81050952067414180d701290416043804501da037c07a870b020a0d2c51a4105820a007c5204105810e041451189ed145e276c1d1820502a504160128feb0ad2007c51e89f1148e0e8c0cc40ed8a46149c213846d1cfd0026022800701c2124c04385270a5204ec2038009003e032c00b811302563cfc83180ed0696041451240ed810e289c51f89f3193a26fa004c5230a4e04ec203842708da118402280870a1e043c1a58a27147e28d407689f313a229340fb81ad026e0bec0738165040e00240e4410f8a46149c09d8407084e11b40708493010e143c289810f035a02541038b0b027a290451e8a2513e2291450881f7010a04dc1d08c82827b137c0438543061a148c1dd85250a2a149c19b8381025e3ebc10984f905760e4a087c0e101a2021c385810f146504ee02280e101a2021c06f80f1033a1c2c0878a35069628f45128a4713e204dc0eb410f8a4a14442938547066e0ddc264400781c20344292852713fe01140878a030696280419b8377070228144db839b0276275c00f89c70806282400389e88277021c4fd81f7028238dc00f89c6821f021c4fd8085095227e420389d71cda03944f441059422358c4de40d781be021c07a80f1132e272c4e489cf19be2712068c1b701a2034e0108a3281a303440d2802b01a6268c0438a21147610042038a3913ba0e940a1809702f1034e29285110a1e148c44a40d1819a268c51a80cf8696) (q (ReplayFast.packedGroup 6 0x14463885ca81e30be4125897901e204c420c8f770e6504c616282f904960b4443d824f057a03e4727803312f203c463689548207021c475855b002636fc41e898d020e040c16282d110f60c0c0e88faf151e09844aa83191c6604b620e8732825704742bf80330b2a255426e805711d6040c07c8013107a41e42e2887b058a356c181835503960a1a082c10513122634475812b10f6000c072412b91d6151412782bd058a36fc06687e0820b15fc01980b5131a23ac0958105058a0b4415e824f10f504ae05a811d931a262447589350afe00cc07c8103082a25541f2842f1ab62c143f08dbf04460b14168854b10f63de418183691fd9043e20a8954820b262405a88eb1b7e1f842148cad039e10fc6c282bf18a6093c14c841d01ba3962063c0a7018e330441e40ff9c2e23aa07bc95500263e4441e40f5998222a2078c461088235d473040ed882a3b2c4aa40eb8f3202b4059873308462552072c0131079038e3a9895c81c33e4442540d7983a30642158b80804b377c7ac8f47074a07e40124007800e08b2066c0071fb902d60038c508153001c2a440a5800e148203fc07f04b502764258243116101fe5dd807e80eb01d4250406785420bb2012cddf1f2a009409c814680c7001c7e2403b8aee04b2019c03b00c600cc033406380c602741b2803b008a105c05483bf07ae029424183250311029601d8417013a01140528323096a24fa052c03b082e02741b280a48153018c01d84170152027405f804506563d9c01a40a98076107c054803b082e1c3a054c09d06ca00ec02283ed0646029615184b5066e018c04e8365008a0f5c60d83bf0782258a04ec09d204600ea050cac300890276050803b008a249455d809c8143105c01d409d896a24b2042c33707f20932033c8db016a2364022841b010a2352019c0130066019c052882a80cf004c033409b82563fbc0f54067806600ec033882f013a138404d409d806600ec04d80670a56059c019809d0fd600ec417829500ce0bc401d853500660b141668ea30fe502760098033105e019c04e8fb30f4902760098033013a1fcc41781d500ce14b472e89b2813b019c13382f9013a028428e8d6b09be3b62050c1cf09ae0aec36486cf0432061a04ec17d0ed100ce01d841f013a3e1c03180cd12c6028403180a90066165404e80cd006a02c4719825b065205b40ff892a819b02a4019859500ce00ec0668943096601145518940819b3e4405040a980c60be405487d5008a3ab43ed40a1807602840668f870d690336033803309ae2c140278448813b02940338033013a1f5c066889d01a70b3440540cd960a00ca04ec06700c6027411180a512be02d44b3852b09c23de47c9854c816b12cc01d40a5896a00ea04ec09d0075018e20d803b808a018c4b58971007624bc1e68013106200ec497806312d61f740b982550a121224051c3250089018e4b88067007601e449740538f26017201dc97100a625ac23f803309b202d4248803b02da028c4508087019a156c03180d110ea368c05240d1849e427c15d8d5705790336029896b00ce1ddc4b284b1008a2a8c02e40a380a625ac26c847f016a12440b680a2816b001c022805312d6062c3ee84d900ce0c6419780b518a209bc46e40b5928a25941e38aa31d5a0fc427c84ff08ca04e4272822503b20d42051c013196220c204ac4750909014e019809500a6028c02b87dd063238e4052c0131061028e0298c430065014e01980670e2e1f7405184df09c20174005805306f6004c418812f014e3942029c08700a600ca051c087006613e41dd805380a6216a04bc4df016902568538032810f001c67b406187820112019c033083a018203ec821008900ce0198043014200cc0308043084200cc38786a3002603cc7578069864e011202dc05b023900ce03e8033002620c406f806900260ebc0198e89128901f620a806080d300cc3c4406180d2021c03e889f00c2236c3c381591fae019a03ec07d00c223740308069002601f444287610ffa090c75b8417043901f60438069012a1d7403382cd0f1212cc03e409582b2019c17f8045078e097a043c0130656018403481f311aa1e04683806680d301a4051896300c223540098087065501a604a80a3012e01a40308013019a02943fe40cd80c209040528eb7082e08da052cc6705a2019a051c09500d221c400987eb00c22154439815918ce385c16287ab1ace0c0411f821b0265025e04a806900c22374033887505a2319c4b2409580d21d54009874900c21d843c380878006019a034c069012a1e2429a8087049e2ad204ac2c500d201843b080a3012e36fc39f407d85e21e12034c0a300c201f403488dd0f6e02540524069849e01a44b28535019a028c034807d0faa025e030809585d20bac60b4069814601f404b80690129029612782bd1d9a14d405240958fba120c04a409782b2019c04b87dd0fae14d417f82c5052a30c475187d9031e14ac38340cd857a3b34052c29504f901f60338061002601f41958e170ff901f603080a51f0e01f470b8f4312c2257a052c8dd1c2e2592051c013105e028c3ed8f571f0e25a2051c06111b6258c3c3809782b233d45534095896a1f5a043c2950f1101f625a88d680db001c6234061806601b4030801310621e2404388a1048607bc03e408780da36a4030406d8fba) (ReplayFast.packedGroup 6 0x42040574023814e04bc2ac802308e6024c05a838308361074007905907b640c41d483ad0222037407e85370b2612da088c129051a0b7c07e811107fe02f2011c0a70252052c011828d1f32115c67340238ab2008c00980a7025204bc20a8fe10836010c0b8800f08da065c0be80b1125201844ad417d908e018440d40ad815a3c2c3ac412b8f522be409540a58a7602920bcc00502f2206c0ac88050f521d440be8dfd082a206c02d882682fb156452c417982b220140b8c4d5016905be425884709be138402e8145001505660ac884702de1d440aa841d01e505be0028e6f0f5105663a8832b02b205bc0b8884b197203b20bbc09b017905c63a8832b000a1ea46ae881a82df03e40b7809b006505be195875102b232e4425404586a201120b5c353008905461a78044828f0f1c022411188520442019c43b006505161af803282830d840194109821200ca09fc45b0065041e22e803281f7114c01940e5820e00ca04dc3eb00650236046809a80e701cc1dc407589aa01d206dc4d905a5026e1cc81fc80cb29ec19b404d89061bda002c847000a013401c84d7008a0d0440d814506be13e41dd80e4809b0194026832b082a120426b804d065600cc425882707ca05443fb809b0ea203ec6ad8355099e070c6cc80da81371fdc42584d7009a0cac0318805059a331410d80510135036e0318804809b00cc42584451c6201740a384df07961534162813f0a0614b4402815102821fbc02680db1555051e26b884b1a9e38a41aa87f71d8a3e8441381ef0fdd0136026884c828b212c26f84e11ba20172032c84b000a00e40ea864100ba14ac23b84e10f26126c1788e3109f608040a2813f034d0016258806509b60012032c7f71096051c032816b108d051e0b781470316206c4238827065605c42208dde82e335241aa8581008905be0a387f7109607bc63587ee828f211c4258033028e0cac3fb806302d720146cf811e82cf110422280ec82cb3e0c022415b908e0cac02283c71096056c0198aa309f22c1c02e415b8656212c4238045078e3d520a9c4b10071054626b81cf012e05441aa843301f2361415f824f058a16c43f74151838a3cbc24082c505e201720a0c751088a2acc0a087f6828f05443f781ef028e209a0a8c52d02a2123c17387f682a305047d087f6828f062c40d8deb008905060a08805088a073c26b82df012e3d820a0c75102b21114806881b09ba073c04b83cb027f0b141668ed90fee2a9c3f7413d9f5200e209dc1731e82137c1be9036826f004c3a841359a9e0172027c04f0ebd04ce4ae886d05ae226a098c0691bfd04b61218241109d04ae3d48bbb0f59049640d81730f99006600c818282430efc022411d858a093c16082fd01f21dac6638120821f2f84022410d8a56047a082cf8700710226168852d1d0a0224120826d0a9d040e7198597008503de296854f058a373c033804281eb0adc77240f187d200ca052c24f014900961e18d7b004903b62e7803281d710f401940e589ba01541c540c786aa02f621c8032811f087c80440859576011202dc323008900e601c810f0072016c04788eb010a00cc072841d16d2010a047c79901ca031c20a803992f2016c475898d0072021473080bd008900e6072808f008600e407a40c7807222a47698954811f00e445480e50486023c4c68e61008a25e405ecf831311023e05e87990832049201cc0390026023a01cc013107a03ac021805b018e004c41e80eb008626344bc8e6101ee2624718805d199e011401c826308c903ae009841d131a3984019841912aa0f9402d88eb107a0a3c43d852d048200cc02d88eb131a25e479c842d0a9a1434162835509be11d41508f510991016e07280eb0066016c4aa83e501e23af43cc405b80b61f84078879905f203b44bc82ab1e5603fa076c05b0fc203c43cc80ed08461cca076c155015a0f6202dc10d01d603c43cc82f9131a03b473082ab1c4e21ec0f789550166016a076c0eb006603c4076879881e304344c682f901e2040c0958d390209040e086898d01e226243f0822305f20bf400182c510f6093c15e81030239043617c824b1152202c4c68d070f3103d63cc80ad01e903fe11c8ec8811f02f407f897901d623ac3cc883d011e010c0568bbb10f63cf479b408f817a1e6441e80eb11d604344aa80b3051e023a086c0df1e4903fe20a895501d623ac05e8799083a010c05f8d55107903ae4c680bd0f32043407f80eb02aa04b2075c0e5021a263407f80bd0f3203ac5dd887b00b7016c17f40eb817a03aa07fc13105a221ec12782c5002620f407f89551f22170439940ff92f204c4168887b017a0be43cc81ef0fc203fc4c44131817a25e46338798824b3adc4aa410d85f2092c454898d021a25e471680f90a2e0392086c0bd1ab21e6205ec085002620f44c680bd1152092c40540bd810a23ac2bf80f0810b02f408688e5010902f62ac8013010e021417c841d017902164bc8085024a22a2086c04301ee0fa408688a9020e2b8a086c979010a010c08680f6817b02f441e887b0482010c7c0825712aa029c1268d9a818f02f443d8f81021d02f614f88ea810b02144c6887b0a5a0b5c23082a9196e323c1384085817a1ccc07b80c707ce02141fd40bd817a20f41498cc1014e04bc00780d901f903c609880f10fc236fc4c4413181e2)))) (q (q (ReplayFast.packedGroup 6 0x211c0ae8f9481a333043d881f3110e3e3445640258026105c01240c59ca20342033c7df1ca20caa012c067018a009206dc0a3018f05e440d4047808e0172033c419004a105402180c703de00e405383e701b63ea4033832b0ea23bb40ab815101d1036e05387a901a333043d840c7882a07bc0038039004a029c20c8f2d00ba0b7c0c180c9032202560a3846a80cf025409e875110963bac0b38066812b00e41958e2303e5019e09e884b103604842328441088a031c1b74025882e019c20a81ef00720f9c20c8013008602543d4862f0fbe051c060815f0f6232c40128d79024903060218eed0e8902561f383fb0632105401c8067002607bc060832b028e034404a80a481a300e43fb80bf10360dd47a381dd091503061f3813c80cf07bc01c83e70fca004c03340bf908e1ea442580bf212a201205fc17100c902ee699903d0386025a05ac00709a600da044c10102da0dc419c8f0280fb1d7c059889a808f37fc01c4037806e011c05a80e1008e02d42c2800701ca00dc08f8e0301f2356c63683550512137c27c813f1325011e00380e5006e047c02388f30332231402d806107ea3eec1ba404781ca00dc08f807d008e0f9405d887f0112125205dc00704de057a03ec047000e057c47a89931102088c009884b1776029c060807d1279011e003847f008e001c0c28ffd0921011e07c8037023e039400380471ab60d5406d404781f2093c0728037023e001c0af82df031a356c1aa8d15051203d426f80bb1e82011c42340bb800e0d5414484df006e047c16f880511e6231427c8367020500de003847f07ce3842018c2ad1ad1001e01b8013000e00c2033cfa9108d001e01b80070ab6021a032c0bf02b500de0038013006e019c1f3815b027a057a01bc01305be057c01c80370146219c785881a806f0194003803700260cac40d884701e2212c2228dde806f00dc003842680cb00e471c815e806f001c17c811301be0a8420c8067017600dc07e80650b0a0f5c12e8403175e30dc8348aa880cf13540704007830e004c00384d50063057c01c8f8702f9001e0af8039160a02d400388f51326004c425813b00ce0172003c013006206dc0034031802600e4054815f031e069408f8111108e088c0d680311e3a1fbc62280d0834b063c01c815f034a06d40e28f0b10fd07167a0813b037f138402e41b582be211c61f83bb1e61069601c818f02be3cb40d68f2d00ba415c0af418f816a201401c8f8702bd001e05a8b051c0606d40af8039031e05cc7dc8805044636fc78e82c50fde06b4782819f0902001c81f418f816a057c0c78847100a088c617418f816a057c7288255014e14240d28939118a063c08f8f8b07f6146c64a84c8834b06940e641b78a3a06d470182b9099d06d6701835501ca03e40da8d5b023d06d600980b501f20d54072815f007210cc1f18fa902fb211c402817d187d06b642381a79e8601720d2c329082a047a0cac0131009057e582819500261ea420e841502be067674487d0833311fc0c28333092101e603c8038832f061c0cacb050fce03940ca87d115621f7a0cac0f1160a1f9c47c83431eaa1f7a0c7cb0501ca0f940888f150f9904d623a85010661011e12780e502260af415d80f9038604d401c8173039a37bc6368329064208846ad8ea5073a3e7c023413581ca04d412782bd01f203946ad83550206016c06d8938826b093c1118dbf058a0af415d80f90386356c6f7835500723254144411f960a1f44009882712b604d402e818f016a0874111811f007205cc6d1886d049e30b45828dbf0fa1047e08f8135960a1f444ad895d0a56138409a80b51e8208720c7c48112ba039401a8445031e0d5426484df0a9a154c56e852d058a03e470f886c831f03944ae8035086203e47014135806a03944ae84451c5d038670180a90ab603e40ca8b0501ca0b7c0708983130221e401a852d04820f947c0850d0866010c23a83550542132426784df1b5a37d418340e1802604d44ae80e111ca010a09ac0f901ca063c072844505be03e40cb886d0a5a153421884df09c20d5409a41979ef603920cac01301ca212c4138ab1065503960728e028327153c4c941918fbe415c19540f181ca03c4571418f888a31b44ad41898026001209fc4451301041e083813f00ed061e20e812c83071f94728884682f3330444b407384b641bc039403f8ea200fc091412d853e004c20d841502e2008c096881b104e016c1fb412d882a05c420d8043025a219c436814b80b638ca096c023177504665dd888080e704b412b4067a0ae1f9a026c04d0e09008e20d80730046004c061806702321fdc0118013082a0a7c04f82d70a5a3e6c0bc41198046004c03980c300ce008c059875f0046004c20a80af215e204414f809f05ae34cc29681c30a9e137c8078039022301a471c40c3909602cc3d040678026105401180af2102086c03382e105c60b1412382df013e01cc2ac852d0aa211040bc80b3217a01f43b94073882a008c00980af215e20443be88270222086c11d824712ba01cc16f8067013e347407b84df07a624a403080c31bfa070c807825c80e710540118013015e42bc408895d104e1df4088821b0ab2226c0c1811903ca052c0b9807302a631520c1c0230026105465b829f013d052e40881e103ca070c0b9900f0071044600984150046) (q (ReplayFast.packedGroup 6 0x4bc094804101f232fc0b481c303aa044c0668479038e156c01c85bb08c2394c2d383c502c101e6009807902be02dc3d887a90122202a05bc0c700f2057c00280cd0ab602dc44d841d0296010a05bc00501a602da063c0b700f2057c057881b01a6225a05bc07902be03143dd888700262014658816d1982029c26b812901f232fc0e181e9012e37d203cc1d5001602dc05788c5018a06544438cb102e601e2061c26f007102de05a80c5015e088c17e82cd112e01860308c3e815f03140578013018602dc402884b212a1ea205bc0af018e02dc65840c7815e030c26a8039018e05cc3e887e70f7605ec064c0690909031e65880ae8187004c0578497000902be00980c5015e00dc3d88037110e1fdc06384d50185031e0d388b0815f00dc45880c5031600e4057805d09c21a540b68df5082102be01b87f7015e19c46d340af80ae00dc3fb80af02da410c7f984111b4e029c7d5819f0a7232f2062c0c5132500de26a8036818b125447980b501a622b2057c0b5015d02ce29680b3037e153a060c54f09be34340e1900f1bd200e2057cfcf0182202c05740c1815e030445640c38276054a060c887109e000c45840af815e02d400987f6815f004c05740b38a5a153c26f8d3303862142057c005100a1fbc42382c71b7e1ea2056c21d0ed63b4c005888681472d34021409f92ba21b47d08034812b0b7c00b4089996201f412d407f9da61e7a037c03904ba2ae2036c58509f1019e6128b830856308202ac87f003b091c76f4019a042005e531801d039e2a9c26b8b050082019c00b8c6f00aa0064851821b0239019e0e784d70376428a00ec1cf09ae2c1403786cf003a019c0d4805d09e6120428f82b50566133c02a8ec30065019e0e784d72146007403786cf058a2c1403681cf0026079c002851d1e52137c033854f01c5007603784a70b9636c40a681b30362007407e406f94c6012e0e790031e5e0ecc15f804b00de042402a8ec280df073c8018f2f0766135c03782f680db298c02a801880cf019c3cf406b80c6002e05a800a80630f9409a850c8017002c01f887f000e00c475d8bba807f002c0188253000e091c003803105be06740058031007e1e7c479841d08aa010a01fc79f11e6260469d80fe801701ac01f800b049e00c4129806d0062096c01f8031000e05b40b9803909a611fc1408e4906320ccc00d83f703460002036c007015e331c06c82931fbe36fa035c2df001700c4005806b0f5a1f9c00187ba80d700c4129800700d6011408c406b8062002c033806b00da001c4368f0d007101b6137885680d7094c0038003198e2eea033c7a10eb2000c3b5400b801600c4003803f00ce01ac12d816d02e600e4140831907ea1df4258805d09c238c4222803501ee21b2035c95d11020fd4120831904b205b40b982810071019e018800b0232061c01f800b0062019612d805382e600e4086817300720164258858500a50166076814508822e7a024c05b1bf9002e01880071626001c011904704a6027c022852d00161534220844501da3d64023c92901661dca005c00709be138402e84b1007205cc71c848704ba141c00583551bf60512022c0c312b900fe003803116260672018c013007e00c400387510f52212c022832b02ae010c14787ef0a5a012402384648093055c021884b108e118c222805902de01246fe881a80b3153c27e82c51fed0126423816f20ba206c0448038808b061c018403f806201142ac8023010e00fa022c32b012a211a018c007100a056422088270ea21ea44258e270fde211c70b82231b7e39bc41c82c501f631b407c81171fda0b0a012cf850071001e00383e71e3d001e00980070062105c02485950026001402280250832010c02c833f00d501660a381151e65012620b80450026001c01880490fca051c3ef4049818e004c20b8045000e00c408280478656051c4234031884604b2003c419018e105c003804909ba00c2003c025082e031c01c8045000e105415380590192051c7dc8b8e800f105c063804500720094003841500b2051c7dc8847196222b2022c013083200940238417018e01fc0228415054e00e42ad80c900da019c5c740478832011402380a309ba0dfc20a80651c95028e02280a3082a392c032823500f5019605380c7082e009403240a3825a011c03f804507020c640638417004a3b0401c8067091501fe1f38d790089019603f806480cf010c095817300cd01ce11a807280cf0cac7768750808f011c1f38451003e005c2af40478026011620a8045014e011a02ccf350655011e06380a3082e001c01283e707f6094418c8ccf008d011606384170146001c20c80590072009405680670182011c06284930fde1ea43fb824906ea119424581db008a0dbc1ad82b08183219c40d8f0b0f9902b606384170146001c06d80388147105c063841900b200e40128415015a030405180e48183019c0608e5101c2206a056c0431a9a13d405180ad01c337f43a84059882e010c06380250b2a012420a805901c2353202cc00500b22eec776875881cb049452a881a81c3105c063803901461c22063c0e1003a0fe41404025804a12d40128203004a031c070c3e7066a0fea063c025018e136401840d198362a6c0678c22818f00941f380c708fe0292063c0a7082a07bc20c80430026031c06888050656) (ReplayFast.packedGroup 6 0x1402184e1005201142ab803f000e12d400986b101962c945938175061d010e0028047007e011425a8029008604c439a897b0f36051c7764047800e00fc0228029006a051c023871b1dda1dfa023c03f000e00d40a38045001600a43c987151dda1de2021c00b010a261a00bc045000a085c00b84b5000e00a400980cb008e2c9402581470086013c2248889115e055c0b38466809f011c66080388097001c023803f00723a2401a4047800e00fc0058029002600242b186af076a008e0a38792802f00fc00283d7002e13ac1bb83811c6a41c40238e01004612bc246882280470c1c014810b07c2008a023c00507ae41c403a4023863200a4003801f00420c7c02f874115721cf200bc0050aae40e400284b3002e0ea45448daf1ede008a00bce3507ae00a40238f6f06f2083c00b4047808e209404c8be30009011e71a83d700520e0c1ee80930046316c1d480178216005c0754043800a004c00387970ef6107c019c069076a0fda014c0050aae0c3c11a80050aae0c3c0de8005008e00fc1eb85570b7a12cc185830f0416044c00382f9008a12d40d58337009633f402785df00660284021802b02a23a346d78b55005229dc54f8a990272058c04585a0809f001c19b803f07ae0be40c0804d15522ebc2cf8b5c809700140038047096a0cdc2ab830f035600fc1eb84b30616085c05083e11d1a36bc203827f09a1012620380a0808f408c0024045883e0012021c40101aa0282020c4b5000900fe20d8004807300fc26a80050026106c0408039007f1a2c0024039800a00e4151855706160534162803f047608cc10d84b308060ffc009841b065613fc0098841109201dc2958f39028202f201fc00505463dba01cc0050156106c2ab82a3061e06f4019808707ad00de5e08ca9180100ce0028ab70a82426a018c445013500be0028533088211142098daf017900960f6832a80473d741eb4017802e035a00ec013054a032c5874019816203a200bc46f019e019a005c4b3000b001c009801d0016001400c801d00161fdc41380bf00dd001600980190fee005c42580050406134c05d87ee803b062400cc01d004600c43d88005046a00940f98017113600643af807d116200bc0b68da10082048c0ab804305420c1c16282f1011d00c600282df004a006401880350f223afc43c40318032001400582df04a6005c0e784d7006201140a780970a5a15342a78167058a011c02583c31baa172a018c00500160b7c039401d83aa002c00e802f8046226c00c8eb30ebd00760118025002e226c00c875f005e225c00e8048805f008c44d802503e6006403e80171162094c13981471eaa382402c4025830e0012011c243004a095c00c80050046411a012c01904a6078c00c8253004a0114660402588c20aa401780250266027c4368517013600ca012c0250fa200c4002402f804a00640028ed30e8a00bc018ccb102e6080c01c402f802e00640128ed30e8a11843ac852d1f420b5c03280c10166011a012c005046a00bc01884dd004a05b403d403187e60012017c01708c200c40bf84b1005e017449e84e100d900c623080050542046a017c101002d00660028019005e0144758402f80322c14017889b1162001403181f3002e00e40188897003a11942208037088a0d540bb4037865217c2018c01914ae0012017cb110032001411a8cff038632fc07c82688033001400c85930062005c00c8113000a0be42698203007e051c0278b4d006e1194235816d027200bc140831902d5013e00b895d017621b201fc983017621e201bccb10063005c05a8113000a0be444d87b103e622c432b814708ca3d54220809b017a014c0a28f7303e2225a00ec1f30786225a00cc025007205cc04287d0802f00c4005809510fe005c01b801902da004c00e884680631254456895b00fe256c00b89930062260401f8ab101d900fe45684950062256c002801713261104670887f1302090c12b8b4d014e010c85b819b1562041a018c00512b601ac4568013108e10740514017800a005c1018030802f0014009895b1272211c02d8e3300860a8400b8063023500c6002801312b6211c00b80631302135c0ea899310fe09042968031013600fc4568197003205b402a403f996e00ce67080f9088200ca00bc013108e002c4568243002e00e47dc8254802f002c4568005040621fc4c9852d05ae34cc0fd8192800b001424a803f00c2001475d8cc1002e22b201fc061000a125475d8cc1001622b2002c03f009e001403080ac809f00141298061007e331c6608017110d00fe0308005009e00fc00b8088807f013c03c800500c200fc75987a0807f01840278005196201e40018eb304b6053c01f875e809f01e40308005009e002c0b6825301223b4c75787b106320a0413940918f421d7c84a8744809f0014030801709ae024402787a0812300140a4807980f20014030877d12ba005c3e88229018501e60028253113601e44ae400580c204dc0ca801300c2056422080050f52212c7188e2700ba1fbc6df8e6f212a0b140aa87f71e4e010a047c05d0962021401c4079843a01843be8d07104d0186057807911ea03144ae893d011e01843f3408f802e22c4009884b013a32c4660816d014e023c10d8cff03861fd4094408f802e22c4009884b1982029c6588b4d11ea202c165808f0602))) (q (q (ReplayFast.packedGroup 5 0xa4003803f005e002c001872b0042389a001c025002603cc0148007000600be36980850da1009601f8007004a00bc0188034805f00bc014800b02ba00842334025805e00a4005852d05a200940108550804b004c01f8007004900be01f800700160174017805f0262014a017c00700ba00fc014800b0096008402b8165008601547c3847700763774017805880af059400c404b8026015c025816702c9011e0a384f8804b0cac0128bba80730f5c087402980ce00e401f801d0052262c0a38d7a805300fc014804700720074033815d01be0194003806b005e01b43d7886f00d2301a036cf0b1f021f4a035c0070026032c3578b0e805300741eb8029001900be01f802e80cf019c022873480cf011400380850e3501960238013107e11dc0098007019220a2023c00b008e013600380450e2a021439740478016004c4c38845000e01944ac40398016004c003804500ba00e40268047009201960348e328073001c02e8131007100660098007008a006202bc01307ae02e40064031810a21da017c0570cda3fc41184021806200ba00ac021002a070202dc05b024200d2031c04501b9005e00b859c80c3005c132405f802e238202ec0170439016600b88c280ab005c4744053802e237a028c0170ddd013e00b86e8809b005c400404b802e200a024c0170dd9011e00b88e68087005c477403b802e1ee201cc01711d9001629e800480671504002400d800a107c002841b000a005c5d28007001a2c940098033007211c401d8c1b00d212d4358403b8632001400b84b509660f446ff820c807300348428039174a001c0068b2500662a6c0218af7000a020c25a8cd5066e00ec2b540438072001429e84b5000e0cdc1c280a880732e940068b25210a2a6c068840719a62d4a006c005003e306c0068033096a12cc6d78007009a13541c3400d814e004c01980f3003e028400781b9037a2bdc0d78bc1180200ac0068bbb11c500ce0198ba4806f021c19b403380662a6c073909b164a007c0244033800a004c5d28011164a001c20d8025001e055c0ae8af7035e06e40de8037005500a60a3893a803b001c00284b5006a25ec0348005096637fc4bf4019802e0ed400e4017800a0a8c0028007005200e40098045019612d402183b5002e1dec3cb8e5100d21d0c5919071066d005e0028043007e001c02284b50072005c398895312ee055c776801902a23aba00bc013000e00a40228043076a005c01c8033177621aa019c013000e00a402280330087011c0428005007e011425a800b0052012c021872f12ea3bb43ca404b800a00a4022803f096a011c01c82f9028e1d8c6aa87268087) (ReplayFast.packedGroup 3 0x16c04681ab1519005e1fe8003014a0d1c200840700060ea41db801704f206bc00a8a9d1eea2a7c549854b0039005600a8c4f002a101c022800d02a200840028087169e0602010c00d02a200546d78407008a00840c08041009a006c01180191bfe051c3934023807a0e2a010c02d11f90056020801507ae00140434015805a001c0508005006d000e001804501ba002c0028003080e00fc01080711c6a02840d08015019a0182010c00301de3f84008800f000e00fc0938019004600340a3831f0041008e71a80628043004c19580350d4a3e043ab4003808201140128029001600fc0018049009e008c0284003804a)) (q (ReplayFast.packedGroup 2 0x60008003800a00340038041010e00e2000c1af002200ac00781bd000204bc00440018006099c58f800117be2c62004c019008a001c00980090b72011a006c017080e000c13f81af189e00340018407008a340c13f8401002a001c52f8a9d1eea2a7c0138143003a2a54009801f003604bc2dc8a52803b) (ReplayFast.packedGroup 0 0x33007e002c00081b90005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22977 : (runProg 6 (evenMask 217) (s22977,get4 s22977 0) p22977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h66 h80 h84 h94 h100 h107 h108 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s22977 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5347,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1146 7),Z6370,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7692 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3983⟩,⟨⟨(R u7 Z338 7),(R (R Z5508 u60 60) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,Z6793,Z1392,Z1392⟩,(R u121 (R u117 Z2544 117) 121),(R Z4647 u127 127)⟩,⟨⟨Z625,(R Z5667 u100 100),Z625,Z625⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7024,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2939 57),(R (R Z4847 u60 60) u100 100)⟩,⟨⟨(R u84 (R u66 Z904 66) 84),(R (R Z5850 u60 60) u120 120),(R u84 (R u66 Z904 66) 84),(R u84 (R u66 Z904 66) 84)⟩,⟨Z1963,(R Z7354 u28 28),Z1963,Z1963⟩,Z3382,Z5029⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5376,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1196,(R Z6494 u28 28),Z1196,Z1196⟩,⟨(R u108 Z2280 108),(R Z7748 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z4203⟩,⟨⟨(R u1 Z395 1),(R Z5564 u60 60),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1437 84),Z6848,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u116 Z2642 116),Z4741⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5706 u100 100) u120 120) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1720,(R Z7128 u28 28),Z1720,Z1720⟩,(R (R u121 Z2964 121) u125 125),(R Z4880 u120 120)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5986,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u7 Z1995 7),(R (R Z7446 u28 28) u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3469,(R (R Z5056 u60 60) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5409 u120 120),Z247,Z247⟩,⟨(R u57 Z1239 57),Z6602,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2401,(R Z4305 u60 60)⟩,⟨⟨(R u66 Z481 66),Z5598,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6895,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u117 Z2757 117),Z4794⟩,⟨⟨(R u7 Z722 7),Z5763,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),Z7233,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u116 (R u108 Z3117 108) 116),Z4931⟩,⟨⟨(R u84 Z1017 84),Z6082,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2042,(R Z7526 u28 28),Z2042,Z2042⟩,Z3546,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5451 u100 100) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1337 u94 94),Z6756,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2454,Z4439⟩,⟨⟨Z547,Z5633,Z547,Z547⟩,⟨Z1581,(R Z6949 u28 28),Z1581,Z1581⟩,Z2830,(R Z4824 u60 60)⟩,⟨⟨Z780,Z5818,Z780,Z780⟩,⟨(R u117 Z1911 117),Z7277,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3319,Z4983⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6214,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7605,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3689,(R Z5301 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5355 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1161 71),Z6390,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7699,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,(R Z4043 u60 60)⟩,⟨⟨(R u7 Z342 7),(R Z5521 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1423,Z6811,Z1423,Z1423⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4671 u127 127)⟩,⟨⟨Z641,(R Z5681 u100 100),Z641,Z641⟩,⟨(R Z1654 u94 94),Z7048,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u57 Z2946 57),Z4853⟩,⟨⟨Z908,(R (R Z5860 u60 60) u120 120),Z908,Z908⟩,⟨(R Z1972 u110 110),Z7377,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3388,(R Z5034 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5381 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1203 u20 20),Z6510,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2295,(R Z7762 u28 28),Z2295,Z2295⟩,Z4227⟩,⟨⟨Z446,(R Z5575 u60 60),Z446,Z446⟩,⟨Z1447,Z6858,Z1447,Z1447⟩,(R u116 Z2649 116),Z4746⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5715 u60 60),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1729,Z7137,Z1729,Z1729⟩,(R u126 (R u121 Z2998 121) 126),Z4884⟩,⟨⟨(R u84 Z1002 84),Z6002,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2010 71),(R Z7453 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3489,(R Z5206 u60 60)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z5416 u120 120) u127 127),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u57 Z1248 57),Z6630,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2411,Z4319⟩,⟨⟨(R u66 Z486 66),Z5610,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨Z1555,Z6912,Z1555,Z1555⟩,(R (R u117 Z2766 117) u125 125),Z4799⟩,⟨⟨(R u71 Z745 71),Z5768,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,Z7243,Z1819,Z1819⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z4944⟩,⟨⟨(R Z1049 u53 53),Z6118,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2049,(R Z7568 u28 28),Z2049,Z2049⟩,Z3606,(R (R Z5256 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5466,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z6765,Z1358,Z1358⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4463 u60 60)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z5640 u120 120),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z1590,Z6973,Z1590,Z1590⟩,Z2843,Z4831⟩,⟨⟨(R u1 Z817 1),(R Z5825 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z7298 u80 80),Z1928,Z1928⟩,Z3351,(R Z4988 u120 120)⟩,⟨⟨(R Z1124 u94 94),(R Z6294 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),(R Z7645 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3750,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z5360 u100 100) u120 120),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u71 Z1169 71),Z6418,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2233 107),(R Z7735 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z4071⟩,⟨⟨(R u71 Z363 71),(R (R Z5530 u60 60) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,Z6832,Z1427,Z1427⟩,Z2611,(R Z4699 u120 120)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z5690 u100 100) u120 120),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u1 Z1663 1),(R Z7073 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2951 121),Z4861⟩,⟨⟨Z935,(R (R Z5868 u60 60) u127 127),Z935,Z935⟩,⟨Z1977,(R (R Z7413 u28 28) u80 80),Z1977,Z1977⟩,Z3424,(R Z5040 u60 60)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z5395 u60 60),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1210,(R Z6534 u28 28),Z1210,Z1210⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7775,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z4247 u60 60)⟩,⟨⟨Z456,(R (R Z5586 u60 60) u127 127),Z456,Z456⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6887,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u116 (R u84 Z2696 84) 116),Z4769⟩,⟨⟨Z705,Z5732,Z705,Z705⟩,⟨(R u66 Z1756 66),Z7177,(R u66 Z1756 66),(R u66 Z1756 66)⟩,(R (R Z3043 u43 43) u60 60),(R Z4891 u120 120)⟩,⟨⟨(R u84 Z1007 84),Z6026,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2018 71),(R Z7468 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3501,(R Z5233 u60 60)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z5431 u100 100),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R (R Z1282 u73 73) u81 81),Z6713,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R Z2426 u43 43),Z4371⟩,⟨⟨(R Z518 u43 43),(R Z5615 u60 60),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1560,Z6924,Z1560,Z1560⟩,(R (R u117 Z2771 117) u125 125),Z4803⟩,⟨⟨(R u71 Z751 71),(R Z5773 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z7250 u28 28),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z4950 u60 60)⟩,⟨⟨(R u117 Z1064 117),Z6142,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2055,(R Z7588 u28 28),Z2055,Z2055⟩,Z3642,(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5481,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1366 u28 28) u155 155),Z6774,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,(R u108 Z2497 108),Z4531⟩,⟨⟨(R u108 Z582 108),(R Z5645 u60 60),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1602 u127 127),Z6983,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u117 Z2863 117),(R Z4836 u60 60)⟩,⟨⟨Z873,(R (R Z5835 u60 60) u120 120),Z873,Z873⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7321,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3357,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨Z1129,(R Z6318 u80 80),Z1129,Z1129⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z7652,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3757,(R Z5328 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z5370 u120 120),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u71 Z1175 71),Z6438,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7742 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R Z4111 u120 120)⟩,⟨⟨(R u71 Z370 71),Z5544,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1431 84),(R Z6842 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2634 u52 52) u179 179),(R (R Z4727 u120 120) u127 127)⟩,⟨⟨Z657,(R (R Z5696 u60 60) u100 100),Z657,Z657⟩,⟨Z1712,(R Z7085 u28 28),Z1712,Z1712⟩,(R u121 Z2957 121),(R Z4866 u60 60)⟩,⟨⟨Z943,Z5962,Z943,Z943⟩,⟨(R u7 Z1987 7),(R (R Z7434 u28 28) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3441,(R Z5045 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5401 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R Z6558 u28 28),Z1222,Z1222⟩,(R (R Z2342 u110 110) u125 125),(R Z4267 u100 100)⟩,⟨⟨(R Z466 u2 2),(R Z5593 u100 100),(R Z466 u2 2),(R Z466 u2 2)⟩,⟨Z1490,(R Z6891 u28 28),Z1490,Z1490⟩,(R u117 Z2746 117),(R Z4787 u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z5750 u60 60) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z7216,Z1765,Z1765⟩,(R u121 Z3059 121),(R (R Z4901 u60 60) u120 120)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6050,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2023 71),(R Z7512 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3519,(R Z5244 u120 120)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5443 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6741,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u107 Z2434 107),(R Z4415 u60 60)⟩,⟨⟨(R u107 Z529 107),Z5627,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1571,(R (R Z6936 u28 28) u80 80),Z1571,Z1571⟩,(R u126 Z2815 126),Z4813⟩,⟨⟨Z774,(R Z5782 u127 127),Z774,Z774⟩,⟨(R Z1894 u53 53),Z7260,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 Z3306 126),(R Z4964 u60 60)⟩,⟨⟨Z1079,Z6182,Z1079,Z1079⟩,⟨(R Z2078 u100 100),(R Z7592 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3649,Z5287⟩⟩,⟨⟨⟨Z334,(R Z5492 u60 60),Z334,Z334⟩,⟨Z1388,(R Z6784 u80 80),Z1388,Z1388⟩,(R u57 Z2515 57),(R Z4587 u127 127)⟩,⟨⟨Z599,(R (R Z5660 u100 100) u120 120),Z599,Z599⟩,⟨Z1606,Z7001,Z1606,Z1606⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4842 u100 100)⟩,⟨⟨(R (R Z888 u2 2) u20 20),(R Z5841 u60 60),(R (R Z888 u2 2) u20 20),(R (R Z888 u2 2) u20 20)⟩,⟨Z1953,Z7334,Z1953,Z1953⟩,Z3375,Z5016⟩,⟨⟨(R u7 Z1139 7),Z6350,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2177 108),Z7667,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3850,(R Z5340 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5349 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1148 7),Z6374,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7694 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3995⟩,⟨⟨(R u7 Z339 7),(R Z5509 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,Z6797,Z1393,Z1393⟩,Z2560,Z4651⟩,⟨⟨Z628,(R (R Z5669 u100 100) u120 120),Z628,Z628⟩,⟨Z1637,(R Z7043 u28 28),Z1637,Z1637⟩,(R u57 Z2940 57),(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R u84 Z905 84),(R (R Z5852 u60 60) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1966,(R Z7355 u28 28),Z1966,Z1966⟩,Z3384,Z5030⟩⟩,⟨⟨⟨(R u66 Z87 66),Z5377,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1197,Z6498,Z1197,Z1197⟩,⟨(R u108 Z2281 108),(R Z7749 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R Z4205 u100 100)⟩,⟨⟨(R u1 Z396 1),Z5566,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1438 84),Z6849,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u116 Z2645 116),Z4743⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5707 u60 60) u100 100) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1723,(R Z7129 u28 28),Z1723,Z1723⟩,(R u126 (R u121 Z2992 121) 126),(R Z4881 u60 60)⟩,⟨⟨(R u84 Z998 84),(R Z5990 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),(R (R Z7447 u28 28) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3470,(R Z5196 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5410 u60 60),Z267,Z267⟩,⟨(R u57 Z1242 57),Z6610,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2403,(R Z4307 u60 60)⟩,⟨⟨(R u66 Z483 66),(R Z5605 u120 120),(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R Z1499 u125 125),Z6896,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u117 Z2758 117),(R Z4796 u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z5765 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),(R Z7238 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z3200 126),(R Z4934 u120 120)⟩,⟨⟨Z1023,Z6098,Z1023,Z1023⟩,⟨Z2044,Z7531,Z2044,Z2044⟩,Z3547,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5452 u60 60) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1339 u94 94),Z6757,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2463,Z4443⟩,⟨⟨Z548,(R Z5635 u120 120),Z548,Z548⟩,⟨Z1582,Z6950,Z1582,Z1582⟩,Z2832,(R Z4825 u127 127)⟩,⟨⟨Z782,(R Z5820 u120 120),Z782,Z782⟩,⟨(R (R Z1919 u69 69) u97 97),Z7282,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3322,Z4984⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6222,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z7607,Z2083,Z2083⟩,Z3690,(R Z5305 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5356 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1163 71),Z6398,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2226 107),Z7712,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z4047 u127 127)⟩,⟨⟨(R u7 Z343 7),(R Z5525 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1424,Z6813,Z1424,Z1424⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4675⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5685 u60 60) u100 100),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7058 u28 28),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u57 Z2947 57),(R Z4856 u120 120)⟩,⟨⟨(R u66 Z909 66),(R (R Z5861 u120 120) u127 127),(R u66 Z909 66),(R u66 Z909 66)⟩,⟨(R Z1974 u110 110),Z7378,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3390,Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5391,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1205 u20 20),Z6514,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,Z7769,Z2310,Z2310⟩,Z4235⟩,⟨⟨Z450,(R Z5579 u60 60),Z450,Z450⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6884,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2658,(R Z4748 u120 120)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5725,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1734 u2 2),Z7140,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u57 Z3029 57),(R Z4886 u120 120)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6006,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2012 71),(R Z7455 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3491,Z5214⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R Z5417 u60 60) u127 127),(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u121 Z1265 121),Z6634,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2415,Z4339⟩,⟨⟨(R Z489 u73 73),Z5611,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨Z1556,Z6920,Z1556,Z1556⟩,(R (R u117 Z2767 117) u125 125),Z4800⟩,⟨⟨(R u71 Z746 71),Z5769,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z7247,Z1822,Z1822⟩,Z3231,Z4946⟩,⟨⟨Z1051,Z6126,Z1051,Z1051⟩,⟨Z2052,(R Z7578 u28 28),Z2052,Z2052⟩,Z3609,(R (R Z5257 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5470 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1362 u28 28) u155 155),Z6766,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z4467 u127 127)⟩,⟨⟨Z575,(R Z5641 u60 60),Z575,Z575⟩,⟨Z1591,Z6979,Z1591,Z1591⟩,(R Z2848 u53 53),Z4832⟩,⟨⟨(R u1 Z823 1),(R Z5826 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R Z7299 u80 80),Z1931,Z1931⟩,Z3352,(R Z4989 u60 60)⟩,⟨⟨(R Z1126 u94 94),(R Z6298 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7646 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3753,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z5361 u60 60) u100 100),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u71 Z1171 71),Z6422,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2241 107),(R Z7736 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z4079⟩,⟨⟨(R u71 Z364 71),(R (R Z5531 u100 100) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1428 84),(R Z6839 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2613,(R Z4701 u60 60)⟩,⟨⟨Z652,(R (R Z5691 u60 60) u100 100),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z7074 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2952 121),Z4862⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5872 u60 60) u120 120) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z7424 u28 28) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3425,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R Z5396 u127 127),(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R u84 Z1213 84),(R Z6538 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7777,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4251 u127 127)⟩,⟨⟨Z459,(R Z5587 u100 100),Z459,Z459⟩,⟨Z1484,Z6888,Z1484,Z1484⟩,(R u116 (R u84 Z2701 84) 116),(R Z4772 u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5736 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u66 Z1757 66),Z7183,(R u66 Z1757 66),(R u66 Z1757 66)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4892 u60 60)⟩,⟨⟨(R u84 Z1008 84),Z6030,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R Z7469 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3503,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5433,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1288,(R Z6738 u28 28),Z1288,Z1288⟩,(R u107 Z2428 107),Z4383⟩,⟨⟨(R Z519 u43 43),(R Z5616 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1562,Z6926,Z1562,Z1562⟩,(R u126 (R u117 Z2803 117) 126),Z4807⟩,⟨⟨Z761,(R Z5776 u120 120),Z761,Z761⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z7252 u28 28),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z4951 u127 127)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z6158,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2058,(R Z7589 u28 28),Z2058,Z2058⟩,Z3644,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5485 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R Z6779 u80 80),Z1370,Z1370⟩,(R (R Z2504 u80 80) u110 110),(R Z4547 u60 60)⟩,⟨⟨(R u108 Z587 108),(R (R Z5650 u60 60) u120 120),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1603 u127 127),(R Z6994 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u117 Z2864 117),(R Z4837 u127 127)⟩,⟨⟨Z882,(R (R Z5837 u60 60) u127 127),Z882,Z882⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7322 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3359,(R Z5010 u60 60)⟩,⟨⟨(R u7 Z1132 7),(R Z6322 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7654,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3765,Z5332⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z5371 u60 60),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1182,Z6446,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7743 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R Z4115 u60 60)⟩,⟨⟨(R Z386 u80 80),(R Z5549 u60 60),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1433,(R Z6843 u28 28),Z1433,Z1433⟩,(R (R Z2635 u52 52) u179 179),(R (R Z4731 u60 60) u127 127)⟩,⟨⟨Z663,(R (R Z5697 u100 100) u127 127),Z663,Z663⟩,⟨Z1715,(R Z7097 u28 28),Z1715,Z1715⟩,(R u121 Z2961 121),(R Z4867 u127 127)⟩,⟨⟨(R u84 Z948 84),(R Z5970 u80 80),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),(R Z7437 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5402 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1225 84),(R Z6566 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2344 u110 110) u125 125),Z4271⟩,⟨⟨(R u66 Z477 66),(R (R Z5595 u100 100) u120 120),(R u66 Z477 66),(R u66 Z477 66)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6892,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u117 Z2748 117),Z4789⟩,⟨⟨(R u7 Z716 7),(R (R Z5751 u120 120) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),(R Z7217 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4903 u60 60) u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z6062 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2030,Z7513,Z2030,Z2030⟩,Z3522,(R Z5245 u60 60)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5447 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6743,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2438 107),(R Z4419 u127 127)⟩,⟨⟨(R u107 Z538 107),(R Z5629 u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1574,(R Z6937 u80 80),Z1574,Z1574⟩,(R u126 Z2816 126),(R Z4814 u100 100)⟩,⟨⟨Z776,(R (R Z5786 u60 60) u120 120),Z776,Z776⟩,⟨(R Z1897 u53 53),Z7265,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z3315 u120 120) u127 127),(R Z4967 u100 100)⟩,⟨⟨Z1082,Z6190,Z1082,Z1082⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7594 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3651,(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5497 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,(R Z6785 u80 80),Z1389,Z1389⟩,(R u57 Z2516 57),Z4623⟩,⟨⟨Z609,(R (R Z5661 u60 60) u100 100),Z609,Z609⟩,⟨Z1614,Z7003,Z1614,Z1614⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4843 u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z5842 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1954,(R Z7343 u28 28),Z1954,Z1954⟩,Z3376,(R Z5018 u120 120)⟩,⟨⟨(R u7 Z1141 7),Z6358,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u110 110),Z7668,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3854,Z5342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5350 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1149 7),Z6378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7696 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3999⟩,⟨⟨(R u7 Z340 7),Z5513,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1421,(R Z6808 u28 28),Z1421,Z1421⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4663 u120 120)⟩,⟨⟨Z629,(R (R Z5670 u60 60) u100 100),Z629,Z629⟩,⟨Z1639,Z7045,Z1639,Z1639⟩,(R u57 Z2941 57),Z4849⟩,⟨⟨(R u84 (R u66 Z906 66) 84),(R Z5855 u60 60),(R u84 (R u66 Z906 66) 84),(R u84 (R u66 Z906 66) 84)⟩,⟨Z1969,(R Z7356 u28 28),Z1969,Z1969⟩,Z3385,Z5031⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5379 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1198,Z6502,Z1198,Z1198⟩,⟨(R u108 Z2284 108),(R Z7751 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z4211⟩,⟨⟨(R u1 Z398 1),Z5567,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1439,Z6851,Z1439,Z1439⟩,(R u116 Z2646 116),Z4744⟩,⟨⟨Z683,Z5709,Z683,Z683⟩,⟨Z1724,(R Z7132 u28 28),Z1724,Z1724⟩,(R u126 (R u121 Z2996 121) 126),(R Z4882 u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5994,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1997 7),(R (R Z7448 u28 28) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3471,Z5200⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5411 u127 127),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u57 Z1244 57),Z6618,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2404,(R Z4311 u127 127)⟩,⟨⟨(R u66 Z484 66),(R Z5606 u60 60),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1553,Z6898,Z1553,Z1553⟩,(R u117 Z2761 117),(R Z4797 u60 60)⟩,⟨⟨(R u7 Z725 7),(R Z5766 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1808 107),Z7241,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 Z3201 126),(R Z4935 u60 60)⟩,⟨⟨Z1044,Z6102,Z1044,Z1044⟩,⟨Z2046,Z7546,Z2046,Z2046⟩,Z3548,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5453 u100 100) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1340 u94 94),Z6759,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z4451⟩,⟨⟨Z551,(R Z5636 u60 60),Z551,Z551⟩,⟨Z1584,(R Z6961 u28 28),Z1584,Z1584⟩,Z2834,(R Z4826 u100 100)⟩,⟨⟨Z783,(R Z5821 u60 60),Z783,Z783⟩,⟨Z1924,Z7286,Z1924,Z1924⟩,Z3326,Z4985⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6242,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z7613,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3691,(R (R Z5310 u60 60) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5357 u100 100),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u71 Z1165 71),Z6406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),(R Z7733 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z4055⟩,⟨⟨(R u7 Z344 7),(R Z5526 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1425 84),(R Z6829 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u116 Z2589 116),(R Z4683 u120 120)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5686 u100 100) u127 127),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z1656 u80 80) u94 94),Z7059,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4857 u60 60)⟩,⟨⟨(R u66 Z910 66),(R (R Z5862 u60 60) u127 127),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨(R Z1975 u110 110),Z7391,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3413,Z5037⟩⟩,⟨⟨⟨Z141,Z5392,Z141,Z141⟩,⟨(R Z1207 u20 20),Z6522,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7771,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4243 u120 120)⟩,⟨⟨Z452,(R (R Z5584 u60 60) u120 120),Z452,Z452⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6885,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2665,(R Z4749 u60 60)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5726,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1736 u2 2),Z7152,(R Z1736 u2 2),(R Z1736 u2 2)⟩,(R u57 Z3031 57),(R Z4887 u60 60)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6010,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2013 71),(R Z7461 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3498,(R Z5220 u60 60)⟩⟩,⟨⟨⟨Z287,(R Z5419 u100 100),Z287,Z287⟩,⟨(R u121 Z1268 121),Z6642,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2423 u43 43),(R Z4363 u60 60)⟩,⟨⟨Z514,Z5612,Z514,Z514⟩,⟨Z1557,(R Z6922 u28 28),Z1557,Z1557⟩,(R (R u117 Z2769 117) u125 125),(R Z4801 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5771 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z7248 u28 28),Z1825,Z1825⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),Z4947⟩,⟨⟨(R u117 Z1053 117),(R Z6130 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2053,Z7581,Z2053,Z2053⟩,Z3613,(R Z5266 u60 60)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5471 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6769 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u108 Z2485 108),(R Z4491 u100 100)⟩,⟨⟨(R u108 Z576 108),(R Z5642 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1600,Z6981,Z1600,Z1600⟩,(R Z2849 u53 53),Z4833⟩,⟨⟨Z864,(R Z5827 u127 127),Z864,Z864⟩,⟨Z1937,(R Z7301 u80 80),Z1937,Z1937⟩,Z3353,(R Z4996 u100 100)⟩,⟨⟨(R Z1127 u94 94),(R Z6306 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z7647 u28 28),Z2136,Z2136⟩,Z3754,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z5362 u100 100) u127 127),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u71 Z1172 71),Z6426,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7740 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z4091⟩,⟨⟨(R u71 Z366 71),(R Z5539 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1429 84),(R Z6840 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2626,(R Z4703 u60 60)⟩,⟨⟨Z653,(R Z5693 u100 100),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z7075 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2953 121),Z4863⟩,⟨⟨(R Z940 u20 20),Z5954,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R Z7425 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3427,Z5042⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5398,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1219 84),(R Z6542 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2336,Z7790,Z2336,Z2336⟩,Z4259⟩,⟨⟨(R Z461 u2 2),(R Z5588 u100 100),(R Z461 u2 2),(R Z461 u2 2)⟩,⟨Z1485,Z6889,Z1485,Z1485⟩,(R u116 (R u84 Z2707 84) 116),Z4776⟩,⟨⟨(R u7 Z710 7),(R Z5741 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u66 Z1758 66),(R (R Z7192 u28 28) u80 80),(R u66 Z1758 66),(R u66 Z1758 66)⟩,(R u121 Z3048 121),(R Z4893 u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z6034,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2021 71),(R Z7491 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3505,Z5237⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5435,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6739,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2429,(R Z4411 u120 120)⟩,⟨⟨Z525,Z5625,Z525,Z525⟩,⟨Z1563,Z6929,Z1563,Z1563⟩,(R u126 (R u117 Z2806 117) 126),(R Z4811 u60 60)⟩,⟨⟨Z770,(R Z5777 u60 60),Z770,Z770⟩,⟨Z1871,(R Z7254 u28 28),Z1871,Z1871⟩,(R u126 Z3302 126),Z4958⟩,⟨⟨Z1076,(R Z6174 u80 80),Z1076,Z1076⟩,⟨Z2071,(R Z7590 u28 28),Z2071,Z2071⟩,Z3645,Z5285⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5486 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z6780 u80 80),Z1373,Z1373⟩,Z2507,Z4567⟩,⟨⟨(R u108 Z588 108),(R (R Z5652 u60 60) u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1604 u127 127),(R Z6995 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2876 u120 120) u127 127),(R Z4838 u100 100)⟩,⟨⟨(R (R Z885 u2 2) u20 20),Z5838,(R (R Z885 u2 2) u20 20),(R (R Z885 u2 2) u20 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7332,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3372,Z5013⟩,⟨⟨(R u7 Z1135 7),(R Z6330 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7655,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3823,Z5333⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5374,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1184,Z6466,Z1184,Z1184⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7745 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u1 Z389 1),Z5560,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1434 84),(R Z6845 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2636 u52 52) u179 179),Z4736⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5700 u60 60) u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1717,Z7115,Z1717,Z1717⟩,(R u121 Z2962 121),Z4877⟩,⟨⟨(R u84 Z950 84),Z5974,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),(R (R Z7444 u28 28) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3445,(R Z5049 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5406 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1232 u120 120),Z6570,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R Z2345 u110 110) u125 125),Z4295⟩,⟨⟨Z478,(R (R Z5596 u60 60) u100 100),Z478,Z478⟩,⟨(R (R Z1496 u94 94) u125 125),Z6893,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u117 Z2752 117),Z4791⟩,⟨⟨(R u7 Z719 7),(R (R Z5752 u60 60) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z7226,Z1788,Z1788⟩,(R u116 (R u108 Z3114 108) 116),Z4927⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z6070,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2036,(R Z7522 u28 28),Z2036,Z2036⟩,Z3524,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5448 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1317,Z6750,Z1317,Z1317⟩,(R u107 Z2440 107),Z4427⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z5630 u60 60),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1579,(R Z6938 u80 80),Z1579,Z1579⟩,(R u126 Z2818 126),Z4816⟩,⟨⟨Z777,(R (R Z5788 u60 60) u127 127),Z777,Z777⟩,⟨(R u117 Z1900 117),Z7267,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3317,Z4971⟩,⟨⟨Z1088,(R Z6194 u28 28),Z1088,Z1088⟩,⟨(R Z2080 u120 120),(R Z7596 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3661,(R Z5290 u60 60)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5501 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1390,(R Z6786 u80 80),Z1390,Z1390⟩,(R Z2530 u53 53),(R Z4639 u120 120)⟩,⟨⟨Z620,(R (R Z5662 u100 100) u127 127),Z620,Z620⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7016,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4844 u100 100)⟩,⟨⟨(R u84 (R u66 Z902 66) 84),(R Z5845 u60 60),(R u84 (R u66 Z902 66) 84),(R u84 (R u66 Z902 66) 84)⟩,⟨Z1957,Z7346,Z1957,Z1957⟩,Z3378,(R Z5019 u60 60)⟩,⟨⟨(R u7 Z1143 7),(R Z6362 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7690 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3866,Z5344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5352 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1158 71),Z6382,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7697,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R Z4041 u60 60)⟩,⟨⟨(R u7 Z341 7),(R Z5519 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1422 84),Z6810,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4667 u60 60)⟩,⟨⟨Z635,(R (R Z5671 u100 100) u127 127),Z635,Z635⟩,⟨(R (R Z1653 u80 80) u94 94),Z7046,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u57 Z2945 57),Z4852⟩,⟨⟨(R u66 Z907 66),(R Z5856 u127 127),(R u66 Z907 66),(R u66 Z907 66)⟩,⟨(R Z1971 u110 110),(R Z7357 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3386,(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5380 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1202,Z6506,Z1202,Z1202⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z7753 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z4215⟩,⟨⟨Z440,(R Z5570 u60 60),Z440,Z440⟩,⟨Z1443,Z6855,Z1443,Z1443⟩,(R u116 Z2647 116),Z4745⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5714 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1726,(R Z7136 u28 28),Z1726,Z1726⟩,(R u126 (R u121 Z2997 121) 126),Z4883⟩,⟨⟨(R u84 Z1001 84),Z5998,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2007 71),(R (R Z7450 u28 28) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3472,Z5201⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z5415 u60 60) u120 120),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u57 Z1245 57),Z6626,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2409,Z4315⟩,⟨⟨Z485,(R Z5607 u127 127),Z485,Z485⟩,⟨Z1554,Z6900,Z1554,Z1554⟩,(R u117 Z2764 117),(R Z4798 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5767 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z7242,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,(R u126 Z3204 126),(R Z4940 u100 100)⟩,⟨⟨(R Z1046 u53 53),Z6114,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2047,Z7567,Z2047,Z2047⟩,Z3550,(R (R Z5255 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5462 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R Z6764 u80 80),Z1341,Z1341⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z4459 u120 120)⟩,⟨⟨Z557,Z5638,Z557,Z557⟩,⟨Z1585,(R Z6972 u28 28),Z1585,Z1585⟩,Z2842,Z4828⟩,⟨⟨(R u1 Z814 1),Z5823,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,(R (R Z7297 u28 28) u80 80),Z1925,Z1925⟩,Z3328,Z4986⟩,⟨⟨Z1105,Z6250,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7633 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3696,(R (R Z5312 u60 60) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z5358 u100 100),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u71 Z1167 71),Z6414,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),(R Z7734 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z4067⟩,⟨⟨(R u71 Z361 71),(R (R Z5529 u100 100) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1426,Z6830,Z1426,Z1426⟩,(R u116 Z2602 116),(R Z4687 u60 60)⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5687 u100 100),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z7072 u28 28) u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u121 Z2949 121),Z4860⟩,⟨⟨Z917,(R (R Z5866 u60 60) u120 120),Z917,Z917⟩,⟨(R Z1976 u110 110),(R (R Z7401 u28 28) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3422,(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),(R Z5394 u120 120),(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,⟨(R u84 Z1209 84),Z6530,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7773,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4245 u60 60)⟩,⟨⟨Z453,(R (R Z5585 u120 120) u127 127),Z453,Z453⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6886 u80 80),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u116 Z2694 116),(R Z4750 u127 127)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5730 u60 60),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1755,Z7176,Z1755,Z1755⟩,(R u57 Z3033 57),Z4889⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6018,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2016 71),(R Z7463 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3500,(R Z5221 u127 127)⟩⟩,⟨⟨⟨Z288,(R Z5429 u60 60),Z288,Z288⟩,⟨(R u121 Z1274 121),Z6670,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2425,(R Z4367 u127 127)⟩,⟨⟨(R Z515 u43 43),(R Z5614 u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1558,Z6923,Z1558,Z1558⟩,(R (R u117 Z2770 117) u125 125),Z4802⟩,⟨⟨(R u71 Z749 71),(R Z5772 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,(R Z7249 u28 28),Z1831,Z1831⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z4949 u120 120)⟩,⟨⟨(R u117 Z1058 117),Z6134,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2054,Z7587,Z2054,Z2054⟩,Z3633,Z5270⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5472 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6770,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2488,Z4527⟩,⟨⟨(R u108 Z581 108),(R Z5644 u120 120),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1601 u127 127),(R Z6982 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2850,(R Z4835 u120 120)⟩,⟨⟨Z869,(R Z5830 u60 60),Z869,Z869⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7320,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3355,(R (R Z5000 u60 60) u100 100)⟩,⟨⟨(R Z1128 u94 94),(R (R Z6310 u28 28) u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2145,(R Z7649 u28 28),Z2145,Z2145⟩,Z3756,(R Z5325 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5366,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u71 Z1174 71),Z6430,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7741 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z4095⟩,⟨⟨(R u71 Z367 71),(R Z5540 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1430,(R Z6841 u28 28),Z1430,Z1430⟩,Z2632,(R (R Z4723 u60 60) u120 120)⟩,⟨⟨Z654,(R (R Z5695 u100 100) u120 120),Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z7077 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2955 121),(R Z4865 u120 120)⟩,⟨⟨(R Z942 u20 20),Z5958,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),(R Z7431 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3430,(R Z5044 u120 120)⟩⟩,⟨⟨⟨(R u84 (R u66 Z181 66) 84),(R Z5400 u120 120),(R u84 (R u66 Z181 66) 84),(R u84 (R u66 Z181 66) 84)⟩,⟨(R u84 Z1220 84),(R Z6550 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2339,Z7809,Z2339,Z2339⟩,Z4263⟩,⟨⟨(R Z462 u2 2),(R Z5592 u100 100),(R Z462 u2 2),(R Z462 u2 2)⟩,⟨Z1487,Z6890,Z1487,Z1487⟩,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z4782 u60 60)⟩,⟨⟨(R u7 Z713 7),(R Z5745 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z7197 u80 80),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4896 u60 60)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6046,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2022 71),(R Z7502 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3517,Z5239⟩⟩,⟨⟨⟨Z293,(R Z5441 u60 60),Z293,Z293⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6740,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2432 107),(R Z4413 u60 60)⟩,⟨⟨(R u107 Z526 107),Z5626,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1566,Z6931,Z1566,Z1566⟩,(R u126 (R u117 Z2807 117) 126),(R Z4812 u127 127)⟩,⟨⟨Z771,(R Z5781 u60 60),Z771,Z771⟩,⟨Z1893,Z7257,Z1893,Z1893⟩,(R u126 Z3303 126),Z4959⟩,⟨⟨Z1077,Z6178,Z1077,Z1077⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7591 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3647,Z5286⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5488,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1375,(R (R Z6783 u28 28) u80 80),Z1375,Z1375⟩,(R u57 Z2509 57),(R Z4583 u60 60)⟩,⟨⟨(R Z593 u80 80),(R Z5658 u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1605 u127 127),(R Z6996 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2888,(R Z4839 u100 100)⟩,⟨⟨(R (R Z887 u2 2) u20 20),(R Z5840 u120 120),(R (R Z887 u2 2) u20 20),(R (R Z887 u2 2) u20 20)⟩,⟨Z1951,(R Z7333 u28 28),Z1951,Z1951⟩,Z3373,Z5015⟩,⟨⟨(R u7 Z1137 7),(R Z6338 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7657,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3824,(R Z5338 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5375,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1191,Z6482,Z1191,Z1191⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7747 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z4199⟩,⟨⟨(R u1 Z392 1),(R Z5563 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1435 84),(R Z6847 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2638 u52 52) u179 179),(R Z4739 u100 100)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z5705 u60 60) u100 100) u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1718,(R Z7118 u28 28),Z1718,Z1718⟩,(R u121 Z2963 121),Z4878⟩,⟨⟨(R u84 Z952 84),Z5978,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),(R (R Z7445 u28 28) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3446,(R (R Z5054 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5407 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z6574,Z1235,Z1235⟩,(R (R Z2346 u110 110) u125 125),(R Z4303 u120 120)⟩,⟨⟨(R u66 Z480 66),(R (R Z5597 u100 100) u127 127),(R u66 Z480 66),(R u66 Z480 66)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6894,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u117 Z2755 117),Z4793⟩,⟨⟨(R u7 Z720 7),Z5762,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1789 u43 43),Z7227,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u108 Z3116 108),Z4929⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6074,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2041,(R Z7524 u28 28),Z2041,Z2041⟩,Z3545,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5449 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1336 u94 94),(R Z6754 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z2451 u127 127),Z4431⟩,⟨⟨Z546,Z5632,Z546,Z546⟩,⟨Z1580,(R Z6940 u80 80),Z1580,Z1580⟩,Z2825,Z4820⟩,⟨⟨Z779,Z5817,Z779,Z779⟩,⟨(R u117 Z1905 117),Z7273,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3318,(R Z4977 u60 60)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6202,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7597,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3663,(R Z5296 u60 60)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5506 u60 60) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R Z6788 u80 80),Z1391,Z1391⟩,(R u121 (R u117 Z2538 117) 121),(R Z4643 u60 60)⟩,⟨⟨Z621,(R Z5666 u100 100),Z621,Z621⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7022,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z4846 u100 100) u120 120)⟩,⟨⟨(R u84 Z903 84),(R Z5846 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1962,Z7352,Z1962,Z1962⟩,Z3380,(R Z5020 u127 127)⟩,⟨⟨(R u7 Z1145 7),Z6366,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7691 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3868,Z5345⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22977 ok22977)
