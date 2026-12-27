import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33414 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026930672914726923) (lf 8191264186018032074788) (lf 90117)) (node (lf 15369412773) (lf 8265123224305089069100) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 1026932872340865100) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436039342) (lf 7453232278088559411208) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 106507) (lf 131951865233436) (lf 13154844740) (lf 106507)) (node (lf 130304007577741) (lf 8265096207105371308084) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1130496974085505032) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7453205258689818394636) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 119860189937736) (lf 130856782774366) (lf 1812127763)) (node (lf 29140480991253) (lf 1117009263874179126) (lf 29140480991253) (lf 29140480991253)) (node (lf 137453853434066) (lf 16845176858) (lf 137453853434066) (lf 137453853434066)) (node (lf 3227975) (lf 8781370836397368541204) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 1035913683047727132) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 8486457142587358347328) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616135) (lf 1130512370872401982) (lf 61029942616135) (lf 61029942616135)) (node (lf 954857684640038923) (lf 8191327228716233981974) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1204359) (lf 1008922873824018516) (lf 8781505954281794551846) (lf 1204359)) (node (lf 11208532105) (lf 9150666019036560490540) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1071957875511640072) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 12080037940) (lf 999917876880851032) (lf 112711552868493)) (node (lf 7449600047) (lf 9150593965840568942644) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547396) (lf 1130494775330652172) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162383) (lf 828759097855049740) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626131) (lf 126458065109076) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 1117019159478976566) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195679) (lf 1130496975964553252) (lf 123710025195679) (lf 123710025195679)) (node (lf 1105931) (lf 96766955749396) (lf 1105931) (lf 1105931))) (node (node (lf 10625756950164884652048) (lf 8855464061865049227292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 1035933474525855808) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 16845979722) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 918833289358835764) (lf 1507354) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 2483134469) (lf 1035951068926492768) (lf 855785095679164458) (lf 2483134469)) (node (lf 58827026571307) (lf 8264979113515059462196) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982089117834) (lf 8855464095949909688410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 122054918258696) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 13690830902) (lf 999903577860980798) (lf 1187979)) (node (lf 62125695672337) (lf 1026922976333217846) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376022039) (lf 1130507970007253012) (lf 6376022039) (lf 6376022039)) (node (lf 3293467) (lf 891789699013197836) (lf 3293467) (lf 3293467))) (node (node (lf 86871553228934) (lf 15301689444) (lf 86871553228934) (lf 86871553228934)) (node (lf 137451504287914) (lf 8265042167208377647162) (lf 137451504287914) (lf 137451504287914)) (node (lf 15101313184) (lf 16845684774) (lf 15101313184) (lf 15101313184)) (node (lf 13691347020) (lf 9932963860) (lf 13691347020) (lf 13691347020))) (node (node (lf 1335331) (lf 837764092583657516) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 8486484168583169130568) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196226605860028488) (lf 6272523563778688778248) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 116557561364534) (lf 107762877497376) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 188423) (lf 131948912394251) (lf 108863462883376) (lf 188423)) (node (lf 1417261) (lf 8043681235024925491252) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 675616911664529420) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 126456320278586) (lf 130855172161606) (lf 1140957193)) (node (lf 16174817457) (lf 1008916274136809526) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930389) (lf 1130514567211335702) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 855765297221812244) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 8486276978811053899804) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935583390) (lf 1080966172667363386) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 1130507971886301232) (lf 1876069) (lf 1876069)) (node (lf 16644104312) (lf 8781442895090918227990) (lf 16644104312) (lf 16644104312))) (node (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1117002666804592712) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 675614717875765256) (lf 1957999) (lf 1957999)) (node (lf 102263910383674) (lf 828759099465662500) (lf 102263910383674) (lf 102263910383674))))) (node (node (node (node (lf 286727) (lf 954875280517398604) (lf 7305676356389798494246) (lf 286727)) (node (lf 125906229436549) (lf 9150566939844758159404) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 9150621000632472748108) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913457) (lf 7231889363602151653384) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155211) (lf 102266124582956) (lf 13289062470) (lf 1155211)) (node (lf 1062946280693907596) (lf 8855392017465150701620) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586627) (lf 1130512367248523272) (lf 6107586627) (lf 6107586627)) (node (lf 3293443) (lf 7010501415318493364236) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 13422641224) (lf 1071975465952804952) (lf 12013707411)) (node (lf 3557064724) (lf 1080983764853276726) (lf 3557064724) (lf 3557064724)) (node (lf 1826911) (lf 1130496975696117792) (lf 1826911) (lf 1826911)) (node (lf 3260747) (lf 6272640663966070390804) (lf 3260747) (lf 3260747))) (node (node (lf 6375596055) (lf 8412580074508629049372) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8412697187890150195264) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 138001460822078) (lf 61029808136231) (lf 61029808136231)) (node (lf 1035922481624170540) (lf 891800691847462938) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1335435) (lf 1117009264881107028) (lf 909818391173873702) (lf 1335435)) (node (lf 12416589989) (lf 954862082686631988) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 1035944469642133588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 104462731952136) (lf 2056437) (lf 2056437))) (node (node (lf 112711552966797) (lf 112162266251316) (lf 1071978769453793374) (lf 112711552966797)) (node (lf 16040468655) (lf 9150611980239078457396) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 1130511268005314572) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293455) (lf 792710507210866700) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 123159932829786) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261812) (lf 7379562422871689527354) (lf 136352328261812) (lf 136352328261812)) (node (lf 1008928926708908190) (lf 1130514568150859812) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 12080701492) (lf 891813891221798932) (lf 12080701492) (lf 12080701492))) (node (node (lf 106113677910173) (lf 1116978477548781596) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412161093) (lf 1116998268758081600) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 16846094424) (lf 66527500755045) (lf 66527500755045)) (node (lf 1008905281906409524) (lf 13288128538) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 10000343173) (lf 1117015860944044039) (lf 7305766430581369323562) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 7379562419573154644020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167988748) (lf 9150621008329054142554) (lf 5167988748) (lf 5167988748)) (node (lf 2007269) (lf 999873891047030792) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 15301640246) (lf 7969885260326791331908) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 1116994970222805046) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 16845537300) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 675621309711040532) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 131956831289446) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356211759) (lf 8486421110491804434490) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 1130534359494672422) (lf 6913040483) (lf 6913040483)) (node (lf 15033491552) (lf 855766396733440022) (lf 15033491552) (lf 15033491552))) (node (node (lf 3422904355) (lf 954857684640120876) (lf 3422904355) (lf 3422904355)) (node (lf 117111478853765) (lf 8486511190180933402696) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830516477995) (lf 5534689829625983565832) (lf 58830516477995) (lf 58830516477995)) (node (lf 126453166161974) (lf 122056528871456) (lf 126453166161974) (lf 126453166161974)))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 118759067680816) (lf 1237127)) (node (lf 26941055082509) (lf 900818888634728500) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1080989262411546724) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 765688905285713932) (lf 2056379) (lf 2056379))) (node (node (lf 3288473609) (lf 109964048269376) (lf 8781650087062056714310) (lf 3288473609)) (node (lf 1466419) (lf 954875276826345526) (lf 1466419) (lf 1466419)) (node (lf 123159866671304) (lf 1130534358420930582) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178801) (lf 9932324884) (lf 3178801) (lf 3178801))) (node (node (lf 17594132365324) (lf 6862999529118679597084) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581121) (lf 8043681241621995257920) (lf 1581121) (lf 1581121)) (node (lf 57181383442500) (lf 1130525564072607792) (lf 57181383442500) (lf 57181383442500)) (node (lf 810733704162213916) (lf 972878684648833046) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 55528894275589) (lf 8043681230626878980140) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007083520195) (lf 8486457149184428113996) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929839) (lf 891787497707880456) (lf 62129856929839) (lf 62129856929839)) (node (lf 918839886428602432) (lf 8191147092427720228900) (lf 918839886428602432) (lf 918839886428602432))))) (node (node (node (node (lf 548899) (lf 112157300195339) (lf 909828290939273254) (lf 548899)) (node (lf 10847144907794593103878) (lf 8486529189186280128556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 8486484175180238897236) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584153648) (lf 7010555456314998652936) (lf 7584153648) (lf 7584153648))) (node (node (lf 42334217707533) (lf 116559775957036) (lf 1071965575314260038) (lf 42334217707533)) (node (lf 3288719399) (lf 8486484157588052852788) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 738667311682322444) (lf 3227913) (lf 3227913))) (node (node (lf 945853788350218387) (lf 119860458373196) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1098979476296319124) (lf 1080987063388209206) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 794719) (lf 1130511269347491872) (lf 794719) (lf 794719)) (node (lf 3211625) (lf 6494019607249497178132) (lf 3211625) (lf 3211625))) (node (node (lf 12819095703) (lf 954848890023739420) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 9150566950839874437184) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 1130522266879852612) (lf 127008828350631) (lf 127008828350631)) (node (lf 1080958477897957420) (lf 765702099425329178) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1597603) (lf 1080983764853276683) (lf 8191327237512327004198) (lf 1597603)) (node (lf 828759099600830600) (lf 1035926877187260468) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113813212455107) (lf 9150666041026793046100) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056439) (lf 7453376393276635529224) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 125356405981236) (lf 108864402407486) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1116991671688314932) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109380) (lf 1130525561656688652) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162391) (lf 972878683977744396) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 131956025983066) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 8265006138411358617658) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 1130534359360454692) (lf 53332690018337) (lf 53332690018337)) (node (lf 1138742) (lf 101165002719252) (lf 1138742) (lf 1138742))) (node (node (lf 123705863938193) (lf 7527082324569524437036) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 918844282260521032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 1130525566756962392) (lf 66527500755017) (lf 66527500755017)) (node (lf 1080962875676033076) (lf 90170691190816) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 11074117765) (lf 125353654567012) (lf 111062083518506) (lf 11074117765)) (node (lf 102816082665643) (lf 8265006135112823734324) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 8486529217773582450784) (lf 112713566560397) (lf 112713566560397)) (node (lf 16645021926) (lf 6272559594774731063308) (lf 16645021926) (lf 16645021926))) (node (node (lf 1302663) (lf 16643981366) (lf 13154189380) (lf 1302663)) (node (lf 12953460911) (lf 981890277923356726) (lf 12953460911) (lf 12953460911)) (node (lf 6510288969) (lf 1130491477466808342) (lf 6510288969) (lf 6510288969)) (node (lf 3309861) (lf 82473304375316) (lf 3309861) (lf 3309861))) (node (node (lf 85231410240267290920763402) (lf 136355548954736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 8265123232001670463546) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459523) (lf 1130511270018580522) (lf 7181459523) (lf 7181459523)) (node (lf 15301959780) (lf 90170020102166) (lf 15301959780) (lf 15301959780))) (node (node (lf 12013838499) (lf 1080958476085542956) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 8486529204579442917448) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830449360938) (lf 675614712641273864) (lf 58830449360938) (lf 58830449360938)) (node (lf 864793392365174842) (lf 999887085186564128) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 1188959098322862084) (lf 109961632350236) (lf 8781650074967428808752) (lf 1188959098322862084)) (node (lf 26391299260428) (lf 8043699249423435006004) (lf 26391299260428) (lf 26391299260428)) (node (lf 14966972619) (lf 1117019159479009382) (lf 14966972619) (lf 14966972619)) (node (lf 7449862207) (lf 891789696731136012) (lf 7449862207) (lf 7449862207))) (node (node (lf 11879456909) (lf 123158187999296) (lf 13556842570) (lf 11879456909)) (node (lf 3959873587) (lf 112157300195382) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554312) (lf 138000118136858) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309873) (lf 6272613642368306118676) (lf 3309873) (lf 3309873))) (node (node (lf 10738704524) (lf 8412526031313100505116) (lf 10738704524) (lf 10738704524)) (node (lf 35738289045536) (lf 8043699256020504772672) (lf 35738289045536) (lf 35738289045536)) (node (lf 125909316706469) (lf 138001998348358) (lf 125909316706469) (lf 125909316706469)) (node (lf 900805696709787676) (lf 7305766419586253045782) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 12148056227) (lf 918828889097732140) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 8265123241897275113548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960551) (lf 6272631650169745866760) (lf 7449960551) (lf 7449960551)) (node (lf 1035933476740448320) (lf 972878685588357156) (lf 1035933476740448320) (lf 1035933476740448320))))) (node (node (node (node (lf 1204357) (lf 1117004866834595916) (lf 1071957877524906022) (lf 1204357)) (node (lf 15503581351) (lf 8855473077860397006892) (lf 15503581351) (lf 15503581351)) (node (lf 110514207752328) (lf 8412724220483030745172) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507124990128) (lf 855785093397463048) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81000833945388945089052676) (lf 126455380754476) (lf 14497022040) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 8412724202890844700724) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1130485979237498892) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 7010528436916257636364) (lf 3195149) (lf 3195149))) (node (node (lf 29139004465157) (lf 136353133035596) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307581975) (lf 1080989262411497526) (lf 34638307581975) (lf 34638307581975)) (node (lf 778331) (lf 1130525562998865952) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 93468420816916) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 8412724189696705167388) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8855446067257749012544) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 16845946950) (lf 135805189808295) (lf 135805189808295)) (node (lf 837768496066019380) (lf 792726996127137818) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 1409359877) (lf 1117012562409111563) (lf 7010555475006696325162) (lf 1409359877)) (node (lf 101166882275464) (lf 7084387492795500675124) (lf 101166882275464) (lf 101166882275464)) (node (lf 8043708269824413548682) (lf 8855446081551400173658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 891787499989942280) (lf 2056419) (lf 2056419))) (node (node (lf 647175) (lf 136351522422836) (lf 8781541996272953114686) (lf 647175)) (node (lf 1450033) (lf 918836583665713206) (lf 1450033) (lf 1450033)) (node (lf 1098997070629994644) (lf 1130491477332590612) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162395) (lf 8191210129628363997196) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 15033253984) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 8855301948771138011194) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510280736) (lf 1130507971215212582) (lf 6510280736) (lf 6510280736)) (node (lf 12886040640) (lf 111060607123476) (lf 12886040640) (lf 12886040640))) (node (node (lf 1008894837821505680) (lf 8412526040109193527340) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571876035) (lf 8412670170690432434248) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642313) (lf 5534653800828964536328) (lf 66528037642313) (lf 66528037642313)) (node (lf 102263909990454) (lf 93469226123296) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 13221798021) (lf 1117018061242564708) (lf 12349472816) (lf 13221798021)) (node (lf 783720904639398026) (lf 8855301945472603127860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713499443340) (lf 8855473106447699329120) (lf 112713499443340) (lf 112713499443340)) (node (lf 991320) (lf 7453151215494289850380) (lf 991320) (lf 991320))) (node (node (lf 1695903) (lf 116560715481146) (lf 8781560015069509140550) (lf 1695903)) (node (lf 16174686381) (lf 105560230330422) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769429) (lf 1130500273559961622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 747678904554307604) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 1008908578226700346) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (node (lf 868363) (lf 8781397859094644441110) (lf 868363) (lf 868363))) (node (node (lf 15235080355) (lf 9150422824656682041388) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 1035937872572366920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 7453160220494521352200) (lf 15906676941) (lf 15906676941)) (node (lf 981886982408585274) (lf 7010528450110397169700) (lf 981886982408585274) (lf 981886982408585274)))) (node (node (node (lf 13490004101) (lf 123155772080156) (lf 972881985465417790) (lf 13490004101)) (node (lf 95119232770189) (lf 918833287144243252) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1130485978969063432) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 6272613637970259607564) (lf 3162371) (lf 3162371))) (node (node (lf 792721505079361672) (lf 131954281152576) (lf 122060286967896) (lf 792721505079361672)) (node (lf 12550824099) (lf 1026937269984591926) (lf 12550824099) (lf 12550824099)) (node (lf 51683154083914) (lf 138001997414426) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178821) (lf 7453205263087864905748) (lf 3178821) (lf 3178821))) (node (node (lf 2214846491) (lf 954848888547098652) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 918839884214009920) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099004218327990436) (lf 138003608961118) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 85771235967004) (lf 882787997316579350) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 12148121765) (lf 8412670155297269645356) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 1008918473831350348) (lf 1646665) (lf 1646665)) (node (lf 132507192058031) (lf 8191093033839028895752) (lf 132507192058031) (lf 132507192058031)) (node (lf 918844284475113544) (lf 107763145932836) (lf 918844284475113544) (lf 918844284475113544)))))) (node (node (node (node (node (lf 155653) (lf 1035937874518523976) (lf 11006705700) (lf 155653)) (node (lf 15369281669) (lf 8486484153190006341676) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 8855464088253328293964) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317645164718) (lf 8781397851398063046664) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 221195) (lf 136349911810076) (lf 972885284000301124) (lf 221195)) (node (lf 130303739076749) (lf 8412670159695316156468) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 1130500272620437512) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 87970325725196) (lf 3252619) (lf 3252619))) (node (node (lf 3422773267) (lf 123158724870216) (lf 15972810856) (lf 3422773267)) (node (lf 3557179428) (lf 1008926169741606966) (lf 3557179428) (lf 3557179428)) (node (lf 137453853434058) (lf 138004682096666) (lf 137453853434058) (lf 137453853434058)) (node (lf 3293511) (lf 6272631656766815633428) (lf 3293511) (lf 3293511))) (node (node (lf 4228112411) (lf 85769020948508) (lf 4228112411) (lf 4228112411)) (node (lf 869299194036617376) (lf 954868681233039424) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103)) (node (lf 954857688331354156) (lf 765699900402040858) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1335431) (lf 1008922871206674443) (lf 7453376409769309945894) (lf 1335431)) (node (lf 12416589991) (lf 837768490630168628) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 1026937270387376212) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 7231979435594699227144) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 102266661453876) (lf 118759604682840) (lf 95118293049477)) (node (lf 11879702699) (lf 8486529193584326639668) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 1130496974353940492) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211535) (lf 7010555458514021908492) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670547) (lf 14227947604) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184565) (lf 131948912394294) (lf 136902151184565) (lf 136902151184565)) (node (lf 123160269373646) (lf 1130500274499485732) (lf 123160269373646) (lf 123160269373646)) (node (lf 136348770959367) (lf 8781442893991406600212) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 87046201075363972919820304) (lf 1035913683316555804) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 8855473088855513284672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 1130525565817438282) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 954862086109429812) (lf 118759604551706) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 4630618117) (lf 123154362876000) (lf 891813892698193962) (lf 4630618117)) (node (lf 58827831877675) (lf 8412553066105004310580) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 9127657480) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 14227767350) (lf 8781650082664010203198) (lf 1187975)) (node (lf 62126769446929) (lf 1035930175722176566) (lf 62126769446929) (lf 62126769446929)) (node (lf 5570617367) (lf 1130511268542185492) (lf 5570617367) (lf 5570617367)) (node (lf 3178785) (lf 9396092940) (lf 3178785) (lf 3178785))) (node (node (lf 10134634630) (lf 131956697071716) (lf 10134634630) (lf 10134634630)) (node (lf 1564735) (lf 8412616119798322495546) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 1130522264866586662) (lf 123709958062240) (lf 123709958062240)) (node (lf 14228185172) (lf 130851816718356) (lf 14228185172) (lf 14228185172))) (node (node (lf 2617548835) (lf 864785690750533676) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 981894677043822664) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076801099) (lf 6493884492663606050824) (lf 61030076801099) (lf 61030076801099)) (node (lf 119856096297014) (lf 108862389141536) (lf 119856096297014) (lf 119856096297014)))) (node (node (node (lf 319495) (lf 131950724382826) (lf 8191246178216592326704) (lf 319495)) (node (lf 26941055131685) (lf 8265042163909842763828) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1035953265735155812) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521802424) (lf 82472767504396) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214731789) (lf 12483117114) (lf 8191327255104513048646) (lf 2214731789)) (node (lf 16174686353) (lf 1026930672914726966) (lf 16174686353) (lf 16174686353)) (node (lf 136903762026697) (lf 16845553686) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195179) (lf 882786895388688404) (lf 3195179) (lf 3195179))) (node (node (lf 17594132414484) (lf 774704904928591900) (lf 17594132414484) (lf 17594132414484)) (node (lf 864796144299262110) (lf 1116994970223198266) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139264549) (lf 1130512369932877872) (lf 57731139264549) (lf 57731139264549)) (node (lf 16643981323) (lf 855785094336987158) (lf 16643981323) (lf 16643981323))) (node (node (lf 29140078338083) (lf 864785693569187884) (lf 29140078338083) (lf 29140078338083)) (node (lf 6912811079) (lf 9150666034429723279432) (lf 6912811079) (lf 6912811079)) (node (lf 62129856929895) (lf 720650709317664776) (lf 62129856929895) (lf 62129856929895)) (node (lf 1080966174479351866) (lf 7010555471708161441828) (lf 1080966174479351866) (lf 1080966174479351866))))) (node (node (node (node (lf 548871) (lf 1026932871938015243) (lf 8781415882289246978086) (lf 548871)) (node (lf 8412526040113556504708) (lf 1008900881645305900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 1117004865827848268) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584202856) (lf 7305676339897124077576) (lf 7584202856) (lf 7584202856))) (node (node (lf 1400971) (lf 105564659515436) (lf 972886383511928902) (lf 1400971)) (node (lf 1062944631225090188) (lf 9150539922645040398388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 1130514566271811592) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 131954818023496) (lf 1071978764487688286) (lf 14161191059)) (node (lf 99517816152213) (lf 1117012562409111606) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338139) (lf 1130500274231050272) (lf 6510338139) (lf 6510338139)) (node (lf 3342667) (lf 7305658332095684329492) (lf 3342667) (lf 3342667))) (node (node (lf 10805829783) (lf 8486403079600620503068) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 8486484164185122619456) (lf 5033746499) (lf 5033746499)) (node (lf 495453140528414790) (lf 1130534361105285182) (lf 495453140528414790) (lf 495453140528414790)) (node (lf 94565113888779) (lf 909815090625380378) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1597579) (lf 1026940571136852058) (lf 8781559997477323096102) (lf 1597579)) (node (lf 11879620745) (lf 981883680853508148) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 9150621005030519259220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 8191210127429340741640) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 116560312827956) (lf 130854232637544) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 8855473082258443518004) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 1130512367516958732) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326223) (lf 855785093665898508) (lf 3326223) (lf 3326223))) (node (node (lf 117110136348821) (lf 125358956118106) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 7527136375461634375738) (lf 1531963) (lf 1531963)) (node (lf 123160269275294) (lf 16845668388) (lf 123160269275294) (lf 123160269275294)) (node (lf 12080021515) (lf 909828289731313684) (lf 12080021515) (lf 12080021515))) (node (node (lf 123705863954589) (lf 810742494550982700) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505183301) (lf 7822338331533634011208) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 16846143582) (lf 57731273498697) (lf 57731273498697)) (node (lf 1026919680415924276) (lf 14898937882) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 7453340383171314171946) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 7527136372163099492404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336164282380) (lf 1080983764853407834) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007253) (lf 5534689831825006821388) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 15435874358) (lf 111063828348996) (lf 1302667)) (node (lf 11216124835161333678096) (lf 900825483422728246) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288981) (lf 1130525562193559572) (lf 6510288981) (lf 6510288981)) (node (lf 3178789) (lf 5903633724897170210836) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211743) (lf 8265096210403906191418) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939)) (node (lf 15033524320) (lf 7010483406417541988374) (lf 15033524320) (lf 15033524320))) (node (node (lf 6644129827) (lf 981879282806997036) (lf 6644129827) (lf 6644129827)) (node (lf 125907571875973) (lf 1008916274808094792) (lf 125907571875973) (lf 125907571875973)) (node (lf 60480320979018) (lf 666607513386516488) (lf 60480320979018) (lf 60480320979018)) (node (lf 9329000502) (lf 10738270240) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 11812012080) (lf 1368199)) (node (lf 26391299309604) (lf 8855337974269622157364) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731143) (lf 1117018059967381604) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 792710503452590092) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 112163071557696) (lf 1071965570348154950) (lf 3288604689)) (node (lf 3691421747) (lf 1008918473160097846) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007636) (lf 137999446966298) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211569) (lf 81370839990292) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 7084360458003596869660) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 8265042170506912530496) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442468) (lf 138000521297968) (lf 57181383442468) (lf 57181383442468)) (node (lf 85771235541020) (lf 999900282413105174) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 10773132750418740527108) (lf 8265042159511796252716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486189767) (lf 954875278302806092) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211047) (lf 909801896485797896) (lf 7584211047) (lf 7584211047)) (node (lf 981890277923356679) (lf 792723701350400036) (lf 981890277923356679) (lf 981890277923356679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159515033676) (lf 12349390886) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1026915280154820652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502109321) (lf 981901274113589332) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192107185) (lf 7305703361494888349704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42333143932933) (lf 119858310889516) (lf 13557497930) (lf 42333143932933)) (node (lf 4228259887) (lf 981883681927544884) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 137997836943368) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 91268860657676) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 123158993305676) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 1117015860944044086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338127) (lf 1130512368859136032) (lf 6510338127) (lf 6510338127)) (node (lf 3228009) (lf 828755799856988180) (lf 3228009) (lf 3228009))) (node (node (lf 14966579351) (lf 8855392004271011168284) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 1130525565414785092) (lf 135805726941383) (lf 135805726941383)) (node (lf 1116987274648551468) (lf 792723697592205338) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 7158066364012550996100) (lf 1080983766665396314) (lf 999890383721447462) (lf 7158066364012550996100)) (node (lf 101166882275492) (lf 98963160481844) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416455883) (lf 8412724223781565628506) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 108860778528776) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 126455917625396) (lf 7969885257028256448574) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 9150666023434607001652) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109332) (lf 1130534357749841932) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227927) (lf 101164465848332) (lf 3227927) (lf 3227927))) (node (node (lf 954862087519248530) (lf 136354072559706) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34088820293674) (lf 8412580091001303466042) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510329944) (lf 1130496976098770982) (lf 6510329944) (lf 6510329944)) (node (lf 12482723851) (lf 104463537258516) (lf 12482723851) (lf 12482723851))) (node (node (lf 123708011454621) (lf 7822230229749414133804) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115941660810297348) (lf 8855355999663247949896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 1130534363252768862) (lf 66528037642341) (lf 66528037642341)) (node (lf 1080962875944468532) (lf 738678306798600224) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 13221601413) (lf 1080989262411497483) (lf 122057199960106) (lf 13221601413)) (node (lf 102815948431523) (lf 8412580087702768582708) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 1026943867457142880) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 105565599039546) (lf 111063962566726) (lf 1433735)) (node (lf 16174686383) (lf 1008911876090232886) (lf 16174686383) (lf 16174686383)) (node (lf 8120967257) (lf 1130493676490096662) (lf 8120967257) (lf 8120967257)) (node (lf 3326245) (lf 675621314945531924) (lf 3326245) (lf 3326245))) (node (node (lf 85232590831888008332066826) (lf 6641602571436743295004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 8486484160886587736122) (lf 4228341815) (lf 4228341815)) (node (lf 7181459491) (lf 1130512369530224682) (lf 7181459491) (lf 7181459491)) (node (lf 15436144742) (lf 8781388851895389683734) (lf 15436144742) (lf 15436144742))) (node (node (lf 15235063971) (lf 1116987273641377836) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1026930673317609544) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177957) (lf 7010438362724686807048) (lf 16175177957) (lf 16175177957)) (node (lf 900822189115768890) (lf 828753601907441700) (lf 900822189115768890) (lf 900822189115768890)))) (node (node (node (lf 9740205138888510980100) (lf 112160655638556) (lf 891817192172601406) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 8265060178308352278580) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 9150666050922397696102) (lf 16040714443) (lf 16040714443)) (node (lf 901214) (lf 909804095509053452) (lf 901214) (lf 901214))) (node (node (lf 10805715081) (lf 125357211287616) (lf 8191327257303536304202) (lf 10805715081)) (node (lf 12550840499) (lf 1117004865827602486) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 138000520839194) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 7010483405318030360596) (lf 3244351) (lf 3244351))) (node (node (lf 10537304204) (lf 810733701947621404) (lf 10537304204) (lf 10537304204)) (node (lf 4362469408) (lf 8265060184905422045248) (lf 4362469408) (lf 4362469408)) (node (lf 130307497435301) (lf 138002266783818) (lf 130307497435301) (lf 130307497435301)) (node (lf 954848892238331932) (lf 7969849206241004863510) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 15369281699) (lf 9150503889449974857772) (lf 15369281699) (lf 15369281699)) (node (lf 1035937878814244998) (lf 9150566957436944203852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960527) (lf 6493992579054663139336) (lf 7449960527) (lf 7449960527)) (node (lf 105562445267008) (lf 7305766427282834440228) (lf 105562445267008) (lf 105562445267008))))) (node (node (node (node (lf 1335429) (lf 1117004867103031372) (lf 7305766428382346068006) (lf 1335429)) (node (lf 1035923583015338118) (lf 9150620983040286703660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 8486511196778003169364) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175186096) (lf 891813890416492552) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000834017446539126980612) (lf 11543593004) (lf 14899675230) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 8486511179185817124916) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369429) (lf 137998104739852) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 7305676342096147333132) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 119860995244116) (lf 46732801187861) (lf 46732801187861)) (node (lf 34088551858214) (lf 1117018059967332406) (lf 34088551858214) (lf 34088551858214)) (node (lf 6376087631) (lf 137999447556128) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 828759098391920660) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 1008892085552283676) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 9150593972437638709312) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 1130525565549002822) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 864790093830291508) (lf 855777391849848858) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 2483101701) (lf 1117012563684425818) (lf 7305703380186586021930) (lf 2483101701)) (node (lf 101166882259080) (lf 7379535397975390371892) (lf 101166882259080) (lf 101166882259080)) (node (lf 927853687049044106) (lf 9150593986731289870426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 8781541966586139164680) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 12482723894) (lf 12751536190) (lf 385055)) (node (lf 35737416622125) (lf 954865381221548086) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376071239) (lf 1130493676355878932) (lf 6376071239) (lf 6376071239)) (node (lf 3195163) (lf 855760901994168332) (lf 3195163) (lf 3195163))) (node (node (lf 3691241495) (lf 131956428636256) (lf 3691241495) (lf 3691241495)) (node (lf 1126004372998078634) (lf 9150449853951027707962) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179297) (lf 1130511269750145062) (lf 123710025179297) (lf 123710025179297)) (node (lf 13422878792) (lf 7969903248337021779988) (lf 13422878792) (lf 13422878792))) (node (node (lf 1008911880453079196) (lf 8486313016404165951532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747289283) (lf 8486457146985404858440) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282160193960349040712) (lf 630578716367486984) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 105562444922934) (lf 96767761055776) (lf 105562444922934) (lf 105562444922934)))) (node (node (node (lf 7231862348606289805445) (lf 126453166194790) (lf 972878686393663536) (lf 7231862348606289805445)) (node (lf 837765199746654346) (lf 9150449850652492824628) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129756131049612) (lf 9150621011627589025888) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905775325369) (lf 81373255860236) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695919) (lf 119859250413626) (lf 118760544075846) (lf 1695919)) (node (lf 132504104607917) (lf 1116998268757737526) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 138001058545686) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 765693303332225044) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 7822194192156302082076) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 8855464078357723643962) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 138000118644778) (lf 15504007363) (lf 15504007363)) (node (lf 1138794) (lf 7305703369191469744150) (lf 1138794) (lf 1138794))) (node (node (lf 12013887651) (lf 7379562415175108132908) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 8855473093253559795784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676909) (lf 82472499068936) (lf 15906676909) (lf 15906676909)) (node (lf 981886982677020730) (lf 7305676355290286866468) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 13490069641) (lf 125354795368476) (lf 999903583229689918) (lf 13490069641)) (node (lf 130303739125925) (lf 8855355988668131672116) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770998051014) (lf 137997836304392) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3187075) (lf 7010483400919983849484) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 136352327729216) (lf 14496366680) (lf 1204243)) (node (lf 12550824083) (lf 1035944469373550646) (lf 12550824083) (lf 12550824083)) (node (lf 51683154083866) (lf 138002265882650) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195205) (lf 87970862596116) (lf 3195205) (lf 3195205))) (node (node (lf 2214846487) (lf 981870486713974812) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 9150503900445091135552) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074083391570215076) (lf 16845832296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1080949681804935196) (lf 108861718052886) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 11611185285) (lf 8486457131592242069548) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 8855446073854818779212) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436235982) (lf 6272640657369000624136) (lf 131957436235982) (lf 131957436235982)) (node (lf 981894678989979720) (lf 108862657576996) (lf 981894678989979720) (lf 981894678989979720)))))) (node (node (node (node (node (lf 286725) (lf 109960223342664) (lf 8191327236412815376420) (lf 286725)) (node (lf 125906229502117) (lf 981879283881033772) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 9150611993433217990732) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407076245678) (lf 6494019600652427411464) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 352267) (lf 98967589650476) (lf 107764488405060) (lf 352267)) (node (lf 792728653582860428) (lf 8486457135990288580660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 138001058430984) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 720652913172807692) (lf 3260675) (lf 3260675))) (node (node (lf 5570256915) (lf 125357748158536) (lf 999917871512141912) (lf 5570256915)) (node (lf 3557179412) (lf 1035947767908483126) (lf 3557179412) (lf 3557179412)) (node (lf 137453652033738) (lf 1130493677161185312) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195211) (lf 7453223277486374420500) (lf 3195211) (lf 3195211))) (node (node (lf 6375596059) (lf 1080949679992520732) (lf 6375596059) (lf 6375596059)) (node (lf 106115221553312) (lf 9150539929242110165056) (lf 106115221553312) (lf 106115221553312)) (node (lf 57731273252903) (lf 16845881406) (lf 57731273252903) (lf 57731273252903)) (node (lf 981879286095626284) (lf 855771894291628058) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1597575) (lf 1026937269984591883) (lf 108862791794726) (lf 1597575)) (node (lf 11879637129) (lf 864790088797044788) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 8855464092651374805076) (lf 58829979639883) (lf 58829979639883)) (node (lf 6577340466) (lf 7305766411889671651336) (lf 6577340466) (lf 6577340466))) (node (node (lf 112710479093893) (lf 105565196386356) (lf 1071975470918910040) (lf 112710479093893)) (node (lf 11879702695) (lf 1026919678201331764) (lf 11879702695) (lf 11879702695)) (node (lf 46734747664404) (lf 1130500272888872972) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244303) (lf 7305703363693911605260) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283283) (lf 131955623329876) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 136347495776310) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 1130507971080994852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 10470121500) (lf 855785094202769428) (lf 10470121500) (lf 10470121500))) (node (node (lf 10625756967207516225552) (lf 8855473069064303984668) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 9150620994035402981440) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 138002266128458) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 981883684142137396) (lf 891817184522125338) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 4630814725) (lf 123154631311456) (lf 972878685991010346) (lf 4630814725)) (node (lf 58827831894059) (lf 8486340042399976734772) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 1035947768177016922) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 8191327221019652587528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 14630469686) (lf 1071961172301643838) (lf 1302673)) (node (lf 11215908654132681342992) (lf 102261695397942) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375923735) (lf 1130512368053829652) (lf 6375923735) (lf 6375923735)) (node (lf 3211553) (lf 130851279847436) (lf 3211553) (lf 3211553))) (node (node (lf 10604437638) (lf 136354743648356) (lf 10604437638) (lf 10604437638)) (node (lf 35738356244535) (lf 8486403096093294919738) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264032) (lf 1130525563401519142) (lf 15101264032) (lf 15101264032)) (node (lf 14228217940) (lf 720658405899059222) (lf 14228217940) (lf 14228217940))) (node (node (lf 2885984291) (lf 900814488306368556) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342661) (lf 8855419050058031251528) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030076801067) (lf 7010393326728413020168) (lf 61030076801067) (lf 61030076801067)) (node (lf 125351036895239) (lf 891800694129475616) (lf 125351036895239) (lf 125351036895239)))) (node (node (node (lf 581639) (lf 136348770959466) (lf 891809490222497840) (lf 581639)) (node (lf 26941055131661) (lf 8412616116499787612212) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 8855473108646722584676) (lf 6375989323) (lf 6375989323)) (node (lf 136905573990584) (lf 738667307118837772) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3288473613) (lf 131953878499386) (lf 972886378143219782) (lf 3288473613)) (node (lf 132504104607889) (lf 109958276907062) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930377) (lf 1130525562327777302) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244331) (lf 891794094777647124) (lf 3244331) (lf 3244331))) (node (node (lf 17594132414476) (lf 8855211860285916020764) (lf 17594132414476) (lf 17594132414476)) (node (lf 105565935485086) (lf 9150666026733141884986) (lf 105565935485086) (lf 105565935485086)) (node (lf 55531981545509) (lf 1130514568956166192) (lf 55531981545509) (lf 55531981545509)) (node (lf 16644137080) (lf 909828289865531414) (lf 16644137080) (lf 16644137080))) (node (node (lf 29140078338053) (lf 9150449846254446313516) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 8265096220299510841420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211051) (lf 855758700152045576) (lf 7584211051) (lf 7584211051)) (node (lf 1116994971498381370) (lf 7305703376888051138596) (lf 1116994971498381370) (lf 1116994971498381370))))) (node (node (node (node (lf 286739) (lf 1026932874555457612) (lf 855785095410728998) (lf 286739)) (node (lf 1368103) (lf 8855446056262632734764) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 9150666036628746534988) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129789796400) (lf 7453250292487068925960) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1663115) (lf 109962706092076) (lf 999907981276201030) (lf 1663115)) (node (lf 1062946280693858444) (lf 8265123228703135580212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 16845438984) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 7453223273088327909388) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 136352864600136) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1026943867054456886) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338139) (lf 138001058627616) (lf 6510338139) (lf 6510338139)) (node (lf 3318163) (lf 91269397528596) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 918820093004709916) (lf 12819112095) (lf 12819112095)) (node (lf 5570650179) (lf 981890278997311552) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526599) (lf 1130514570298343492) (lf 131407143526599) (lf 131407143526599)) (node (lf 94567328989228) (lf 10737680410) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1335443) (lf 1035947770391609434) (lf 11140923430) (lf 1335443)) (node (lf 12416491657) (lf 1008905279020384308) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385855918090) (lf 1080980466318524500) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 8781505937789120135176) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 119858847760436) (lf 107764890763326) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 9150620987438333214772) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1130514566540247052) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 891813890684928012) (lf 3195157) (lf 3195157))) (node (node (lf 117110136283269) (lf 126458467762266) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576115739) (lf 7822284280641524072506) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610177917086) (lf 1130525563267301412) (lf 122610177917086) (lf 122610177917086)) (node (lf 12080734260) (lf 12349243412) (lf 12080734260) (lf 12080734260))) (node (node (lf 123708011454623) (lf 7084360466799689891884) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 8043699260418551283784) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 2056296) (lf 66528037642343) (lf 66528037642343)) (node (lf 1035926879670681652) (lf 851994) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 13221568645) (lf 1117015860944044043) (lf 8781505956480817807402) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 7822284277342989189172) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167939596) (lf 1117012562409242714) (lf 5167939596) (lf 5167939596)) (node (lf 2007221) (lf 666609712409772044) (lf 2007221) (lf 2007221))) (node (node (lf 1433739) (lf 868406) (lf 118760409858116) (lf 1433739)) (node (lf 11879702701) (lf 918839882200645686) (lf 11879702701) (lf 11879702701)) (node (lf 5973385289) (lf 1130534358286712852) (lf 5973385289) (lf 5973385289)) (node (lf 3195173) (lf 6272568606372032331796) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 16107044970) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592311) (lf 954865382698156090) (lf 4362592311) (lf 4362592311)) (node (lf 6778806339) (lf 138001058709546) (lf 6778806339) (lf 6778806339)) (node (lf 15301927012) (lf 6493992586751244533782) (lf 15301927012) (lf 15301927012))) (node (node (lf 11208532131) (lf 1008900880973873196) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 8855446071655795523656) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320978986) (lf 5903624711100845686792) (lf 60480320978986) (lf 60480320978986)) (node (lf 131950724382774) (lf 130852622024736) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 1630343) (lf 10469425180) (lf 130853695766576) (lf 1630343)) (node (lf 26391299309580) (lf 9150485879449511854132) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449862223) (lf 9150666049822886068324) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 855760899175301132) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 116561118134336) (lf 118760812511306) (lf 9731940489)) (node (lf 3959857203) (lf 1026932871938015286) (lf 3959857203) (lf 3959857203)) (node (lf 136354006204616) (lf 137999715434522) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244337) (lf 1071938082556821524) (lf 3244337) (lf 3244337))) (node (node (lf 87971467526284) (lf 7822230220953321111580) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362584112) (lf 9150485886046581620800) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 1130534360165761072) (lf 55531914428452) (lf 55531914428452)) (node (lf 837755301926486044) (lf 101165136936982) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10773348923200854310916) (lf 900814490588217388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486173379) (lf 8855392030659290234956) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856897103) (lf 9127018504) (lf 62129856897103) (lf 62129856897103)) (node (lf 981890281211904064) (lf 855785095276511268) (lf 981890281211904064) (lf 981890281211904064))))) (node (node (node (node (lf 1106053) (lf 1080976068271767563) (lf 972878685722574886) (lf 1106053)) (node (lf 10847144912193109417990) (lf 9150611975841031946284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118760746303684) (lf 8855419056655101018196) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175186156) (lf 96766150443016) (lf 16175186156) (lf 16175186156))) (node (node (lf 42334217805837) (lf 123156845821996) (lf 972888582535184458) (lf 42334217805837)) (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1130534357481406472) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 6494019602851450667020) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 125358016593996) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296204436) (lf 1035953265466703926) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338079) (lf 1130514567882424352) (lf 6510338079) (lf 6510338079)) (node (lf 3309929) (lf 7010528441314304147476) (lf 3309929) (lf 3309929))) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8486511185782886891584) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 1130514570432561222) (lf 135805726941351) (lf 135805726941351)) (node (lf 1116987274916986924) (lf 765703198936973338) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1089541) (lf 1117012562409111559) (lf 8781650069469870669862) (lf 1089541)) (node (lf 96768164659336) (lf 1080962874132054068) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410282221763) (lf 8486511200076538052698) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 7969885227341442498568) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 12080463924) (lf 8191246185913173721150) (lf 385041)) (node (lf 16040583343) (lf 864793387331960886) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 1130485979774369812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277079) (lf 7231979437793722482700) (lf 3277079) (lf 3277079))) (node (node (lf 954862087049461892) (lf 125359358771296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34088820293658) (lf 8486367067296275890234) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332622901280) (lf 1130500274633703462) (lf 53332622901280) (lf 53332622901280)) (node (lf 12483387450) (lf 107762072190996) (lf 12483387450) (lf 12483387450))) (node (node (lf 123708011454609) (lf 8043591158634331406380) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713432342723) (lf 8043735289215570313288) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454227529) (lf 138004682096744) (lf 62129454227529) (lf 62129454227529)) (node (lf 1116991672695062580) (lf 91270202834976) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 11074183301) (lf 1080989264223535204) (lf 8191327239711350259754) (lf 11074183301)) (node (lf 102816082649251) (lf 8486367063997741006900) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886822541) (lf 9150612004428334268512) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121024600) (lf 7010429357724455305228) (lf 8121024600) (lf 8121024600))) (node (node (lf 1695879) (lf 109963645616186) (lf 8191264204709729747014) (lf 1695879)) (node (lf 132504104607919) (lf 1026926274868150326) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901705) (lf 1130494776001740822) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 720657306387431444) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 774704901438930972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309039) (lf 981886980462428218) (lf 4228309039) (lf 4228309039)) (node (lf 15504023779) (lf 1130514568553513002) (lf 15504023779) (lf 15504023779)) (node (lf 15435874315) (lf 6494001593950499291158) (lf 15435874315) (lf 15435874315))) (node (node (lf 11476983971) (lf 7084387488397454164012) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 8855464086054305038408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175177933) (lf 7231799291609604079624) (lf 16175177933) (lf 16175177933)) (node (lf 900822189384204346) (lf 91270471270436) (lf 900822189384204346) (lf 900822189384204346)))) (node (node (node (lf 9740205138888510980100) (lf 116558702215196) (lf 909831590682116158) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 8412634130898297126964) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1117024657037197418) (lf 14966972615) (lf 14966972615)) (node (lf 901182) (lf 76972793479180) (lf 901182) (lf 901182))) (node (node (lf 11879456905) (lf 126456722931776) (lf 8781650089261079969866) (lf 11879456905)) (node (lf 12148170915) (lf 981901273039798326) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 16845832218) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309887) (lf 7231844334202947633172) (lf 3309887) (lf 3309887))) (node (node (lf 87971467526284) (lf 900805692213346332) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691389105) (lf 8412634137495366893632) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260036) (lf 2056376) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1026906486276390940) (lf 8191210135125922136086) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 125905692565667) (lf 8043735273822407524396) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 8412724216084984234060) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449960495) (lf 7305649318299359805448) (lf 7449960495) (lf 7449960495)) (node (lf 1116998270033264704) (lf 7453340379872779288612) (lf 1116998270033264704) (lf 1116998270033264704))))) (node (node (node (node (lf 1597573) (lf 981901276328181844) (lf 8191210143922015158310) (lf 1597573)) (node (lf 11879637157) (lf 1080958476085968940) (lf 11879637157) (lf 11879637157)) (node (lf 118760746303624) (lf 1008922871877861460) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175169712) (lf 12349145096) (lf 16175169712) (lf 16175169712))) (node (node (lf 81000834017453136398098442) (lf 131952938975276) (lf 1507432) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 1008905279691817012) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 1130491476795719692) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260685) (lf 7453250294686092181516) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (node (lf 34088551858198) (lf 126450951569462) (lf 34088551858198) (lf 34088551858198)) (node (lf 778319) (lf 1130534359092019232) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 7010555462912068419604) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293649) (lf 8486529180390187106332) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1026926275271098432) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 138001997692998) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 900818890580885556) (lf 909820588183601178) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 4630585349) (lf 1026943869403299936) (lf 7453277332776530870314) (lf 4630585349)) (node (lf 1400875) (lf 7822257255745224917044) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 8486529214475047567450) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 111059801817096) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 12885426230) (lf 130854635290686) (lf 647215)) (node (lf 35737416605713) (lf 981886979388424246) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376071191) (lf 1130494775867523092) (lf 6376071191) (lf 6376071191)) (node (lf 3244315) (lf 108861046964236) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856606773254) (lf 136354475212896) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 137451705688242) (lf 7822320309438543102010) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101313240) (lf 1130512369261789222) (lf 15101313240) (lf 15101313240)) (node (lf 13422911560) (lf 118757188632596) (lf 13422911560) (lf 13422911560))) (node (node (lf 1008911880453079184) (lf 810742498040643628) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 954873079279550536) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196222757368004680) (lf 5903588682303826657288) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 109960223064118) (lf 792721502327144480) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 1105927) (lf 1080990363735162982) (lf 101166881767472) (lf 1105927)) (node (lf 837764100167843978) (lf 7527172400960118521908) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062962225558880396) (lf 1080987063388291168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905708437720) (lf 666609717644263436) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7600842271574581133446) (lf 123157785346106) (lf 122059079008326) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 918844280247222326) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769417) (lf 1130507970141470742) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 792714901499101204) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 8264916049926136627228) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 1035930175990972474) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331)) (node (lf 16107044875) (lf 96767089967126) (lf 16107044875) (lf 16107044875))) (node (node (lf 15235113123) (lf 7822284272944942678060) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 9150620998433449492552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906480301) (lf 7969669054559328321544) (lf 15906480301) (lf 15906480301)) (node (lf 1026922978950807610) (lf 7453250307880231714852) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 900799099506311300) (lf 126454307012636) (lf 104465953521726) (lf 900799099506311300)) (node (lf 130303739125901) (lf 9150503893848021368884) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7231844329804901122060) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 112163608428616) (lf 130856380121176) (lf 1543675923)) (node (lf 837768498751226002) (lf 116555346772022) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 50033282596890) (lf 2056218) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162439) (lf 7969714097152671875092) (lf 3162439) (lf 3162439))) (node (node (lf 4228128799) (lf 1008892084880850972) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 8043735284817523802176) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820014244) (lf 138004682702958) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 810742500255236140) (lf 122055857782806) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 15369347237) (lf 954857686116761644) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 9150593979034708475980) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436235950) (lf 7010510420318724866056) (lf 131957436235950) (lf 131957436235950)) (node (lf 981894679258415176) (lf 8191246171619522560036) (lf 981894679258415176) (lf 981894679258415176)))))) (node (node (node (node (node (lf 548869) (lf 1117002667811340360) (lf 999889284209819684) (lf 548869)) (node (lf 125905692565637) (lf 8855419034664868462636) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 8855473095452583051340) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 7010528434717234380808) (lf 1974385) (lf 1974385))) (node (node (lf 614411) (lf 11543167020) (lf 1071964475802632260) (lf 614411)) (node (lf 1062946280693907620) (lf 954862084163272756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 745555) (lf 1130507969201946632) (lf 745555) (lf 745555)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 126457259802696) (lf 8781650096957661364312) (lf 10134659219)) (node (lf 29140413874196) (lf 119853881704502) (lf 29140413874196) (lf 29140413874196)) (node (lf 1126021967331868874) (lf 1130494776672829472) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244363) (lf 90169885884436) (lf 3244363) (lf 3244363))) (node (node (lf 4228112407) (lf 8043618171436002656284) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 8265123235300205346880) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 1130525565012131902) (lf 61029808365607) (lf 61029808365607)) (node (lf 1026915282369413164) (lf 882793492458504218) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1204363) (lf 116557561544788) (lf 8191246172719034187814) (lf 1204363)) (node (lf 12416508041) (lf 918833285130797108) (lf 12416508041) (lf 12416508041)) (node (lf 58829979607107) (lf 9150611997831264501844) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 7453340364479616499720) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 109963242962996) (lf 122058139566174) (lf 112711552835717)) (node (lf 12819243183) (lf 8855464075059188760628) (lf 12819243183) (lf 12819243183)) (node (lf 48384216432660) (lf 1130507969470382092) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260687) (lf 96766418878476) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626117) (lf 136353669906516) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711688377) (lf 1117024657037197366) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373598) (lf 1130512369127571492) (lf 123160269373598) (lf 123160269373598)) (node (lf 11543863340) (lf 882806691967041556) (lf 11543863340) (lf 11543863340))) (node (node (lf 10625756967207516209168) (lf 1080949679992946716) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55530505150531) (lf 1080969471202246720) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 1130534361910591562) (lf 62129454243941) (lf 62129454243941)) (node (lf 1008905281637974068) (lf 13153894426) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 9463472261) (lf 1080987065200279648) (lf 999900283755282474) (lf 9463472261)) (node (lf 58827831861283) (lf 837768493851426868) (lf 58827831861283) (lf 58827831861283)) (node (lf 5167988804) (lf 8855473103149164445786) (lf 5167988804) (lf 5167988804)) (node (lf 2040053) (lf 972852293282758664) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 15033172022) (lf 108864805060676) (lf 1433745)) (node (lf 11216124826914795126800) (lf 1080966172666970166) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51682952757318) (lf 1130514567077117972) (lf 51682952757318) (lf 51682952757318)) (node (lf 3244321) (lf 999876090070286348) (lf 3244321) (lf 3244321))) (node (node (lf 32437539397651) (lf 15435907174) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592315) (lf 8043699252721969889338) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 137999850209318) (lf 1859683) (lf 1859683)) (node (lf 14630871130) (lf 765694402843852822) (lf 14630871130) (lf 14630871130))) (node (node (lf 2886000675) (lf 918828887084285996) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 9150566955237920948296) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 7305541231908302716936) (lf 61030076604459) (lf 61030076604459)) (node (lf 125351036895243) (lf 111061412429856) (lf 125351036895243) (lf 125351036895243)))) (node (node (node (lf 1122439) (lf 1117024658312331376) (lf 111062486171696) (lf 1122439)) (node (lf 24741897609229) (lf 8486403092794760036404) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 9150621013826612281444) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 747674506507796492) (lf 2056411) (lf 2056411))) (node (node (lf 2214731785) (lf 136351925076026) (lf 999907975907491910) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 1117002666804314166) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867454554312) (lf 137998776467478) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309867) (lf 909808493555564564) (lf 3309867) (lf 3309867))) (node (node (lf 15944663597068) (lf 810733698457960476) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015844126878) (lf 7822320312737077985344) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731139018789) (lf 16845766704) (lf 57731139018789) (lf 57731139018789)) (node (lf 774704907143184412) (lf 12349259798) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 55528894341157) (lf 7527172396562072010796) (lf 55528894341157) (lf 55528894341157)) (node (lf 113812943986883) (lf 8412670172889455689804) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856929871) (lf 882780298318921736) (lf 62129856929871) (lf 62129856929871)) (node (lf 900825487650652224) (lf 7453277329477995986980) (lf 900825487650652224) (lf 900825487650652224))))) (node (node (node (node (lf 548883) (lf 1035940073810214988) (lf 891813892429758502) (lf 548883)) (node (lf 10846928735012479320070) (lf 9150593961442522431532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 8265123246295321624660) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584202800) (lf 93467615510536) (lf 7584202800) (lf 7584202800))) (node (node (lf 1155085) (lf 112161729380396) (lf 108864000032838) (lf 1155085)) (node (lf 3288719403) (lf 8412697181293080428596) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1130522262853320712) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 90169349013516) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 116561923440716) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 123152416636982) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510338127) (lf 1130507970812559392) (lf 6510338127) (lf 6510338127)) (node (lf 3178857) (lf 8781397857995132813332) (lf 3178857) (lf 3178857))) (node (node (lf 14966595743) (lf 8412670146501176623132) (lf 14966595743) (lf 14966595743)) (node (lf 6644392003) (lf 8855419045659984740416) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526567) (lf 16845930564) (lf 131407143526567) (lf 131407143526567)) (node (lf 1080958476085461003) (lf 87967909806106) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1597587) (lf 119856096428122) (lf 130853024677926) (lf 1597587)) (node (lf 12416589961) (lf 1026919677798301748) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1117009263874359380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 107761266884616) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 123157382692916) (lf 8191237178713918963774) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1080962874132480052) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 16845471756) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227925) (lf 12349177868) (lf 3227925) (lf 3227925))) (node (node (lf 810733704834072708) (lf 14630600794) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576050203) (lf 8043645209526441345082) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 137999715991588) (lf 1843297) (lf 1843297)) (node (lf 1105974) (lf 999900282278887444) (lf 1105974) (lf 1105974))) (node (node (lf 106113677893777) (lf 7379508371979579588652) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 8265060189303468556360) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 16846274670) (lf 62129454243913) (lf 62129454243913)) (node (lf 98965375500340) (lf 122052770775066) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 10000375941) (lf 125351439925259) (lf 8781541985277836836906) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8043645206227906461748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 9150666044325327929434) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 16107044918) (lf 122058944790596) (lf 1695883)) (node (lf 132503030849709) (lf 954868679756480566) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901717) (lf 137998775828502) (lf 8120901717) (lf 8120901717)) (node (lf 3227941) (lf 7010438369321756573716) (lf 3227941) (lf 3227941))) (node (node (lf 50031738707987) (lf 16643981418) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592287) (lf 9150539925943575281722) (lf 4362592287) (lf 4362592287)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 15301640203) (lf 7305649325995941199894) (lf 15301640203) (lf 15301640203))) (node (node (lf 11476967587) (lf 1026915279751790636) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 9150593976835685220424) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320782378) (lf 81372987424776) (lf 60480320782378) (lf 60480320782378)) (node (lf 136348770959414) (lf 8191327234213792120864) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 999895881279586352) (lf 1122313)) (node (lf 24741830492172) (lf 7822338320538517733428) (lf 24741830492172) (lf 24741830492172)) (node (lf 13893198023) (lf 1080990361923174502) (lf 13893198023) (lf 13893198023)) (node (lf 16779215084) (lf 882782497342177292) (lf 16779215084) (lf 16779215084))) (node (node (lf 10805715085) (lf 119859653066816) (lf 122059347443786) (lf 10805715085)) (node (lf 3557187603) (lf 1035940071326974006) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007624) (lf 137999849668634) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260721) (lf 6125039689778361270292) (lf 3260721) (lf 3260721))) (node (node (lf 10738704532) (lf 8264952078723155656732) (lf 10738704532) (lf 10738704532)) (node (lf 4362584096) (lf 7822338327135587500096) (lf 4362584096) (lf 4362584096)) (node (lf 57181383196708) (lf 138001461477438) (lf 57181383196708) (lf 57181383196708)) (node (lf 864776899690758172) (lf 1071957876451164182) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 11611185315) (lf 8486421102795223040044) (lf 11611185315) (lf 11611185315)) (node (lf 927851487757353094) (lf 9150539935839179931724) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584211023) (lf 87970057289736) (lf 7584211023) (lf 7584211023)) (node (lf 1026926277485690944) (lf 882806693040783396) (lf 1026926277485690944) (lf 1026926277485690944))))) (node (node (node (node (lf 1138821) (lf 1080976070084001868) (lf 101166210678822) (lf 1138821)) (node (lf 15503515811) (lf 1035922479409578028) (lf 15503515811) (lf 15503515811)) (node (lf 972888033719779464) (lf 9150566961834990714964) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507124990128) (lf 792708308187611144) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 80999653353768227677749252) (lf 125355869110316) (lf 999910180299456586) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 9150566944242804670516) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 1130484879725854732) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326217) (lf 828755799320117260) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122323) (lf 126457528238156) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307680279) (lf 125351439925302) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087631) (lf 16845635616) (lf 6376087631) (lf 6376087631)) (node (lf 3342697) (lf 7453250299084138692628) (lf 3342697) (lf 3342697))) (node (node (lf 999903581619609750) (lf 981870487788011548) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15235326147) (lf 1008911876761583680) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 16443293766) (lf 131407143297191) (lf 131407143297191)) (node (lf 98965375074356) (lf 855775192826560538) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 872488965) (lf 1117012563415990362) (lf 828759099868315690) (lf 872488965)) (node (lf 101166211170440) (lf 1116991671687888948) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410416439491) (lf 1008926170412744794) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 8191246156226359771144) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 131953475846196) (lf 891817186803892286) (lf 647185)) (node (lf 8781505959783715651750) (lf 900822184887795766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098995421161226388) (lf 137998641610772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293463) (lf 7453340366678639755276) (lf 3293463) (lf 3293463))) (node (node (lf 954862087519248516) (lf 126458870415456) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 32438948806682) (lf 864793390150582330) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510329888) (lf 138001058676774) (lf 6510329888) (lf 6510329888)) (node (lf 12886007872) (lf 108861583835156) (lf 12886007872) (lf 12886007872))) (node (node (lf 864779649745649808) (lf 8264952087519248678956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111478853827) (lf 8265096218100487585864) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 5460866824533992112136) (lf 66527500738633) (lf 66527500738633)) (node (lf 1116991672963498036) (lf 747685506053357600) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 13221666949) (lf 1117018060974129252) (lf 855785096081817648) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 864790091615698996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756131049668) (lf 1035951066711900256) (lf 129756131049668) (lf 129756131049668)) (node (lf 991336) (lf 7305577262904345001996) (lf 991336) (lf 991336))) (node (node (lf 1433759) (lf 112162668904506) (lf 909835983359918150) (lf 1433759)) (node (lf 12953460909) (lf 1035933474257109046) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 1130496975025029142) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 738671705165348884) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 7084324429206577840156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8855419042361449857082) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 16845717546) (lf 15369789635) (lf 15369789635)) (node (lf 15436177510) (lf 7305658333195195957270) (lf 15436177510) (lf 15436177510))) (node (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 9150611991234194735176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175177901) (lf 7305586267904576503816) (lf 16175177901) (lf 16175177901)) (node (lf 918836587893719098) (lf 828755800930730020) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 1188989885118226438) (lf 119857237147676) (lf 12752191550) (lf 1188989885118226438)) (node (lf 130304007577771) (lf 8486421107193269551156) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 1130480481410842632) (lf 16040714439) (lf 16040714439)) (node (lf 770110) (lf 1071933684510310412) (lf 770110) (lf 770110))) (node (node (lf 11879587985) (lf 12885770304) (lf 1071967769371410506) (lf 11879587985)) (node (lf 12148170899) (lf 1008922871206674486) (lf 12148170899) (lf 12148170899)) (node (lf 50033349713947) (lf 138001460477978) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 7305631310497920057364) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 918820090991263772) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 8486421113790339317824) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820260004) (lf 138003206307928) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1035913685531148316) (lf 107762206408726) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 125906229436579) (lf 8265096202707324796972) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 8486511192379956658252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192058063) (lf 90169080578056) (lf 132507192058063) (lf 132507192058063)) (node (lf 918844284206678088) (lf 855774096133701668) (lf 918844284206678088) (lf 918844284206678088))))) (node (node (node (node (lf 1138823) (lf 1008922871206674439) (lf 855775195645329446) (lf 1138823)) (node (lf 12416508069) (lf 1116987273641803820) (lf 12416508069) (lf 12416508069)) (node (lf 118760746287240) (lf 8855446078252865290324) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 972878683709308936) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 136350985551916) (lf 15973417070) (lf 112710479126669)) (node (lf 7449468967) (lf 8855446060660679245876) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 765688909446594572) (lf 3293453) (lf 3293453))) (node (node (lf 10182981046450943836164) (lf 125358553464916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239925518358) (lf 1080990361923141686) (lf 30239925518358) (lf 30239925518358)) (node (lf 123710025195727) (lf 1130494776941264932) (lf 123710025195727) (lf 123710025195727)) (node (lf 3219847) (lf 7453277320681902964756) (lf 3219847) (lf 3219847))) (node (node (lf 10625612834976808796176) (lf 1026906484061798428) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 9150611986836148224064) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 1130534361642156102) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 900818890849321012) (lf 11408850970) (lf 900818890849321012) (lf 900818890849321012)))) (node (node (node (lf 1409392645) (lf 1026943869671735392) (lf 792726999885283370) (lf 1409392645)) (node (lf 32438747504683) (lf 8043618184630142189620) (lf 32438747504683) (lf 32438747504683)) (node (lf 981896882577490058) (lf 1026940568922259546) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 118756383326216) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 13422362678) (lf 8191327250706466537534) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 1008908577555300406) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973270551) (lf 1130496974890811412) (lf 5973270551) (lf 5973270551)) (node (lf 3277083) (lf 8191246158425383026700) (lf 3277083) (lf 3277083))) (node (node (lf 86871553228934) (lf 126459138850916) (lf 86871553228934) (lf 86871553228934)) (node (lf 137451705688234) (lf 8043681238323460374586) (lf 137451705688234) (lf 137451705688234)) (node (lf 123709958062240) (lf 1130514568285077542) (lf 123709958062240) (lf 123709958062240)) (node (lf 13690830855) (lf 122055723565076) (lf 13690830855) (lf 13690830855))) (node (node (lf 1008911880453062800) (lf 9150395803058917769260) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 8265123239698251857992) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196226605860044872) (lf 6051162634893771505672) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 112159514787894) (lf 855785095008075808) (lf 112159514787894) (lf 112159514787894)))) (node (node (node (lf 73735) (lf 1117019160754192486) (lf 855780693203468336) (lf 73735)) (node (lf 837765199679471754) (lf 7822320306140008218676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129756131000460) (lf 1117015860944126048) (lf 129756131000460) (lf 129756131000460)) (node (lf 136905708437688) (lf 8781316788803793485836) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187857) (lf 125356808634426) (lf 13288407110) (lf 1187857)) (node (lf 12953460881) (lf 954873077803057206) (lf 12953460881) (lf 12953460881)) (node (lf 123709622493385) (lf 1130512368188047382) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326247) (lf 101165002080276) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583406) (lf 8855473085556978401338) (lf 105565935583406) (lf 105565935583406)) (node (lf 1035953273856082082) (lf 138001058758704) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 16107266160) (lf 792716004769005590) (lf 16107266160) (lf 16107266160))) (node (node (lf 8338730055520019054755) (lf 8043645201829859950636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 1080973869248757832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1080994217999302828) (lf 8191029983444245594120) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1035930178205564986) (lf 765702103586127908) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1138699) (lf 10469851164) (lf 891820490707484740) (lf 1138699)) (node (lf 97318390243469) (lf 8043735278220454035508) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 1130494775062216712) (lf 696403) (lf 696403)) (node (lf 3219847) (lf 7305631306099873546252) (lf 3219847) (lf 3219847))) (node (node (lf 1812111379) (lf 116561655005256) (lf 14899019870) (lf 1812111379)) (node (lf 1482805) (lf 1080980466318344246) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 138003608223770) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211591) (lf 720657311219318804) (lf 3211591) (lf 3211591))) (node (node (lf 6375612447) (lf 1026906483658768412) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272032) (lf 8265096213702441074752) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 1130511271360757822) (lf 1892455) (lf 1892455)) (node (lf 864785695783780396) (lf 10067181590) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 12148056197) (lf 9150539918246993887276) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 8486529206778466173004) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080995317645164718) (lf 7305658325498614562824) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1008916276754251848) (lf 891802893152731172) (lf 1008916276754251848) (lf 1008916276754251848)))))))
set_option maxRecDepth 524288 in
private def p33414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464e8c982c6a40f34f42c08d46a40b16242c18d9ca40736648fb8daaa403014405551ff810a018c0e391e304961b5c8fec71f0dc547ee0d98384a3f3018c8f151f788ea28620a6c2950cce47c41608243188a02148f38d411b3233f48f1846b029a1b628eec66923ba31ba50bca170bca02e28fac0e504d20b1a8f9c089008e02aa8f8c6690bca2d728e8c6690cce311c5af814b13491c0e233846b1b290536341814d23dd1a2e36a86dd0cf61a2c346870323a147be35280bea3db02fc35086a50cf61a0c346870123a3474403a51eb817e0f9435291e98e361c028f3c06300ca34f28f2c1c104bd478e0e38210a3c306448efc069028947761218b5ea3b713146b151d58cce119c2358d652292358a50ec5c7071613d42174a198cce14b2005c6690562002c0bb83668d7f18246d640b9943217c450e400b9b5e1afc00582b10cd202e48e4c18d06cd02e633491d5053602148de91a5056219a410f822706be0d9c1b48195032202e48e48009193a326464f91cb18ed47266858d231906472c66c4009810a099407280088173199c05c846708da11ac8e491d9a292366a35fc00b237a46941588daf0cd21afc1b351d780e2000c09e42c9859202fa378c097058a1bae34c871f0dd5002e005821f0cd21bc40c691d5870a0d7a8e9c71b0d652e8e5d385f117451bc615891a085931aa4164868b0de1474600383e480130a5433382c5232a1ba4004806100ca19ec66b8cdf0dc2452412591cf8b8e33828e6c083010a33c2005c2b10cd2002c1b351c799e2060466b4d5f811205ac8c6400b8cd60ac404491c7050e36bc0628177032a06440c686bf010a0a6c0058d2319a633b46828d2d01d611b48d98cbb811205640ad80ab009e32ea005cdaf056202248e386bf053602140c68191032a05dc0058d0b19b235a423691cb1abe320a8d9c0612365357e1138d5ea397018401d80e7232301c405f9187a3221a32005cdaf056202248e3800b0d7e071414d8085031a06440ca817700d619a433386390c62098c8c3835f04360da4162859b0dd2452433d86e10496171c67080612391461e0758d168d7f06340c8819502ee352c6788cd71ab2342414a808300c211b407580bf0d4219ec37482950cd20d7c1b482cb0c12356a11fc7190d7d002e018801b0cd60ac404491c7050e36bc3348667042e0d7c8c3836706d202bc05580d902ee06540c8818d088605642208385044e185c005823f19b2334c6678ce119ca098c2e384f5140908fe03091c90b8e08fc50e85eb142d08fe2e384670cce08fc1318ced1a5a34bc27a8609189508fe6858cf3190635a4073823e8017002c66b51c9853602146b28d291a2a368c13180eb08da4652005cd091a9633c46ac8d5501d60a54041810108da13d400551c78cd2075412f51b78cd246da8e2c29100c619a48ca91c386d20d7a8d5d1ab0da9470638e86d4a37f1c7c35d51bd8cd619a4144828d01160ab48ddc1cf04bd463e238852c8dfb1c7437e46878d7619fe38f86a28017054c35d86bf0cfe1a1c3518709017e002c2144241831a19a4153837906c508fe0808061010a19a4333918f017e08fc120815116aa1ae4286867b23631b0c0d0518f820246c2659d18f02ba022465951b986ce0a9c1c251b786ea0d7a8dac669031a0ddc1b151b3820202fc8d8c6a10d4619ec33f86c30d7606842858152a35f041c09f51ad827a01c435891ab8e3a1a328d4c6c50d5b1c7c35651a789ea369c8a484c51b3d46963349199811646628d1c0db0a5946863348366a26b023489a519f8a96172a8cec6dd017e1a2c354519b8cd20d7a8ccc2ad04b5465e0e3820ea32b0b148c9c0bf0dd2464638e86a0a31f05640ad815d199a32cc8c6c04f0155462e333846908ca46266cf91491b4d461e33480c5230b031c1b35183895e04d28c0c4d5111945fe1008c08a2fb11d429643618c7218c42ce435f86c2035c1af517b8b7219528bcc64b078212c28bbc1d703b2191232fc647064e197a32ec64709c619728bac2b906d945ce23f84a2a2e30f8c263516f81b614aa8b6c6470cbd45ae0e98032a2d3066c1b751678c8e19728b2c1b30a89458e334833d067e0be412c42d585ca0b5406e5161805a00bc2af515f813e06c40b8515d835e027c0b8515b8c7218ac3375159855a095a8abc2ab04b145562ec83cd08ad454e1a6831aa2a313348a7c47f0941453600c802f07ad07460e881cf0681452e19e83410116073c1568258a29302342378399088130263268321061d300e60191490b4e16cc6045149981a16a46034c03980a300c2d68bfea28f38fc72183ff1c65451616391438daa1c7437443418cd20d028a0c0c901b206e289fc06d07dd44f603380f300f944ee179830ea273033c06a803283a707440e98644a26f01b423783eea26b11c4220513380da197432783f6a263185430e82a9225f11e406e46638c9e198a0dfc0f300ce104c03e41bb837e03140dd466589ca1992896c6470cc944ae07b82e6a2530aa43014527991613d464845238a4e03642915127841207dc01951258c7618b43375123884613e2890c1d504ad447e21185cea23b18ec316911b8bba19ba88cc42309f9445e26984cf183d445624784910065430e17883450665407686190b50b124072889c1d50556086a888c50b090e13e2887c4d309aa2b82886c2bf04d5) (ReplayFast.packedGroup 6 0x39c02f813d0d621c7434692831b1a3292942c0e7052246b2941c05f02ee04f435a87190db61ac438e868d01ce036406b9283235a01c414f800500764a14109c2130afe1812942cd5d249e34c2941c17701ce4a0614b91aca4ff18146b6527d9a8206640b8927b80be05dc93d813d0d621c7434686b50e321b6c073817701b2035c02f91ad00e20a4414b829f000a00ec691821304ea15fc3028d5ca4f7039c0bb80d7235a0a4414b8cf304ea33c293cc05f232149de14c828f1ac149d60738d16a4e7036406b846308ce366c6d992718b2e1812937c5c71b450536333814ca4db0a846ae526b86d60b2a934c6671a5245242628d26a4cf199c6c1922ba29248aa690d1cb1a4135f6698821f1af949961fe83e4a4c70a748d6519781ae032c3349197041e47968f28d08a35b017c8eb870d0dba083c00680052359475e02f86950d6e475a930c46d2315497e3338669068e2af292ecd152292344a92dc465017d46ee6b0831919b119fe00980bf0cfe19f2373c70d0dcd348e3348d231a96022c8dd52598552181292ad2551a05493e0e7924ea4af01a40c98140a4ab0cbc6ae46f588823592360c18301061b0213ac0890cd209d412d46c186ae054437a870d0d81494e35180be8d0f0cbc05f868702a149461548614a46f022c91b524f8cd2022c139825ca49b346c0cf524b865e054209ec101027949261978248a48f121c922c50b09f5490e61e842317fd49060428248a47f0d1c1b6523d8546097a91bc669246d474e02f80e702f6067c09e91d30d8d48ee373869f8e1a1a7a91cc08901e209fc900523783aa0aac12f5235916a248c08d887ea46733943388ce8a30f02fc8c38072a4631aa405f522f85da0c12916c4411b0548ae2628d80a45319ac65c522584be353a911c3690cd2489491152278cd22cdc912c353068e2b62911c34d158948860d98380a43f144433b521d9ade087c1118d2504c6358290dc46508d248669058d82a42f360c2338d8aa42b11a4232920b19f5484e17883530669357e0778d5ea41b0bb419a51ff89021892293c52718f5477631c863123a3168430251c7851e0a4469951bd857219ac05c82b52342463606c8cb98c3a18020a6c46908ca053265bc0ed23e5326e06280cb2319325e65c8cb7192e056c64d4cb782c2057465b4cb9997233ac0af8c9c9b4b0ddc07981b68dc31c743704d2f9a5e484c6514d8d806e01c26adc6671aaa45246a94d518e361b62697c26904ca348268dc6c717471c6c3484a1780c6483236ac5c71a7d19ee333846708d6053669f91491a7902e605c800b1a8102e60a68ba31b5e359c005866b0c7218c405c86170b3a19ec8e88da48cf7078433486672292481433d8a1703f21afc5af8aab0d070bb4181467b8cce45249028683129218248f882431ab502e60a68ba31ace002c6d7866b0c7218c430b859d017234a469786830c12160c1438d2123ba285a05cc6390c5219ac2bb82351a3619ec3418287017218242f18d5b04c6285a05cc08d0172098c1348d531946356c2c480ed008e3194057856708a23542341c08d0cd2199c8e3467b8386018c14a866b241236943418211142e182436a82870cf60ab437491c9058e03ac68a4d1b80ce199c8a48da50d0618242c180b918ca46f42b380ed008e3634207807c8d07098413191a51aa90536334835f174647843348667029a1a0c6708cd7011a471a341c14d1746359c0058daf0cd2199c31c86310d0602348a485a51a3634cc8e3c2ad04be00c422091c581b20d9a68dc6672292346c1568d530b12251a68dc66722920234334836701b20654220803104be339e6a98c6f898a3562341c6691aaa34fc04582ad04b647241308d1501d605ec67d8367010606548e2846d1b4505365d186831ae6002c3418daf1ace34dc31886390cce45242d2866b0c320a546b8858918de05348ff4683810a2e8c8f08d67001636bc33586670c7218c41bb86170b3a471c67392151a3605ec6d280eb0d0645242358d9ca417199c8a48d98a38f199c69f8d472292182469e858118dd340607580e918f92e8e6b3800b1b5e482c6ba91c70b8e2e8c075919b06ee346a5d1cdaf238e171c90b8d752416119c0438d67052a002c341817b0302486468d83770cd618e431886170b3a2e8415f8c6f0b0634025d0cba10bd62e8a90cc1c70cd2092c370867b0dd2470c1624d1b8cd618e431886170b3a485468d468380c60a5433480bf0d421a9433d86830dd21b648f1835f06d217ac16551c79b5e359c90591c7234a002c33586390c62185c2ce8d5b23a318242c18948a38f35d490580631b5e119c04391e11ace0a54335826123a20a1c1168d5b1902182407491c7232547468de8261242e482c6d78467010e359c005866b0cce18e431882ad239248648e280eb19d6185c2ce8d1b0c12160c62391d118de108c0548c06a43305ec0c08ceaa42f482c6d78467010e47846b3800b0cd2485c66b808b055a096c8e4826119a203ac66781792389485e2e38ce78cd618e431886170b3a339c90ac6090b0631ba909c263193d4846024913ca41f2c8c2f58b1ca41b00e4038520b9b5e002c6b391e1241634cc2e3866b0c2e351c304894ca41733540308467010e0a54334808b055a096c1308cef0302472468380eb232618246a351c98cd24722904cd3f0b12365234cc71f0d31)) (q (ReplayFast.packedGroup 6 0xcbc36e846708d61bce8ec8da28dbb1ad46ac81c719fe020c0bb80d90196017c33380bf0d461a9438f871b0dc61c0412785c71b4645242208d9b070e0e4c2c486dba4ca364a35accff010605dc06c80d701a2032c02f86670cd2097c01881c1039e11046968da30076119c03b80bf0afe16243508d9b0e3a1a34379467b800206443388d848427199c33482131a1d17b62e38b54884b00040c592748427345419785c709ea2d5203bd19d042100260c9800199c6000403b8213001233f4212867b06320d0c09c81970bda0c6435a46b78ce2357235ac6670a2214641a881ad16051a7e333846708d649722f6c3430cd2065c6bc8d6906f60d4434f8ab4884b000403b821300120c6467e829d00be03a42f686b50cf610946d9467b8cf633f2212c083053a199c33486b71ab20cbc55e842515891ade0bb80d901ae032c333866904be096c0188261088246542338da28d6b017c14e831901d217b4354c6711b5d17b606c80d70c0a18042bf86071b1a0852004cd0b19ee0004687807723ae04e406b8d230bda084c02f86b51ade00243548d8b0d6e46ec07491428d6f036406b86010c0a032c33386390c6219a42d091491b0613d45978b8d05b2096c4ef82431a9d1aa667b808323ae04e40bb80d700be199c14f846d232e46ec35b82110dba1c3435480bf0db603846c18ca709ea09d45c685c71a9d465e14f805f01d202fc35086a50e3a1c6c37486d90596084430385e30afe2e82004ccf70106475c0bb80c501ae032c02f866903520dec8dd80e90522450c6c5846d232a098412d8d4f0012098c65392011a49450e14880d901ae1814300857f0c0e08446c6d1430595342e06b8001042601dc06c91c9233636341488297053e342c6848d1d234a0b6c3004d8d81b2035c065805f0cd234341ba8d0b01d2363468e86050c0215fc30382cb0dda1c6c36c821123c647926c6c5e10171348e0c781951a1d084e109836923363612379c3f10ddf0fe403a46db8cce48aa35bc5831b111ad68eb817700be1adc35a820e8d6f036406b80cb0cd20a4414b829f1ac2353c6c5825b05b2180235ac6dd0e1a1ad22f6cd8723923462109c0770002488c10985ed0cf61ada212c17701b2035c33386db042a1b7438686a9017e10942f98da31b6645248ee46db81b2035c36d46b786320a740bb80d901ae017c35b870d0dba085436dc57f0be218146d946b780be1ad635b813c8d3f020c14e80d70196017c334832f0296356412f825b04ea07041308cb1041e038401b80970d3e1b7233dc319053a05dc02f818f0cf604f234ec261049119ee35a87190db6465a2f6ccff031e33aa109c3190a32497a03bc00101ae199c6778d072392063c69c8d4500ee053427a8d3f2292131469e414d869a497a03bc0011a0e063c6a2814d01ae472469c8cef010605dc06c80cb00be199c33480771a92180430382131a66097c12d803104c2110469f84f506a20b6c69a80e905260b221a8c6670cd22b441a98b2e84270004683818f1a8a035c8e48d3919de199c334832f04261464597421381ae000468391c91a720a6406c80771a921804303818f1a8a05340d482131a6a0dec69b421399de020c0bb80c50196017c07482c904c209941318ca12402347a03bc0011a0e063c6a280d7239219c469c400184260d440008077236e34da03bc35101b2035c3358cb9017100060ca80e700be19ec34e86f30d8e1b2438d87190d221b6435386ef00e2039c06c80d701a2017c03b83f90002348c6b4829723c613142bf83f51ac50006002800101ce05dc06c80d700be0a4416580bf0422181c2f686011b5d1bce0bb80e7034a06542888daa8d3b19a433d80e702ee035c06583570d221c6c36386ed034a067c34e8cf305220b14130826304b633c234ec159032a056c0ae85111ad232c46658291058a098464d467ba36e35d21abc05f238d0d466c2817706a20d5c073926286af0d440cc8139032e084c073817701ae017c6778d39020204f434e91d30d6632840ac815b0e3632f43798c9b244a34cc14c832f06ad0d460cc8139032e084c07380d700be19a46c68cef1a720c5c34e8ca106a205640ad8cbd19364894699832f24f619ec469527b99de34e4699832f197a34dc335866907020a1c186830514714896130805f04ea09e469a8d1f052600ec162807117461bb21a8c69d194233bc10980e702ee035c0658669033e1ac43648351065e1c6469986ef04b609d413082c51a691a7667780830426039c0bb80d7019619a40ae819f0d621b2419787191a661a7412d8261006e025a33dc08302ee036406b8275247234cc68f8299065e0714358815b197a326c13082db049218043718d490e3e19ec92946b18202020c3628150842719a41b4821306be363435851d781ae032c33481c1038e48926c6c3191b091b1633386bb0e3e1b14676c1a10a5e148a358c3690cd2084c1af834d1a71084e073817700be49f41098cef010604f435886b50e3a1c6434686a719da02fc6c68d1f238f00ec0384d8d81ce0314065805f00e200d401b8ca1247202ac69a8279238d33b606c80d70cce18e4318867b029a35246a28605032a34e492f9223084a34fc8a485a08427039c0bb92851b1a33cc1098ced249e4a04678421381ce05dc06c80d700be070c8d691d7053e1c3468186dd042536360bb928524f6) (ReplayFast.packedGroup 6 0x1a8438e86c30426000c6ae8d09168618a63388d588007084c0009237239a0e340bb805f029e2cdc05f86a30e3e1b8c35d800b065e0544006824904c2000a109c001246e47341c6817700be053c59b80bf0d461c7c37186bb018a032c0ac82130c52325c64f832f0dea055c00680ff0492330c13080530155327e684815b197d18a61098159000248dc8e6838d02ee017c0a78b37017e1a8c38f86e30d76002c06280cb1a0a0cbc64f81570c520034679824904c202ac6574d058002130e91b8d568427084c29785410326130c68b815b196a121c68244c3842615040c9852f000248dc8e6814f166e0e340bb805f017e1a8c38f86e30296002c64f862902b233342618d171a0b000491b91cd071a05dc02f814f166e02fc352871b0d661a8438e86c3027a06949118daf1aae171418b42138cce148c1094ccd99ae32646698c9b0d3b071434e462982ba342468281c504ce0922109c00b029e327c0ac8343032e084c0ad815d0c5233343388cca8c53002c00086290c7a041c679812f04460c3a67bc0d9018a032c333843d015a32b427a8cb099e7000491b814f166e0e348e6817700ae013c37a8ca88427000491b814f166e0d0c1c691cd02ee036406586671a3a342468c86f50426344465dc3930881327e10e80008007000c20182231af5000e0009237239a0e340bb805f029e2cdc05f86a30e3e1aec350871d0d1a002c062821d00ea000c01b803b02a2341465d8c9e8deb017c37a4ceb99ca332c658810102be054266cc4c519d110be2e3842e99470cb43124b43800248dc678817700be2d0a637c001246e3424678817700be328c0ae86711ab22d0e0c98cd7027a1ac41a2819e967331bc66b4b37853249b237ac0bf071f1a8438e868d00be00f41fe8072871b053c2358dae829f0f840058001246e05dc06c80cb00de18a433386390cd619a40a7846908c636ac6ab8cfd1b5a36840c781950326100c21e84411a2e36146718393065e10642ba8d8f08be1ac45a181590ace48e4695414f9b5a03640bb8001246e473406b86050afe053c2018d5705320e320a7c14f03960e3c687818b0db7131466e438f801646dc0c68d0c8397348c6c3818d1a31053e0a781951b09053e005814f1b0e46dc6bc414f9b0a064426281990016065c8db8cda8017000406c80d7029e072c6b08191032a002c66c8d6924e2476a0e5c14f01b2035c33581cb23aa32e46b641cb800248dc0a78d4b053233cc19791cd02ee036406b805f0cce19a405f86a30e3e1b8c1c78d63229235949388d6d0b8e2d540e4c24f09ee072c0e48624884f0a64197800f0022055c213824e871f000491b91cd029e352c14c817700be02fc352871b0e02036406586671ad6100c1c783e5070e0e2c37a438f81b2035c2bf858124fd053e06c80d70cd632e40a7438d80be47b20a7c14f000248dc8e6817700be002c004838d071e000491b800b0012053c8e6817700be19a467b869f017e2ce43528ceb1a120e0438d832f166e1c042e386da8d3f119c34f4b39831e053c000800b246e00241c78cf7239a05dc02f80bf0d421c7437486711ab235e410f8b391a5933de0009237239a05dc02f8d1d1aba063c6d9918b017e1a8438e86e91afa2ce613182c4871f000491b800b0012053c8e6817700be199c1c78b391a06347492a818b031e33a46d98101231602fc351871f0d76469c0ab4b3980be00040a7800b246e00241c791cd02ee488c6ab85c70d3e02fc352871b0e021b6e34f80d90196017c33386710be21b6c0c78d1522921104689838707260f941fe8d108db70364065805f0cce368c8a484411b360e1c1c986da8d3f199c34f846d16710c5e18b8624967311ac0c786f28bdf45246d1438fa46e47340bb838d9a46343c67b8d8b1a9e361c0c5921b19ba02fc08086a30e3e1aec38292670b8e13d4217838d02ae0e3c19886248593000491b8d4f239a0364065805f0cce00ec0e2801304960e1c2e3922c829f000406c80d7084a1804005814f06d636120a7c4250002036406b8601001606641c0814f059248dc0048daf000248dc8e6817700be17bc8ca42c99b0a0afc91380d901ae180400092370bca35741318d7c829f066400080d901ae1094300800b070248dc3338669059236345c78b39174e090c6ae8cf11a9e19c40a7814b06a635640c991d319ad363691b836b243a353a164c001246e036406b84250c02002c0048199070205dc02f8d8d239a19a41648b39174e17cc92a8d8a9b1b0dac6c58d8d08ce11ac90c4d8d800248dc8e6817700be464a381c7031b3e118c6d34d399b0e064c66e49d58d4202fa36ec9d506a6270a212c66b0c39002693b82931a9d00066a080091b561b7406c80d7084a18142bf8001031605dc065805f0cce19a469c8ceb01ce48546c6825f006207042208077010e33ea6c6d1cd19e2071c03b4d398002062c68b80830dba036406b84250c0a15fc0bb80cb00be199c31c86310cd2039c2d083e1229234e40e08005038e097c6ad8465232134e603b8d0b88ca368236ec0d901ae109430080010322032c33486dd053a0a4414b8d4f0d6a358236ec0d901ae109430080010322032c3348d3905320a4c6998d350d6b0b6412d442580020644212867b8cf60a7c1508d388cf7352414e8d8a884b36bc212800103220024333867b1a8a361c67f86b51ab2))) (q (q (ReplayFast.packedGroup 6 0x1b8c35d91cd02ee199c216815502a6003c348832f1b02362c8a4842f1b0510b60bb80c50196199c0ac86910d561adc6c08d0f2292056c0ae8d831982329c2e3804f085a110c05646b78cce19a4197838f16aa4524338926e8d5734746c58cb3065e09840ab800d04911a466a786b71ab1052635580be817b000c0058001246e47340bb80d901ae017c33380bd031a063c0a7869d028e2ce405f86a30e3e1b8c10981492292065c348869f8ce2368a348c32f0393171c0e442c999ca13d467041979b6613d41644149844635c205ec003000205dc06c80d70cce065c0ca8193017a1a74348869f033e45249389217065e1b0c35881488d8733a42338ce0833f064c0ca8003000248dc8e681771a261b140cf469fa46e354c938824c8d3b1a7414c829b1b0249c46c5469da46e353c6a99271166d1a4605e8197032606540018001246e47340bb80d901ae017c33380bf0d461c7c35d86e3033e452493885c50d2205440068101049e473c6744691832e02f42e286a10e3a1b0c0ca81770cce0cbc6768d0e8b8b1a9438d86b30d421c743618195000248dc6a78b431a11067e66f8d531b02040492540bd833e084c05e81498d3e347205ec001246e000c12680bd0292052c0ac800b239a0364068805f02b605746d784672416331c6568d952472326c69482610076071412486e50e361a04348801300e60e1c1fc83ee88571c6c340424d9ab6119c6ae419f832e064c0ca8001246e067c1268317966e2872126c197032a064c0cf814b02b2000c0058001246e47340bb80c50196017c33380bf0d421a8c352871d0e3e1c6c36186bb0dc61c14359838d071e452418b8d1d1a46345421385c708560934221809504c202c464e4317829605640c981950006002c0009237239a05dc02f866702b6057434e813d090e148c29781a50dea31bc2e285c7062e360a637d2231b091bd66c582c92446172418b469d996a326491c8ccc871f0564689815b02ba3314655923919361a74693438d800248dc8e6817700be02fc352871b0d661a8438e86c30016353c6848cd71aba31bc91c8d20833f0564001800b000248dc8e6817701b2035c9388d1319be354c6c0815d053232ac91c91cb1a4d065e0018001246e47340bb805f0cd2051c59c838d032e0e3c6d7829b017e1a8438e86c30dea325c0cf8d18992f1bd400092370006051c1c6838f1b5e0a6c59c91cd02ee199c27a8c97229234548d98ce0992f000c0009237239a05dc68991b319bd1bd60009237239a000c59c817700be051c1c6838f1b5e0a6c05f86a30e3e1b8c33381590296146437a8d9a871f002c0008197236e000c06c80d724e235c21c6c00100062ce491b8147239a05dc02f86670322053c1978299017e0e3c351871f0d761b8c1098151001a093c1c68d9b1b664524937438d80060e3259cc0d901ae199c0e592611b3649cc2f7438f82b2000491b8003028e06440a78299065e47340bb805f0cce02fc351871f0dc6084c1c78d9b1b661bd668c914902b605746d18ccb1962171c64d826104990e3e0a7838d89ea19c4164c6672311084e001800101b2035c0e5d2711b31053e3338d811b0e452427a8d82828f356c27a8d588007000c67e41398b8e360a001c6670396051c334800316aa053c1f086390c6236bc2f8859b16a5000e0e581470272000c0bb82130592065469186b119b90b2609c838d029e000491b91cd02ee017c16486f5017d0b2610981cb0591084e0e581490425072e09c80030332072a0a3c1470272000c1c6814f000248dc8e6817700be0e3c05f86f5032a28766a7829b1b151bd600092370dea36ba1c7c00302ee199c350871d0d860b246768d2285931a8438e86c30272002c0bb8669032e46dc686819fa386067a09cc003071a053c0009237239a05dc02f8139032234e46a78d8b053602fc351871f0e0a0b2450e8d828593000491b91cd071a05dc02f8003029e362c6a7829b017e0364065866708820e3c1c98d7e828f000c0a382130332062c0e5c18d0db6072a109c213032a0b2237ac29b16710b261098191001646dc66d84c51af1084e0ac8003071a053c0058001246e47340bb805f1a9e362c687829b02b6057405f8cc1194e1a8c91c8c9b0e3e3494130867d0dc60b22001c38d029e002c0009237239a05dc02f8b37017e1a8c38f86bb0dc633f4001818b031e325c10986f502a22ce400680ff0202092465a8261043a357c669826719311bd60c7818b000248dc37a4c97a39a1bd40ab810124651bd61978b38842705640009237239a0e340bb805f029e2cdc05f8cfd0006063c0c586a30e3e1b8c35d800b02962ce410986f5043a327c65482610492325c0e28cd29953036406280cb0cce19ac05580b1003a014c2208456993f33ac2628c988deb023c0af8ceb098a32d2109c177000248dc8e6800b071a053c59b805f017e33f4001818b031e2ce437a86a30e3e1b8c06c80cb0cce19ac10e821319e6333467b8c9704c2326c6548cbb08b5325e0009237239a092412681c51a6234b42e392688427035c000800b029e48dc67e8003043a0314335808f0516084c0d6861505cd084e000814f246e47341c68177166e00dc37a821307f210046d48d8f095e13a2109c001246e47341c6817700be053c59b91868007000491b91cd071a05dc02f814f166e02fc352871b0d66) (ReplayFast.packedGroup 6 0x36141c38dad0532100c8f54103801648dc041805f02061c0418b80bf0d461c7c382800b016e020c2618dab08e21b142178da08e0311e46d54103801648dc05b805f02061aa46c241038106199c33484731b4236140818d568d9748dc05b80010cce14b42f6c6670cd2366c6ac8db322920cbc2f68da28bdf0004333852d1b5517261da8418885f0e2c21743758cce19a42888b5082070cbc14c8b55017e1724351871f0d76040c0ab424180020a9c334836306ea0904686400b8016000415391a08017361400086670016118429686670d9649846d9846b08ce17bc65346cb88c2199c0e491491a1636aa005c00b0d9602dc33386390c6219a406780db08ea11e423886c5033e35046d085a50b1231145a985c7068e17946ab8b8b188e041616d825a8017060c0418701020a00040e482a90c0201b46548d411aae0a740e3800a8e031c04082c6a91b55040e08281030c491c060c1808300be11cc23b8da11a8236641c5829d017e1a9438d8701195a325c1f24cad8b0a36b237fc6ff0e3e1c12655c08b0546037221ec08d0879003e0a0800e995319a4045825b05bb0b7406e4ca79b3619c46cf4ca19a6609d46504c9f842635220cbc1971b45053e15a814e870f0e1c1c586ab1b4131be334817906ce343a5afc2411b091aae3338441811a110205bc0b70d5628662848676882f19a48f88b5e816f1aac00080b7082d10b62e38ac4882f1424901419f88ea366205bc6ab033e039c0708caf011203a46b3838d065e037c000806f0cce18e4318866907c202dc2948a19039210b46d785a5087a345c6a084510a76162463784171689286603582a501b902de3558471016d10b61f081c91b4236bc2e3842c871b32bc13a8d56839318e43188a18816f067c07080e9016e1aac02f86c51b42359c657838b04ea355c0e4871f0dfe325c1c683e4992f100c6d641c98dc60722216c3e10c7218c4334842d1a8101d6046866708e211041c98387005e009403a4c6f88020ff46c840758106000402f8d411b1e071c01e83fd00ea1a3438e86790026040409f8ce2833f199c3558001231e067a126c08d0cce11041c98025087a19ac152824d01b9067e35580010cce067c230852c96870acc9384b39967214b2001c05f0005002e02f800a967311d423c8d9e833f067c14c80830306017c05f86a30e3e1b8c59c8da103930cbc14c808303912cde1598cb894330aa48e846c588f236ba0cfc6ab033e199c000918e833f1aac00086c5166e130c0cf46cb800228620cfcb390d5600043338d571686067c8be8d94833f1aac0c18083054213dc0cf42a18002199c8be8d3c833f0a8402f80bf0002199c8d1808b0002199c334825b04be09840e081cf22fa1a9438d86d90d421c7436582a100be349c01d81eb0422083c175819e9687022c15080830306017c05f86a50e361b64000866907c22d0c69f9209042208540e0831904be338406981449687020c02f80bf0002199c1c58b432346022c351871f0cfa1a8438e86cb0d1a020c02f866904b6097c130801b005a07040e78d1f0076004c0f5807501fe0bfc20083fd197a350c8c18d3a9687022c02f80010cce19a42c4852d01b6097c0e0807696731aac3628dae966f47dc3814a1d863246b237ac293053a34d2377c66b055e32e2362c66700021ada361c6670d6f11e429646b18be22d82355c5191b551a762c08b5c8b8b35146d986390c6219a46cd842d8b4a109e2c48b5c84eb0a8c13a438f8b8618921c6c5811b590936078845e842716146da419f8b0e18920cbc6711b4d053e00091a0828f03c430e41398cd2022c157825f0062199c239844080171814001c57f00ed000667e800101b2035c3338669000606340c7800b2416051c0e58d050272361c6d18db3065e17b209ccd05028e002c9058003031a199c334814f16aa065c3388138832f035c06c80010016072c6d7414f800606342168d04828f002c9058da10016000c0c780d701b200040e58197246e051c0c6814f065e19a42e388e2817b33646d9400b8006063c0c58ce3098a36aa001d27519fa000c0009237239a05dc06c80d700be02f4005818b031a063c34e8b39017e1a8c38f86bb0dc61c140cf92710cce067c8a48691084e003e674800f1b15067e66f8d531b02003e080832f02ad002e05e8003000248dc8e6817701b2035c02f86670cd2003c0ca81930d3a084c005819f229209341c686bb0e3e1a8c05f86c3242e0cbc5aa86b10be634721c6c15302aa04041978cdc849b035c06c80010006065434e9237239a05dc02f824d0b8a02fa005c213001e065405e80030cce19a40ac838d00160e3c8a49217065e2d542f98dae871f482c381400b82b20e3410980d701b20004001800f032a1a740c980bd001648dc8e68177018a017c33380bf0d461c7c35d86e30e0a1aac1c79149084f109c0808157085b0cbc6c2442799ba3384213842e871f3604197838e871b084c06b80d90002000c00781950d3a064c91b824d0719003e0009237001e084c06b80d900061a746d7829b001646dc6a6400f842600040058003167202f491b91cd02ee017c05f800f236e36bc35b842d0cce45240009237239a05dc02f80bf0d461c7c38286a10e3a1a3405e86c5085e35ca362c0d901a2017c1c380070dde0fba35bc0031ae110b600092371a99003e351871f0e0a)) (q (ReplayFast.packedGroup 6 0x72406b80cb0cd20e1c34880bd04b5041600580d90392062c0c98213045e0dfc126814c816f338418c8ac3163a0cbc1a385e51aaa2b5c0828b1e80eb0c64213832f19ad003e334800f065e10b2005c00b00020b2a005cd85016e002c13a819707c247dc03a8361033e369c33882a0833f19ac30a845b19c636bc0cf83191a81067e0cf832d8be2483a0cbc0b7001609d433386390c6219ac2d28075032e142422d832d1a7e33846d3920906322c1458e8aef0857121c891432d8cd609d422d83170c6218e42d28daf065a130c1178d36865b067c9028d40833f199c5828b1d08462bba0cbc0b7032e19a4005808b0546096c05b8075017b02f42f6819e817b18c431c85a50cce02f46a48d3d1a8a351c27a8581160902f6333832d160a481405e8d9e865b19a427a84f71b66481458e8ac30b86328a03ac6690016022c151807504bd084e0008c950ce2324205bc6690016022c151825f042611e423b80b719fe33e403a84c5199d02de005821308ee11e4334808b0546097c05b8d871b0201d436d42138cd2022c151825f004632a430040b78016022c151866904be084c03a832d016e3382196c2130cd2022c151825b1b5613d40cfc2d7029904fe215869a80eb00b4011813e801700048ef847b19fa0cb400585270cce01d46d3867122fa368a03ac32f07c2199c33485c5033e18a45aa80750b8e0c646a4462987c21714333852d0bd917be1178cda833f11d40cf45ed89ea0b2418c8d448b8b0cbc3338669157a2b1427a85c7167236ca005c0010016149e2e28c86801718c423d86390b4a0cb467e91df0cd20cbc0058d3f19c2369c90483191585002e196847b19fa477c00544278cd20c6466f8ce900ea109a005c32f00163504261c31919c5002e31886390b4a19a45628ac30b8e002a196c47b19fa477c3338d4f1aaa34cc66b8d5d0632003c8be8628801f357433386390c6219a46a985a5001e2b0c5828b1d065a13dc1c7447b99fa477c23d852700da11dc8fb82a90cd6130c07a80dd0112116c6c286670cd20cbc3dc87db0fc21f5c1648423063234fa293c2130986149c2e2c22f1add149e10981c9065e149c2f682c90b8a02da2f6c6670cd2236a2e2c66b0cd20b2427a8d451b360c645628423097e2ae46d8845b08ae011c0df45278a8217141648527016f02dc6ca45c58cce19a455e83751a8a0c64672452789ea1c02261c0010cce19a463f8c79190e149c362447b85520004333866b1902353c6aa8d3319ae019c07a831908f611dc06e80890f961f0c22d84230f7d11ee66b821319cd0e3616980dc870f0cbc1c385c70ce217121c3c6310c7216946cf8db309ea0e1a0cfc47b07c2067c0cb8d82833f36ac27a819e870f199c334832f0ce2327c5a943518b4217f218bc00119190b2e63d822f19e90b16000814d0a4e08bc6b9824d89ea35e2120c0db06cd084e23c81c8829f0a9c1b3407580ea33a205bc4c51b4501d62e38cd6801f35742c48d328003000467e40038dfa1a32000c00301d2359c000800301ce0902005cd490426367a000c001016e000c07480e10016199c31c86310cd2359c6c28daf071a0cbc3388b551b56171c2f88da116a64524238824d0b49002e00180e101d2037c05b80010cce19a46b38d85195e0e34154832f01121f6406e800b044635d2005c477062e199c31c86310cd2350465685a116a5000e0a7800f00060004333800b1b3245246d084652405002e005800308c210bc23184691b4201d46d5414d829a0d42007c00f029d0a8633386f2829f000c3338daf08d6119c6cc91491b41003e001800b1aae002623086ee8007002c00180b9029e000e6c280030012002c05b832f0cd2199c5aa866b0c320e1c6d740038986000a004cb370106017c365800b000648dc00480bf0d461c7c37186bb0986361400580b70106199c334832f0fb6055c0aa800d01fe0564124826104ca098c6648caf1a5610bc02a80c90155000e59b86cb0106017c001867b017e1a8435186a50e3a1c7c38d86e90d761b642f682a11b0a02dc33d86670cd20cbc5aa920b001e1b546a4400f966e020c05b832f02ae03ec33486670fb2000402f91e30596003a150cd850bda000c1628d49054219c46a242c5966e020c02f80030cf61b2c00580b705890b2e33386690be217ac1658b54858b19ac6ab86191b5e0b142bf85eb03950b1604580bf0d421c74374866900ee07040a6825d04c20b122f6c003001602dc318863907c21694333866b1a8218646d785890bda311a001cb370106017c00586a924ee02fc350871d0dd21c1418b86cb016e35046c281c7000617bc2fd4b3783063612382c6a9001649dc041805f1a8236140e38183195a01da354c6cb0cd235046ab8d85053a022c157825b03061aa2365c00b1acd1b16197831915790b2e1a382ca8d530984041805f016e05348ca45ef8c0e053416545ed8bca3112217c66b166d0e1e2f28b568397199c62585f1188d040e2bf861d0bf9002e000800b054a040c2308387039636bc233824c870f1184231824d849a3682081c00b054a0004081818316be31ba081c00b054a000433483670206002c1529237016e067c0e58d850d521b2a0cfc19f062e0e1c6c286710bd90e1e6d7831788ee3662081c00b054a00043348367020636142f78083001648dc15281030d52017c3028d570afe) (q (ReplayFast.packedGroup 6 0xad430146f3805a082a378c12103e200ca377c39104991b9629d916685070a0c33741d383a6082a371c64d0c8e0ca236dc3c108ad1b6615a83648dab00b4086831104151b468ad85748d37025c34d86cf974609d21cbc397072a1912366c2eb06051abe0f586af0dc91b2e14886c981ca010413486c28d8b12041d484a08d87020437840b7810202da03bc06300ed1a2e032868a8d7f05ec8e546bb810a492235cc29324d51ad632391328d6719a48a546658c8e1992039c05f00e505460418150841f018c107409b8102026a125c0850495054e041815282af020c0ab43e580ca0f9204bc081012d085603182148853021c21440998102026204ec08101391a0638d86808d631c6c38946af8e361b3a354c71b0d5d1a9e38e89d48cf31c7433c46a58dee1c5a351c70d0e291a8638686d08d3f1c64364467d8e3e19f234ec71f0df51a2638f86cc80271a2400946858d0a004a340c681002519f633e80128cf319e4009407181ce017c038435182f20d42348c18d1b4919ee327865c8cc7022c8ab466181164562314c6470cc510e604684388167022405940af811202ba2bbc6490aed0c4e32683128877023421d443f811a10fa10dc06b0435097e045825e84af022c12b42598116096212dc08b04b517be045912084bb022c12e433d8cd20cf2259c64b0965140633385008a07199c28145058cce14121f8c06d07e101f6033807c815b022405640ab811202aa058c0890161050603481408aeb19242ba457d8c9215f22bcc6490af115ee324857a8973192c25c44b58c9612d2258c64b096112de32584b68623193418843158c9a0c52187c64d061d17b63238660867f19a419f433b8cd20cea283c6670a0d0fce03683f287eb01b41fa41978842065a09fc08b027d171632791668a4f193489d44f7873244da0dfc04d037d130e035911288f7000464a442d80023242213c001191d10960008c8a882f000464443f78002320a1f7c00118f90e1e0008c7686eb000463d436b8002324a1b0c5d90cdd01c692680708317062c03491ae86a3020c07f815b02a10cb6083814380d2050a165c0e9142d0b2633785d90642082a162c5dd050d093e127815d02b63962127ce8102be3be20a2c0690316051209ec083065e0a740e3824f0dca1c6c359813c8543177422b413d8306018c18c813c84eb017c038424d80da0fda124c18f0a59084e29d8211831e14aa0e5d1410a55072680883191ec9065e00482a70cd20d9c06c835f0cce18e4318819703960b843008c4b0b3a07246d741cb839633f20cbc009236e33d400482a70cd20d9c06c835f0c7218c40e582e10c02065a0e5c009054e19a41b38195236e09320e4c5eb1889067e37b870a832f16746d785e50395055638e86b8829b020407282690082025a09fc669247904160008c848013002418b82271ae9040e0c580dc817f11dc5a1400999fa00246c2400b855e1812004c00b001219ac30c86390c6236bc6b3859d0d7e19a405f83530d62105a05fc32d163d02f627b8624816f09a40729194801f018c1084009801619ac334800f01160abc12d825f0046073c146800901de02dc335800b001e0abc8c640b781ba11dc31c86310cd618741a84009801e19a4157808b04b6098400586f50306020c05b8d3f1aca3454031836b01d600248ca40b78016003c15780b701b248a205bc66b01160abc334825b04be073c14681c10046098437a81830106000400480b708f2037407680bd190502de37a81830106359c05e80ed01ba11dc8f38d410106060c37a80b70d4a1c6c36c866b0206084205ec00118fe31f4680806306d64652007c00f01b2035c300800b0849003e0078da080eb1a9c05f400f9a82002c18b800f0d86355c1978dab017a011c04480f30cd613d403a822d050e02bc22b81bf0a7a0dd205ec6670cd619a41448d57065e02f46b38dab04ca13d44eb40bd8cd60a243338669194a32c427a89d71a5e08b403ac37d0299003e00583170dea199c00786b701da018c0c180831aae0cbc0e380b70d461c7c35d86e3049209848f9807502b205540a88101059102de6b38d171b5603ac92d407581da019c8f991af02dd003e00583810cce19ac22d81710d6e19ac14486670cd215046ab832f1b5613d44c38b4716a22cbc4eb809503363272005ccfd00ea002c0008c8b045e35ca005c00f04ea18c400580b70c7216740cf400b8016064c0c580b7042608bc1bf82c4816f368400580d901ae180406586690d6a003e05e800b001e355c1978d41000202dc18c85ef18f102de06c80d10cd602dc22b8391062e103c1f740bd80160c5c05e818b09ea0534117837e817b064c6d540b78cce19a45628abd08462ae2007c00f00eb0004293400f8c62002c06c81c90c72169406b80cb0cd2003c69f8da7241202dc06c81c91b4e064c34f400f801603640e4867b0c6218e42d2870323ce020c0bb80d7019619a408280bd031e065c007823d249e09d412d825f02e209840e08075054234f466a8d071942347c1c5810102ba01040718013027e025a150c31919be334464c858901c601da03ac075240e481403ac6670cd22b0c582814b1301003e31886390b4a19a400780751a7a34cc6a3832f0b8e1a720cbc6310c72169433386691a9233a46cf83191b6a16145618b0524aa052c13a8171130102f6082800b01b2) (ReplayFast.packedGroup 6 0x15c1ec83dd1d9f12bc20e4ecd8842172a765c8b110f6046c48f4ec9910e02544364ea3919616a44644e97829613ea74ac6690cdd3a0627191789cf718841834e79875a39b62a585689cd70eac2db85689ccb06346874e619b6a187c2e5449d8c3e12742b64e5582e205bc02780ae9ca315542ba4e4d8b5615242b44cdb8aee15d402c8cda9c9702542264e2185ee04941894db58a1a13e26d9c5dd01520a226d8c3b9079600ca6d7c34d06dd36b602980b29b57421c71083fd212136a66d38d9e840b022404585db040a0a2a6d3c08901160b5c6d2c1f90509368e0fc83149b43137432c4d9f8e6a1cc46cf87268e270234044802b002e1c4c22c4d9f85920d4c6b980cd0196022c1b390409b37364c4324d998a9e18926cac5d508b5364e1788d9186a60cca6c7c2691d2d363604685028f8705e43e14d8b8c9e45b26c3c5b30cad361608984a49b070ebc2b44d81875e12826bfc5d30cdd35f60f386829af7108c8884d7985c218726bac2b904d935c626986589acf08042bb42c9864e1d941648d670e4d35b62ea8d629acf0b5c6a7808901160a242ed8d670ebd35ae26f84b09acf195c6aec5b30ea1356e0fe82849a9f022404582db1a7d350e1758304902702240b942c985921cd23cbc0891ab50b2619082c910261e5c6ac922e902735141bd83771ae6204c1a98089011640e41348e9890270c84341872c85930c841308d5d1a6a02240138017005204bc6ba837b06ee1c946a782431ad635e46b88d671aaa350c325821f059235b404a88129af3009c00b812f0112052c1978d7b1caa099478e4d6b84861f2a6a7c37706f61cc40138017025e02240458d79029635ac6bd8e5104d2353a6bdcd551aa61d1a6a7cd4f1e2a3c0c18c821f1e1135e67348f471f323e6c18c82691f2a087c7c84d758e4a0c840138017025e34f46b9c2430eb535c60448e4d04ca099c76e82291dad35b67308e67063239b26b5c08901163a540af8f109ad3099c1318ea29acf022413382631cd5359674482651fc5358e046808908b535862a5856a9abf090c69ec08b1a7a357c0ae815f1de1357e69e8089011639440ad8e789abb0334065808d06ce00226adc1b302e135660448d57822605ca6a9c08d1a81353e6a78d5306ee3b3a6aac7250e5a046c3a24d539d92392c0ae8eca9a9f3b341978ec89a9b090c2118fdc9a9705cc6a4c1130609351e2a58243084617426a2c08902e1350e044808b1cca3e441328f929a8312342824d3f8bae0a2269ec089011639a47c181611db532062318c809a7707e41454d2f811234b66978d2d1de6057c73d4d2f9a5e3e1269cc22b070934de326866e9a6b009c06581409a67136432c4d318902128a697cee102c239b2696c15b02ba3952695c053015d34a62f886748667090c1994d2783b607743224d258c8a07741a04d23810a0a3c9184d21810e11943534d1f831a0372227c44f0cdd347607b8d1b831e0372139c47707e9095e1518273039e095a025c04b00f92f6e2db85b317b52f562d685b10b522f5268cc54b0ad9345e15f836c9a2b098c9204d1184ca3442689c0550269344604b923b2481343e04582ad01b934361c8805308aa02bc2ed83dc9a17016401946eb838a099c920424b851e0714131824a858f1bac16343f188de0fc2684c5cd1a0f0d0c11e833a85030a04682c0f1015d340612185e52099146e28d85f30ce533fe0548174991b0d0c6464cfd88fe132c2514cf78a9215aa67ac2d7070933ce192831099db0c9c896413783f20c3a099c137003204ca675c5e50ce933a631f857499cf12348bc4ce5855a0d92671c48d096133862708cd687e30e641f843df8ba618721eac3d5003a0f7a66fc6390cdd3376029845119b70e4c1eb4cd9a2ce18cc2bb4cd7891a12ca66ac2f30681334e24684b699a308141894ccf815205ca666c2e10c2d332e1e384b8998f080418a4cc585d60d3418e4cc3879a15ea660c4c90a7932fe26784a2997b17942e74cbb83660dfa65cc343067932d61748304996715640194cb185c20e12657c129096d32b62ac8557006532a6246850685bb021c04285ce859f0b3c16e4ca78a8232960d881ab01b9328e2648658994304ac1894c9f899e196264ec201061d32661e384b0992f0bb419b4c95855e324e0e782589923021c0428c8a991f0b5c1be4c8d83320dfa645c54b0ba113f624084fc9913022407780dc990f0e44206913e990b014c0564c83887a11041c9845e99030e2c201800298ff41b414990bc807b00f4074840900e531f607284450086026a001c3e5000601ca63dc047015931e606480c70c01189e313866e98ef06340de4c6f807601ca5d1c4f30a492d7e877846921a5164e0178109021609342c685930c892d46325866e968f0a9c1734b43873a0e6c3224687810a0a6434341c9839241d259cc39707ad2cde898853c965f18cc8b6410380d2040a55ec0d7036d1c560708714942f175433749d7865e060c0a849d58bae0a2a4c3c35b01b91c7e0ca871e930304c409b8109061d1f6602c83d68f8700dc0ae80708f7f11d4126471f856a44ba38ec47507e91c6e68d81a08e330e4438bc475227d1c5601b82748e270f6c386c5d908b51c2e282852c8e0b0e4489f470387220f5a380c03107b10cd617883348dfb191c33746fb8522160c3049145001d1bde35391b08deb))))) (q (q (q (ReplayFast.packedGroup 6 0x324623a8c8690a7176c2eb8c9110a51d762eb875c8f1721842eb878a8f030ebc3c05145a28a1d628a1c1130611205626f853c902306cc2a0480b810e021440585d30bb2204465e88149017450c40585d510a6213c8a2c087010a32f28a1d14b228a17748a1514b810a02048a3c1e704dd4516648878aa2873244408513b8c9e197a89bc4e30962444e31a9166a1b719042d0468b85e60cf2001c0030d153bce1a2819b1de5431e2d985ad18c5425e1d78d18a09b1d942678744a08f14642154fa98b6a16bc2dc8c669ef717ac2f28bd897bb24342d6890697af451c410c82121b52f562d385b50b662f725e8cbd717aa2f4234dc0370d35385e0e1829d041d31ee0768c7a9b7b12342804d238c8a0e5c50ec55d00651ed61a083668cc70754331469b81c21a6a2fec1cd043517ee2fd80db0bf91d4e02980aa8a4b0bac312400180d2019c2928ddb0002149403484031efd1c8624084a08dcf1404220452580020fe4036806b0ea613142cf85e10ce5145e0758e16880349043738d2285973d1c3b0405d841608c200ad0a9212e171c823400180da4224000904d0a49000600085250802005406880c300da01ac02e87b501fa1c8450e837720fe06dc29d8159204a418486e829101d20b2c0c4868d02aa1a9c28b81531f5128763da806d00d6409483090b1052203a450e47b580da01a47bd46ad857e0dca00ac0150d5a1ed200ac37b07f201b400a8d97a18e102486f401581a6030c01280151b7a0b9c2ee85db07b11c6e11485768d5b01b46cb4401880201b47e14401a2261494000806900da3dec0bd80fd01ce00e41fc840104ea1c6c347852f0d5a047c24c84e8a2270004036815b1f511b3e36786c69ef3058407180989da700fc0af811e9c6b047c35486bc9b9718d425944178c7e12da010c3cd19d212da000c4170a4a00040108417098a01a40338dd507f6378238dc71b04e9105e6e58409082e444a04dc2690135372e20b802100da431a42bc5d31ca1105e20183fd0002008403484c51ef1008671a840107f200940108015082e12bc6e583db026a0c342bb863910ad105e0338417000201a42628dc908063b4a20bc06d1e6e01b4033841708020fe442b512f8486430a877c5eb0b15434e2f590c9869a19d271ac067219238d470e50c980da42223dac06d00ce105c337440180da019c3da8401209a38ca200c3ff0802390a3dac7b521a641327e0c5dd05cd00067e090c900022082872c2970dd5438e0f38308a1a7100c87d50c9800241347e050878b063be2836c29723f1413603690da943b061c50e4fc180021ed27bbc5d70cdd378e1ae8e2490af12bc42b8dcb895e43222d1c1970849000684380010b46434c1fc8067004a00541fd8e2f062e378a2d1c0010a4b01b40338e328003132429290870b4600042048dcb09c219543b04dcb87fa0e9403680690042005482690dd1ef614ec09a81311f860c340ac80e702f6372c7fd4e3588064272000d08700020fe40368025002a38d46f1906c9c6b421c29285a31c6a14ec7e08f77095e01b4863840321a13dde00083f90042005409a81310c9a0c340ac866f2192039c0348f771ff205ec6e550c9804a00541ed85d907ad3f0600083f9004a00546f18fc09c6b00041fc8025002a433c6f1c4af07b60f5c2ec88569b971c6c1ab483d8c920d82292cde30a4a1ed4410c403225d1ed60368067228d14962d18f47109601b403387b50a4a208426d8dcb1c6a432420490e48a4b378c3da80d501a201b489d90e30a4a12c23dac5a31e8e212c843806d226e20f47a3884b00da019c41084db0f6a43ba41ec4af079a20f42db90e52277168c7a384d5109544de1fc806d00ce009400a83d7095e436c71950ef9c6a436e86d840b21bd421e0368f37210e019c6e745a38a5e13442d183f91e8e13bc877513387f638ba877c0671c7d434e0338e42833b15542bb4077833a01da42bc021002a34dc09a45a38b4643bc42b912f09a2434a897c40121f5215e87783f91e8e215c889912187fa4342889c06d21bd43be1fc8f470816100c27790d380da436a2d1c5a3210f100c7a045a380da3cda2cfc5a30c66167a83fc0d1018606f283ac037232141b683f84032109413684483fd21013e268268f8902be39fa826c16102b639c26f1c3f91bc540d62ee80a908bd149624685249bc73d1c2774dcd83863c426e5c3f91e8e139a6dec025002a17542e983d890af12bc27846ff8dfe10a23dac3f909cd1e4e3c987b503ce215a6dbcdbd1b9a36dc0ae8dca9b7b40d46de815f1bc540d60b0815b1b7515be0f3856e800700440028002a0670bac6cc5027874a453a808c5d30ae93f8e2648f93833214d27bec5db0cdd3dae036806708393d1e7c98f6b064e3d1c0358f7d206201a47c080d301a21cbc18c8365217d3df60348f7d1ed60c9c25f806d01a201ac81380d30e5e0c641b290b49f3318042d14f6b9e8e3e4c7b54f958bd619ca7b5c06900da428484684bf1ed53e4e06a80d10a553e0e7c19033204e160481a4f839f06439c2c190e89f0716142c4910a9ecb0d3433b4f47899214cc3a447538ea60f8c39d4f1d80da01ac78ac5550b413c4614880768d171a2c0074f098c7e190c0ef4f03821205ba77cc1c3053e003a778c04701da01f2770c0d9019206f276ec0ff02be054a688c28f1a213b6e1d086449daf) (ReplayFast.packedGroup 6 0x17c48cf4e618b8a1324730455f8742157a92dc43b230f11cc30a4f01a30e15ea776c1e10605397e7768f0102ba397a92ac4950a01493e1d7847f0949493623f8d80a497144429a5249873211bc21d523d88e6181291dc0db06c9478e55691e314d948de0fe8286a4670bac918c4870c4948b61a1833ea45729fc5268a29150248a62868f6489fb13f41a0862f1d29489e3178340a44b0b6c30e52238c9e169290ec19b1269486e03e8234a433023488a84b109660e4c0918032a42f192c74a52158a3219da900c0d906c9475e239861a90ff066c43f51b18b6616d45f04caf879e32ba8d2c4d50cb131063338b50900f000440347e780021f9a4cbc3c1025e12da27ed1b109fa02a44cb8c4102e6344c09a828d00360a8c12f4c41805a00bc12f80db0881290e089922e932f13f48d88a431882265c054823d084217443108d4a997f0d0c18d4c418cd23de4620894d1b0e250206ac02501a931063348c41197e452e37e8c2e997f19a40548cbf0dfa2ea40b8919d1cef06641b74cbf890219a421086fd102236d462f4c418dfa3132521d1b109fa290c8eb4c2585b20a325adcab324022a825aac13502e52d36017801d0269265e3348f79132d035606a8440951f06f40b84997847a108473b8421047a265c24080a902e6044c25283a52069290e2398441072640d24cbca9319162a3a27ed1b1197e08f421091a5132e290c8a58c8b197a30944d084fd16b5290e11e84212296322c65e8c40932f32fc5218421132e2d349038990969b08f42108b55240e2d325aac14b192d265e8d88cbf14862d544cb8c13023648ba8d2c61508e60abc90a4a43a36232fc521914b948e097c06d84411f3b0e848a54e4d85463e72523c1dd2349290e11e84211cee291c6458e4d14862a3c0a58970948f291c549897309fb052c27e521584be00c422051f194fe47c4543520f89b2136c5e552098b5a19528cec34d164932fe8ce8cbea3970f0c7284a33869a28ca8cec6691ef1466e2858534a2970e4c2ba4cbfa3d63b4c8d8823d084232fc8cd914a997f483c90a919d2412361c8e58cbf187d48565588d871549483e5578c2d1896269c63a8cbf890232fa905c4730c0148266269207890213e28ced19d185d48168ea8c4ca4074754625520199de2a5a8fcc3c322ad47de2aa91e489f3146427c51f38a92169c2b4514585ae45128f8ca8919de2a028f6c5490a4947ae3238e94a3cf13a489651e58c9e166a4d3c9a7023630b28f1c5f11b55476e2f285f118b147662f285f11555475e16c8618a3ab12046da51d38a323d928e8c473239f0b6430d51cd823621ba8e5c11b133d469e23f91a6a39311cc30c51c7855a329a8e1c0d7037946ee1f1858aa36f179433941cf839e15ea8d9c3ad22a146c688e8500a35f133448451ad89ca14f28d3c11b197d46960e78576a347140431691a18cce19ba8cecd871845466e64f8c8b197a31b28cbc11b0945465608d8d42a32713248a7518f8bd619d28c6c3d108bd462e0f08308a31316c462851878a8e17428c1c11b0611456e000879ca2af07f42be514b991632f4612514583fa0a32899c5b51cf13e76157861685570754155825e9f23046c67e4efd8236066c77e4f798c9219ba769c2d90c3939de5418c8b150d39862518623060939362e886210a960cdc5214d6989ae136453646f189b222e236ac1ff0de11a1e0c18686820f041c36a46c381ca1b0a6b2c5a90cad34460728d109a0735a46b24cfb875639322c9c4770b2533e6320833c99ef03fc769409b8082026a678c403226533be2f28e6097b716a45ed46bb8baa187214cc2990d751ae607586b8998f00fc7bc46d98b4e33da09cc1950db102161908cc68107020c333808719f6452467c808519e248dc67781391a0618e431891569ccf0bcc19d45ef855617ba430c45304fa1e06427875d015d1cae3c080830102021c3958e7290a7096415782a30c35209621e843b091a1e2e1c984b68e571cac3c0878a901708bc30d478b810202140418e688ebb006c00e875984b2036c21d472b8e5645143ae86630eb2202c221882501b60abc21d83990f152096331880b08860964018843b08e611bc3c5c087010a167c73887548f031cac8a287810f1603c43ac8853010e021482880c70cc609640e7915a8f171d64429880b0106021c0428f9d088602bc00d866304b20a8c22180af008e014411a47818e5645143c5880b08861e04064878f887a10ec1cf85008f031d6440584430eba34ac057801b003a011c02888610876036c23782590f021e3a400c5010c860d023c0c80b010602142e98e671f2210643c08801075220923c0c1e70f01399e04380810895218600e804f19a610fa427c0c701920964018843a8f1745143958081010a399c430878b0ba6451c4274e679cce39dc0418087010a3e7273bce670e5645148a588530cc639dc0638259039e0b8c8adc083010e020473980ed046939de395914510a6399c73b8081010e020c739515988f20abc06e4e778cc6202c22180af0036011c0288259054608d2733c72b228a202c429844301060214238843b006200741d083991cce3e7a738c54f0ba1399e04180810cc6097412c80c7055a0abc057833d1cee39c4733863722af16242d28754a297202c42984430f1f1e3c2ef808701020214137844b0ba207841d285470af1)) (q (ReplayFast.packedGroup 6 0x1d748a48421087a10fc239839324ba2e045b7854b0c36167c735822508322d9a509cbf50d5e0c04509875d2292108421e843f01b6036423983a11916467c11e85f1145e30aa509c6af0602284c5fa8bb90ebb17543ae4bb98a964524210843d087e11cc1c986eb17722fa45f38e6b17752fd65fa83011982309a5fac3010d5e2fd42108bff182e44446104bff923610848a48bff233e178488886590cae132495c8c018c36167c112841c97ff35946b88c1a97eb0c046138d7118312ee630a91750b3e175c0f3928894270c043578bff0d5e2fd450983010d5e29fc8a4843d087e29bc06d80d908e60e4c28c8bb897ff25645414bf586021abc9154bb9949a28a41b2834d215e41ec1d5880b0832297a509c5d509fa284a554c5d50c2925662e98958954b175437e44fd8baa13f254dc25906812a661d7872086031abc18085d5087e10f423985d701b600c412c80d914a621ca53bc62505d62baa53ac54b0a4a2732517c365067625c631b859a860347ac18089711982253a4b8c3010d5e25c20e7c559039d25c6210920712e1285692f867292e331346998c36860347ac4b883010d5e284e2a0918701aa02342208c83003a03bc74a80ab0c5e0d048e3833c86031abc4ac830094231bac54d498f8be219ca4b0c3a90937135c390430192e21abc2108a110602120464f8961131d0c0621083011412263c0f386cd16150c06509854b252e196424d8625093e0c0468c4a139a6630ca508ca110902475454c89618a961744312823d12c128465468d33152d27ee1b2916293f3475458349f1940a475450549718d5e13f44b849ef987e475462949c782be112a4dec3af094926c612c833a931f31548ea8c42931b079c6b04973a4a248f24b8d18708792586174834092b718dc320859a92b33e748c3844090e70d9419f46af8d5e4a4c2ea85d30bae4b0c439895917d626444fe80951846079c94e826e92b321cc94985d70baa4b0c35789590ba6263c2eb895b03ce4b024acc95910e64a4c2eb85d525861abc2e9842112be25840f3897103ce175494549618baa49242e985d7084227fc645919f13f608f42f091e50b3e190410689c906760bac65f495f92c22be24acc8730d5e4a4c2ea85d312be25624b8c0952505257e9248421177125662eb85d30baa25649248421233e27ec2f0859f2512294c4ee4959a49210845dc89f890e74a4c2eb85d525861abc4d98a6f12da02542e98a83150e175453792490842467c2f085f108962a141d283ab25011abe94985d50ba6175c21092c30d5e21cc4cf897312c649f44c648738baa174c2eb8873137a046c871811b13e121ce6008aa51426025408d8169033233f494c46af88422564439924f2526174c2eb85d52586257c357897f12c30bac765830492bf21cc4ac809508421122439d2930bae1754961895f0baa21ca4afc6af12b24a4c2ea85d32536046c21086eb17ea2ffa4acc95f12b210841d7844692b34a4c2eb85d525861abc4ac811b1a86271a4afd2930bae175496186af12c2174c4af811b234e398450a49618bae10844b889b113721bac4b049b9875e498a4d8c5d50bae49744f749718ba6175c3758a108d5f4a4c2eb85d5258649242e984210d5e26c44dc8a2f12e1294e170861a945f108494f497194ea25c404a8a2f14a644ec5544a5388960e941d48be714c928be52990c90bc2167c3318800937328bc92789b8945f17542e98a769373174c3758aa293631abc94985d50ba61084513924f145d1abe94985d70baa4b0c94985d708420cac2e985d512a626e435789b0a58b144433952c38eb22002960c6cd12f14afe2f0861a996715f42bb83d1196545d6181862105d217442e5823d0bc20cec30d834322e927ee4fc925d13f54af60f386cd15f94aee170837ca57330642db8bb68d631ac48f75251a4a2187295bc4d72569496630a92590c394ad62888532a567495421988010a0218fc32186b3067a15ec156845107a209640b8809f00463992958c5750afa190435952af874a4542956cb1324ee283a955c64325531444953c33d254b0d0c33b52a3869a487a950c2e10d754a7e2a585d1253b08f44004b5585c6186a04fc09f16a94a6e0f39182a5331504629529786120c1431184a50ace195a519ca3314ad4a56157833aa5273a543168500871b0b8c1c6529193fa2bf493b8c22a51f126c182528d89ca459a942c3a50cb22f9c32b840517792f9e32c84c908292ee65f3809508964a141d286590cae1324202841517712f9e5f381e725170c0c1758ae8a51308344e4928785d6454a942c1e72507467c13885e10572186a940ca5f0c36167c1128418a4fb079c1d7927d135215b430f85490942268c93fc4c90b8949f62b6861f099e128293dc5e1219149de0f386cca4eb18dc32f524f875e322c2258267212d3b6e1cf8eda93e327c49278a12a4e706742cf821d0c3549c60f0819c97ff30147308bfe97eb330408d8d330612079c5fa4cc19982196292dcf9d24b51bae2a785f10b951abe64583af233e0a6c2259097012a024c0e286af0dd51d76210925f233d1d663ac875d0f022d52937c2b90c3939367268258a4db02541374759805a00bc3ac49bd937a2a9453c83af24d70254225526985d63bb2933c2b9050d49962d48654a4c7046c930c3050c46129292fc5e10c2929de53a8a7724bb) (q (ReplayFast.packedGroup 6 0x345c5cb4d7f8c9235fa04fc09f254f12346a98dbd0a0a11c46da852aa5070f348e5c3930875301e211899e9767192433482f90ab219125d8c42319dd131e10f916c813f4a0c04f91cb17624a0426383c7256a144426886730bca2f12263c50d133e108c26391b7078e0f342688bb2898f14344c791b7079a303460384870ce6131c2f083e123ed2ec694183c7013e2ec45e18511254d2ec61d2850d1762113429b808f033205c25d8c3c7079a2ec4953c4d10a6534262a785f11a1219d2941d2832396027c94092a70f1631342888f950a6649fc62252a7989614444c78c470aaa15e49348b08a5074a0c04f52918686173411e833ea507143429984c90962190c95352818c9248163348d7ea39735c404f518b899212e28bdc4230dd5447e2e992b09cc30ba41814c3f8ba61bf204fc09f125127ae31a84a922cd266e31a84ab22cd027e61f8e6113d6027c64483cd17f6266c63084230dd644ec62c4c3f9cc2027c5fb8c3f191317946444c2d8bca30b488f4b7396e643245754c3fa08e2fea5fbc5d9256127ae04f8bf7074a0f341e3917b187e108c7c88cbd0cae0ba42dc83030896099c4f54c3f987e2eba8bdcbfb221f108c2234f91884632f411e833b068633aa730c09f18ba30dc7308c5f0a32121c58782eb0cee18941a185471f2a19cc62b85e10c9e1674331833e9ccb3d945874e6198ba2fdc1e38bcb187f16e426a865497ef196461f84c90c7e12e42bc81132315027e33485d30dfa027c61d8bf7078e2efc8878c35033a07843668b0297ef19a42e986fd1cc230ea294d0c91605027e04f91550a5219a42e986fd1f22108c5fe8e65078e2ebc8878bf7033a07843668aeaa21f16c432b4f918cd2174c37e8f9116261b349388a2e9f23174c73283a5078e3e440ce81e10cb20c0c175910e9f231bac7c8514b8b421674813c477227d3e462238bf69ccb174c73045298cd2174c37e8c5f0cb239841e39282813f023404f84710a5236d606b819522c5027e17f809e95eb432457a49a38bb2472a3c5c5e52589027e180809f0f1636f421086eb133e36d42f28d570b9610fc2a38621073e0e4c25b811313460c1a6dacb09188e0bac6ab8555060610fc0f083930af1267e2868db50c3e17444cf86768f170c046de878b013d322628c86728f17108464482eb0f160bac2ec83cd253a3bb42bd4c8999122c426abd29d2515322665e8c2d99d6267e11e922c8f170c1421f8113073e1e2a4cdcc391732474c58849638bb2394227cc5d9079a394204fc09f09f24af4948899b133e3e444b1499fa57a13e404f92911336267c0f38f912501267e7c8899e9337282c4cd929b18a52fe60b9816f0f0210cc6444beb85d627e6183826f011e355a4f7c30506e62646089819902dd027e95e899117f2027c5f5839f0a0227e204fc991257a2fe44f7880124aa10cc2808643067a39ac00d8023013e39940b789f1822633f24f7c421257a13e44c88bf913de27c24fcc4f9084227c421089ef93de079c36689f897f348149558500932349f427cd2c309f20e9495e8421185a2644505899b24d62fe2616d2c309f20e9495e85d907864b241808c2d0996409a616c669185a2ef48a584dd22f54b2660e926313354b0e27c8393257a2fac94fc6490bb23a525f5d2c3087d27f636689a383c215e227cc4f9257a108494f89a3132326444d3c4cb256926464fe8beb1322025422449a3a53e0c0495e84f9259217644d38e51134633f2965c2bf0c1d268e08d8c691345269e4d38cfca59317646168e5118d230a294fc4f9257a30744cd811b1a862c3a902c4212222304a901c5550af113e695e84f90eb320043ac85d9256513e618092bd09f24b24966843d08e645242109203259648148fb929ea59730bc8fb92caa59b13e42ec84211ca2480c94fd2cb23aa4a7a965cc13257230a2901d20318594b266b884f8a57b36f495e52c78cd200cc17c8d22a58309a418452bd89f21084888892ea57314347ca529f988a31a62f592c489f3108461b848709f12f7e5ef85b30b722f4a5efcc690b6e2f7a94ec6410ab239aa94cc1f322294a2e1e692898bb215d2942c50d0ced4a0e26a8bcaa5031b344c1527d98a6497e50581e70d9a2c3a92ec5d71d29496e50f922ba4ee2c92903c6050c3547461698230a38f138429e518783ce34628bac1e717d142be585834d172141ee93b8b12996b2c2c93b8a0890e703c40554301996a0c0421e847314a632d4180843d08e6473c65a8301087e00c421e80db04b2036406d88729f3b01f411d497192e239ae1a0833d055a0962730cce9187d0c061808d658c9632fe2ea8e94996b36f41804c5b85d62fa61838be90ad930fe65184b098570eac7364c1b8226350a60cc55903e615da5ffc5d324b52fd62ac81f50aed2fa61d28113096d28be3758c5a92b303ac6e6475d822632d2357c05900aa12da180c6af12b228bc2ea91eb060113f695e89fc86030c043ae8c2309fa2a1c61786af13fa079c8a483030c424a142b644fd89fa28ba5f3c5d31f392eee1a6836c8ebb28bc3ae866915492dbe1a68d28945f1abc5178b6e9773174c30a4b6f8d5e10f406d80d906ca02348e89162839f073c12c4a858dd62a123aec75d25422dba5c0c6370b412dbe3ae86af145f10f42398a528ebb1abc4ac875c9427134c60d475d8d5e0c045fa8a13170a) (ReplayFast.packedGroup 6 0x45ec62c4845a53a174c96d857705d23bb2421c09f172e210c42286f90a123992422ca0b172e317415f809f183a4a7461b8481108a08f4135826d03c2023c2bc83a51b0a05ca422c33f06864aaa421c09f183a210c42285d302a24ac49578bca909b034406983651765212689b85091e8e07462ec92b107a2358c0e84485890212123acc529170d1bc635886690bb21bf2358c09f253e02440e786b115162a8437887588d6335c43584537819214aa0e7d29f013e02440e786f90a1214dc424884d099614ca426cc2f236e30c2424cc5f236e318229bc09f01221be4284929f039e1ac404f8d330a6e46dc400d1170cb114de57e82eb100214da358cc9f01224a7c04f81cf183a307c35886f89003264418247598a7214cc0cc850902e220043c08502839f174c3ac86f9039e190c2828be7107311c421d41cf86820cf415681ce906b044c0b7481f85d60afc4f74759a53a174c80892db07960ee432182f905f644e421d85048df31d6428146b18bca122a048c0910d622a5c04f8c9f14fd1ac604f80910d622a2c94f8a7d1542120495e8ab08d634a7c04886b1013e1be4699881e90470e94390481f9af629ba37cc09f1a662a1a362cc0714dd1ac604f8c9f1501154e54e87a714e61ea46168a9f02a3174c96d92b105f20bec6d84091813e4a7c0488151182e30ec26585528d0b4a3c6cc4553813e05446268c17161611fc17584a11b320e9408b8c4887671ac42de41518766154c265815083cb085c2d041518766154c342848102b20cac5fe884d1092283c58986cd05d607940f1815106091a162658c5e8aa70ecc39083a50d021a149228d7b0aa51a165fe8423185a28bc42b8c608d03317c28685328767027c6108c2f1af62fba048c091076634cc04f891a8767027c64f8c0e81234a7c0488c9f076519e62e9819c8aa31784245c5090ce5121628c84fa8907174c2be43b39ae2027c1fc81590ac20cac411881f13ee30745f2842315ee0bac182830303ca078c0a8861f0912122c2e8867904ce1be41d9844a82a3448c3129119030a154407f815081234a7c048809f14be120c53e8a6d15161b1454b44838122027c52f865881234a7c048411d8752454208bc55513f9024604f8bab022e34cc3428bc71616313441a883914122fcc26b83a905d61284253844d0a66111c30f8483090a047404884650a2a0c0c0f182670d0217342fa91ee8d0b49142a9896123aa2f822a9cc0b15e6267c28682eb017a170c3394117813e2eac0ac832b175e2c4c5fe8bcf109a21249728c3b18be4bd417583a922461894211844b1ad206142a98551007e045c0a8c151047e1a125d7c65909b6483c96e8baf177e108c61682eb0dd62f341818bc90ba649c25d5cbb717562ed46d08c1697572eac6178c0717dd2ede5f28c21176e303c60e84230cb2195c2028446a5eb2ff49728c3b2232317a979d29d0d6639ac00d803107ae15e2978c16f02e603bc05741cf839e0964977c01b00620f5a976c04d04692ef65b483a916e12eae32c84dd17562ed46038bbca3ab108c8ea52eb8a12263a922c48124894b4e101857c9e3b15d42ac855725a51ffe1de87fe83a34a742ec85750aee0ef40e892d28fff3c743ff8576a31b1764052918ca5d32c4c26b8ae686370bac18d52e1a5c22dfa5d9c33d067e43e417c8bb2a5cf04d496f52e5987612046104d69894a308252fca5f14da2a8426b8a8a94bf4b946b484dd14bd4b9653184db15014b8626e8b66a5bb2bdc26d8ae0a56724f448684d7124d4a0e2198456a26f17649598502a21f000439d50f9803e4b62876d2cf06752abe01181df04aa03723fdc7fb0996134c49347fb955e133c3fd4a47948e2ece97092d2955f308426a8bb694bb44fc2cf4805805239aa3ffc1f325a51fee2668bce81ab035422b409f813e1fde17980c382561acc189409f81860f341e387f725060f4c1df809f0a464b942888f47220243e425484af10264b4c5d9865b21351fde061928307a60f1c1df83cd14ba0bcc0958813062607dc96980010fee20143ff8d7b0ff5297606183cd078e19a49418d7f077e10fc1d2809f221e13bc89b90ed21f629745588a7d08462a5a52eca5d155d443e5468a73221e2a72941c48d1b7a1414238928294bb4b742dc8a5ca5b739ac5238340a26f13442698a6ca23f032c6da507f824612da6abc54f0bc61732061d2a701852fde238852a8f6316842cd82190c01030e3d88d5717ee0bcc0958311096e204c1898323091e12441049127018641fc96d4bf78f62355c04f92e517ee44dc880c4d1114d2fde04f8d57256a4b925adc5e50a22440252eca5d1af62982557ca7b152a35ec55747b1813e447c5fb87b102562d6c94c8658a5cb2a34539904715394b8e53d8a95180e2aba970c0d304b14a6626988aea4130dfc11483808f6312e427784b70922123c31f881317ee447c04f85790f62449c033806d08311ec65ad863509921ec478e81f325311ec63d8920911654b7e966833d031a05ba94cc20322291ec610187b125314b7655785b914d12d6e5588a9714fa108c5ad50f58a1a17c421190f4a5b702bc0ba52d9867a0cfc04592cea5af022c19f52d58182032c0de8d44a5a74b3c73552d189aa240a967c2f905f600ca966c16f02e603bc0de52c998ea0afc50f52c396162bcc59292bd8a16448a955cc5d1416)))) (q (q (ReplayFast.packedGroup 6 0x10d496745298a52213c2468842909f14142808433223e14aa426c2f30d1620145918db5031a140c424c45302e120de193837e906332bc1dd92ce90531b3445f48238b6a263240fc54b0b9920662848f93012114a61798528900329b473547ff8996453a3f5c423233d1e9e0f383028f470eac2238d190842079c4ee8d4113bd1e3e5b48b671492276c565848d03ce316a3c0cae513da49dc534475983ce224a37cc1e7212d183e48a88a9111e49dc46045538c3a08ac20c45298d661456192852683a3044c26484a2813f006c01681ce812305bc0b8804f026901de294809100ee027c28a87a303a114a628a80770aa602443d381d183a2183a28ac5150a520242358c5030f1e1e0442780d9151d154e048809f0aa61ac442485530122183e04f86f9223e183c59186430d032fdc282460f813e1be4358911f0a56033c06d80c908e2458c72a850506ee18d48b6455385e61acc4f883128a530bcc359868b0682149c16e868b05e62dca16ec35b06ee3954064884f0a56140a0a8c10f028503561a1823d1ccd024694f80d50ca6024417982dd02a20354329809105e6154c61b8c390a5245fc5c345298bca14a22a9c151013e03542a98c9f1839154e0a8809f01aa194c048880105e63e444894151a53e035404f81511a66248a0a8c0d50ca60244179815105bb174c96d4151813e0354329809102a20b7417985e51a6627d4965917f16f90b766998c1482a3027c06a8d330a1a46dc16e8bec81ab035449c80d502a2027c6178c4d09961a020a8c0770eb222d206ac55301aa183c0488a09106e1fac0a88c4e8fd70bcc2f292cb22fe2e42307c0770eb222b22a9d29f0c1e03542a9809117fa212c0a882f31f2231822a9c0d500ee1d642a9460fa53e183c3f5809105e645fa3f5c60f00ee1b1433487eb187e22da3f5ccef084622a2362c2f306460eca307d29f01aa027c30780910d8a2fbc414842319de054461846c58c1e024428680d509021fac3628151224620623f5c60f19de1e7621189188d8b12048918c0c8c1f01dc04f87590d8a183c31b86410f3a4b8c8b390110992208a3cec50d236d183e265850d0a6a0664307475985e61d620a8c2f3100a05423acc32519391bc610085788c1f39540628b2281ab4a7c06a451585e6176496d449b86861a2a1d9c6b3061d035604f80d50c1e024206ac0770a2a46342ec8d6301aa0ef437883b30f4e07421d9c3b30a2a46342ec8669187e358c06a83bd0de201dc04f849b13662a1c54487591499126e1d98515231a17643348c3f1ac603541de86f1074a01dc24d8a93136a2a5452787598bca4b2a24dc49b00ee1e740e846f18bb2291c66a45158a2a01dc04f86f10c1e29ca378c09f0a2a243c28a86f1256e2eb2378c515076601dc3788a4b0a1a3d9451346f1813e183a28ac443013e01dc28a860f85e64bca2f9c12704120c4a28ac51514c62a745408a8d0752108c390927f1421145628a84430be61b1454345f392c2301c534451594fe4adc53043b380ee027c94f85150766298c5398a81151a0ea4266872087670ecc5388a790a1a1d648db8a7a876717cc3078961150e108c8f883b31509183e534842319de1bac53583b314cd17ce53f811d14c1145619191e6858310ec00e81cf826a4bc203bc2ff039e01dc160929d0cbe0c9c67686370d6639ac1a0857903aa104c11b45138a222852160c09f253e0b02242c32719610ece2e9864f10ae0d560ce85f322d90b766038c1485834a7497982e9060a0c0c08981e10af24bc4029817280ef1ac404f80770df24a74284911f1e8e0744591864305f61414238843b003a0e4c37892f080ef1214358809f103e27f4426857f0c9e1ffc329856113222bd403b85e505ba2e0c1fc883113be2b443f591b70cea1454289860b0c1e0d5416083b29707179441889df16d22dc45de84d7089a1284307861f04ca1732418d0c92596272a03bcb09140e20c45c782eb00ee1b3257acc15145f2df42f28af49323267c2868423132246dc5f6484d93fa207c242884d145e2bf42f8854f252219d257ecc47160a2e2c577c5e5219128be4cf850d0846263c5bb8f6515dd03568c685d901aa3c724fec6b10cd230fa2f9c0590aaa0f5c1c8821f0b4101de8648f6522a636bc0f185f50be6145403b48458c6e45b240fc4850d62027c42289fd0c9e2bf44c88c4b171a281440f8b069323120428691670992128c4c885348fff1ac432785550bb246342ba8d630ffd27f642289fd145e312c5c6881f140928be2868a2e909b46342ec92b103a20ef44264afd98262e0c9148afc972f0cf45b9cb23018a063472a4b238682339419e4b13857e1832536c01b005a4b9a517ca2f1eca2e843394a2f96463e5458e4a0b874a12824fecb0716464ae458e49ef879615e2421c643092a39ac00d92e68de3344c2bc4485813e1ac4378875913de210c2f28485185a24a424586f8890b027c35886f1253e1d644f788430bca2f948db86750a120d0c37c833f17e208f424284f51979210e35886f1253e1d644f7913b108527be62e865f0c6e193c19e8c570686463a421c09f13de316497586f88eb3174c93a92da8de31bc404f8843108a1d6437c8509236e14245cc8f6516211d66422809f13fa282c2f28b73185a1d62505c84518722fec2408519224527f65f28c1f185a303a4f7cc3917f6) (ReplayFast.packedGroup 6 0x497c54e426b8aba030c321849f04d6132425883a50b86461c44a426b8cb209aa2e1c0c305e61574457449f9496212c2ae8a49093e27dc500848114e9127e24f85c29497152c2ae80c305e60ba45408a4923fe2a322aec09f0aba292c269894e949719645254a699226287a525ca690aba027c50f8a4b0186190c4894a698aba030c179809f0cb22ac2525c55d01860bcc1c7884b09b213f627e8a869493292406149dd89923524259455d9ae209ae04f826b0a96030c2ae89d3149248cc504455d84d60e3c2a580c305d2190c8ba426b81860bcc52540c3818609ac2ae807724f91576135889514d2030c2ae89dd0cb129b631f848f229528762ad8a1c94d309ac04f92ad01851b6e2ea86da93ff32e490a449f83ce127a2aec84b071e09ac52b41e58aba0792425c659071d030e061884b253227fa061c0c3109609ac4ff8a57899e2472519c3bb096d27fe32c884b84d6027c550826b013e0e3c0958313109627f44028a3293bb13240f383091a3225c6089878e84d735c4135491383ce0c2418181130c42264425b478f874a12e2135c09f12e227745258341047a1e3c2a5826b03ce48cc4e9478f943e1e3c592426b949613cc1c7864b013e152c6b085cd04d61b344e9426b922609ac31182eb0c124b0c65f89fe9497027c45c49dd871e027c4b892a71412313454b81e71616152c4ee4971818625c2519c1ff03e2267c88a84b709660edc277499f83e207fc01949719ae20e3a2fac365056a0ac42cf438f813e01dc2fa8c55184e31ac519864305d218bc32082f912e2310c240899f071e276a4b8cc6b0a021414284898f236e19cc6338c6d0bc232fc9248970946717d4507c09f00ee4aa462a45f5813e28cc50785f520f62a82519ca33013e227a519ca330bea4aa417486430f4e027c558854b109e47fc54b4a498c86213a50ac5d508bd17d62fa8a15148f0bcc5234a15813e29245258b25142a2c2a525ca4911f60d3433b850d12652926179880506822c8c11e8db50a061084645894e948f1acc6044a33813e249a506d22b156127fe5599277164d27e693b8af293e335843068263103d10061478400933711fc2a58524893f346424f83088d8327fc54581e70d9a2c022fac09f12790b762ef866e813f027c16e852980ee24d204fc09f05ba24e227dc99b233d0746192831103a217b204fc09f05ba13ec4fc8a0d0a96121c28c912314ee29ca27dc2dd013e27c44fc8669154a2834195815906d2152c2438519242a1894294867309f60bbc17585f50d8128362a58a8d14022c0c0f382eb0c4a277423f8c0e93f31b144f8c2dd13f2027c2a58a3313e228048e989cc93e30b7404f89f913e2152c5198a4703ce2834366904715d5291e5248a8c93e30b744fc809f13e127f60168e6a93e319a45528a4713fa27c46448a0c9493474c5164a47970e32245cc4a33970e29449198ad2941b2a3493b8b0293f30bcc4fc8b730d1527e63348aa505ba23c44fc89fd939a2bbc50649f985ba027c3348aa511e227f4733823d103e17944fc49fd8cd22a941a18d1713f32c448e98c3893e32c4493b8a9e900311d42cf47a38992459a2e1d27715ed14a68db8a9e813f0b7432380770a521b1474a809f109e177c31f864322ba201419e83411cd60d6c1ac823d0cc6008c06e84330a0611e423a922323b6207a28ac4531a950b7603b82dd128201dc16e89f90a2224ac4cf86730b861e8a16ec51513e20b7440049dd85d6149423e8be890032004519911113ba1e8c11e86211226226a400c54b13fa14448db8801140e49dc5844a33960e49dc502409f909e190c735848d0cd22a9404f478f83ce2faa16ec9f10a2a01dc334884f0c6a190c2468495067a0d043c78aa505ba45b23c7ce6b00460d0419e835b0c8e3a542ef915d1a1e10cc281850905fe1e3c0488fe30bd927c628a89f113f2144445a8a15131e44ec5484a158a9627f63d1899e93f314544f8884f0c86123424a8e6b0046006c19e835906b60d0c1a0813517f2286428149f18d8a14524f1c4231915200619382e1254a0df23c7c33d1cd60ddc01680908c1f132c926451580ee14a428a860f0f1e24ac4fe89148f1f2e745ba8c071711183e03b851510021e3c4f1860f0a1a301c7b2850d243e277488886730686198c3d185e10a8e152419e8b1d0c6e16723d1d21f248e1e8c05e49e393e227e460389e293f3301c52b81e7243e0d0c730833c93e314345bc854b090e19dc31287a386860ba419e478f9002145429489f1149e2dc45c689df03ce14442a5898f212e2e2c5be87a30cf61e3a400c9f910012846211924e93fb14346038f65119927e6286849b0ced2006400852913e314447b288c4900327c428a88eb13f20bcc40288ed025620024fcc4cb153127c629488ee93bb48b490f49db8a1a19ca4cdc421057e09c40478d19074a11624c8c3a50ad925861a68b169227079c4fc475d9de208d228ac9130a2a4b543ae88009227145417992d50a52148c3348aa50a22487c1a1833f22c60a8c1578a3312260d344d58a350bca0afc838491396b62962400c16f259a035c0c691628a2b39ac1a08669154a244c5918255018a0b9c331801b0d6614544008e812435244e96f85291cd600c4016899b092d1ac63348d251cd514a6294884f0c861ac2427c5010a0a447c5fb46b186821ac488f8b229087)) (q (ReplayFast.packedGroup 6 0x74427e805c89ab135448589090a2a229a360c4cf112113f626784fc8a2b16cc4c644fd9b0e249224fc4cf09aa23fa0e8c05d03a2127c26480770a7a447c27e852d019e036c4fd44fd8cd22c8c32182e90c5e14143c085150cdd127e02e84c900ee1e8c31b83390a890a9e67382a683a3017426481d086b7249c266890c83a301dc2a282f309f9017632c805d00ee0744360835b0366151403b84df09c2253c486889f03ce34641d5891886b701dc42684e109be201c1ad82e91a92127a1adc077109a13841ad894f09be13843258cbf1046138444f864b197e13843d34823989e28244118bc68d830174426807703a21b04421484da2ca01da421c4e11171017632c805c8f2706642a242a7878245e425c848f0a8a14f40b5913508b1017636081d10c9601741538cbf13ea190c31b82f9096612c409483a522ce082c1948ff10f26277c90c90950a0a210c50f81e71561210e2118a97230e2822153c6c100ba0a9c19490988b4b3da485084c5211513f603b833983562c8a153c05d03a2192c03b86690dfa177c4fa864305f20bec2588caf0776113c89c853d223e1c2a02ec07703a2138436088430c86017425b83a5117213f468c8a6880bb017442182f90d82074403b84e10652137c3258339197e04a410582a71a8a2132153d211067e198c8e8825880bb210c17c86430d82074403b84e10652192c19c8cbf09be0e3c72a81ab06ca0a9c15885a50252484402e4843867a07443258339197e2dca19cc1d10c9619a416e884303a201dc27084df0672201c24f47a78f4e0bac6448b26909b05c4426916290871b0403b81d109c20ce41748113060a22e219cc33d03a201dc27084df13e2190c403838f0672127c2d2c9f902e50ce60e8864b0cd20ce416e438f818e03141b243398d8227c417c81d10252082c03b84e109be201c19c832b22be01f442185a50a82447c1c745a5895e13844fb83290c8218dc26f8159035605ac4df83650842452415382b5056216944e586eb23c6079c50d48438c86354c421850493f334ac25b49f7941a287a4fac0771646447c4f9c1ab0a8127c6334807703a2192c33785df09be01dc3598e6b0682457c00d82550cc60b9c90d49df93e6079c53e49dd87220fca4e5cfd31fc23a1c7eb8fef038e010c688449f8c86204c24f49bf895e05ac22c48498472012c11946f98b5631ca360c7f703a10b061908cb083a319640e842ad933e0c3a0e8c1d1055a21243178cbf05e60b0436089bf24b6152c37c8481139614944e946f994121be45f949cb8e420ebc4fc484983a20ab4317866910920b724dfca7d156226fc5088a96909b031c05748498c5e0ba432180770cd221340d9866f1092253c2a59231126521264248504909b0bcc1748781109a272c2a58c4d164a474c5d449cba46232d2426c2f305f6190c03b85010652024429d90988f03296c5588ab315de28da27ec1e7113d0ab627e80770cd21bf42ef82ad09fa19a437e85df05e60bec048807705e60bec0d586e50f0120c617d80908f0327ec169861b056a0abc19f42c185e60bec32180770a02141428f82c08dcb005c09a881289fb1b9403b82f30c6e4a3427e847f0f011b963178077197e0bcc174884d0dca277c4ee88311395277e240854b0c4927764cd88c493972a548998a60909b18bc03b8cbf05e618dc4268890909f178c8dd484da2ce1394455884f10462132427d27715bd213693b8afe8dcb19a437e86370c86140428284530dca05c23c0c4a1075a1e022e1c5090a7907460e885c3109a493448c484d83a2249c2e1c0770cd21bf42ef8b97055b06cc24241d183a20ab44ff835b12650ab61568ba913fe313442692c9143e01dc735834104aa08f42e181ab02e2023c13642ad8cd20ab42ea8d37109a213c33485d51a6e27fc0478a09152e079c1a0823d04dd21362ea8077109a008c73542ad855a27fc62790af19d50ab603b833d068208f415685c30a42140c2108c8a909f175422d830108e2320a426d293067a0d048af851f0a42343a425c32306fd20c641885f10bca20146234831a35a14a40c7852d08f2139487e48058c9e4a320e8c9ff03a10e3e91d852c83a319a403b8aa503a206cc1ad865f0c9e14a41c78bc31896311427dc5b507c61524877438f871e13ec62380c3178913ee27d8a0313d2169c73c452989ca151227dc5e5013e27c42da83270cca2f021c7c38f13e9128e064852c871f305404f913b18210d6e19e835906b6170a0e8c669154a1bf41c781d10c9e128c27d8b071896434c62244fb9a122bf2251cb8f171a277c04f8b8a83a301dc33486fd071e2a9440281d1140a2c1c625834d1a2d074603b8669154a1bf41c788050a52074425192772192179450344a393962c240f385e509f507462518a2b08fe0742251c0770cd22a94402847f0cd22a94251811319e62bbc54a4805971e2e344ef85e513e216d48b384e516d114a633486fd154a14a22e1c80500ee39ac8af802301ba10cc28f85028a530e3c60a8a2f18250e3e4fe8077109a2c8c0d5809081870eb42d58e6c813f169c2f189f080ef030c29480c3013e01dc1c78c6b09a601dc04f80c3071e1964635455d85d6277432c438f9ae201dc061809f071e1574321884f188614346038c051aca46dc636455d8186283a24fc831096d09ae683836c8187157406182f304d6) (q (ReplayFast.packedGroup 6 0x6644d28545151e089c06380c90a8232448ee84af0952032432584a30a0a113c4124b67806200bc5b34a8f8332269407a8384834b05ec0b0803f151e06925b3c2fd072d26960cc89a496b7403c18c9072934b013403e84130a89262e4c585b513492d2e28888ae968b012409a4b4181e606f259fd1df0286031400c807c967311bc1cc824c95fb2bf428285010af22cde1c98838965b174c666431f80c2018c18f4b1d8a3e14f2585c3591cce32ac1be4b0780b2082a581c32504022c06422830e95fb18fc2808505074220e257bc6670df92bd644a84d911212bae0c68ae781e606e24c6cceb0686263256fd115096129d689d8327098608ca3a6c05914951cee2c48583211d067e19e862f067e022c74a85dd22c502761c5846300ca021c0c0814924a6067c8fe8699085249040a5809c8e5303fc0bc81528a8f00042a3873a8acb405418c90788a8f3dac3978a7509920004394873b05d6138c3a1847f0606128431283a503c2151c2b285790e9929d626486590ec10b2e53a82ca959314447a342cb8e9214441654a759ae21d2252fc3c720212816176862493af192c32284ab0625263615c837c930f174c1e38e508fcf176c8ab47d38bb2330a04dc0e501351b462ed8bf48d7b4b041b94687994615122d2c057229a04c226ec1fd03391176024807c87e315d460c8db085a70aa468e42a38aaa359a087c0d701b21802012c6490ba600941008ac8804b174c012810f015207f4612410f804a174c3248e9515c218542f082a305a60f3408742d38fce00043e983470ce90a8e2e992510c2a215c91e8456821f174c012810f1ada187417184ed0545043e01283d10ba6306408783cd156615f42ba81e10c7e12dc091813d130e00ca09ec089011a1172087d10f09e2009456f8ae107a2174c60c810f10ae15d431f855704ba0b4c1f887fb09ae00cc92a92830a56035c0c9860506520d7c84190a3208a422c83c83fb1f460cbc09e8b450be2429226bc08d0a090fc62e98025021e2b7c2788ae108be3bc43fd852306520d7c84190a320f2387c850840913190b4e1f88456821f009457083d10ba6306408785550ae20ca426b80c705a63e7226bc32904361b441718232821f043c01285d318320f4457083bd15ce495428484f10652426426b8f6509b9043e2e9857703c22b7c5028adf0ba6306412e8577004a0f4457083bd15ce03ec2788159021e15fc291832906be3e8c82290a120f2275c35e8d5120da405410e822114ea416c70f909500be03a4343410f8ba6306401283d115c20ef457384f10c92043c01283bd07e6148c57084f106521692087c10f021a2baa09ec32906be086c7d1904520f23da409e9014940b297c959868314092bae19486511aee1912573c033152a1e9e04480c101961e9a572c2d30bf2186a343c4650d0d0f462e983d125a52b862e98d7895bf00943248cbe95a3032c066836521f100962e98649004a2b3e0fe8ac999be15da55bc0ed015d2ace2ab83bf0ae92ac60d98cb0804b174c012861c9543174c1e992d2804b174c012819d045608a40828f78804b174c3248025045608a4082866e804b0b4c17182e1004a174c2be857707a6156410d86d1865201f411b40258ba600943684a9fa37e1a3a54cc0cb0a5500962e980250c39139e2ca8644852f06cc0ba402585c6139c94085d31532080c2b8822b043a08a41eb8cdb005600941c8829709920a8e2a281ab166d0a5e69582a309da0a5a54ec34711750a5e851908b208a3ac470f9095202a118c201858501c20a5c00144e787be2a640f08229153a139c84c4a9985c20b4c2e98649033a15dc31c86410c66156459c821b009a2a6254eca5f0d9a137254cc329046d261e8ad80010d9a1ef226ec4dd130d277e1e989de952f031c8e14a9580ae04d2549c18d02d92a4621e8008941f08245074a8fa352047a1fbd1bd07ed287e50f800895170efc24784b6950f022c1a04a859d1a3f9c1328fdc94fb174c2bb4a7ba06e363c7eb4a799a0640e474c82691fb1292e0468a4a94ef065419e4a7597ce475c22049c1869a0d1c4e042a38546096a539c9f90c2d29c602c857494d30bcc1884a618486325a525c393006528165028b4109b62d2a502c4d914091aae3558008943714642888c3a89bb4b7426e8a1a894703142514a49856a1812517c34706dd289624a85011072141250fd1c90879286e56f8ae109b22b9a507d12713f6283a4f8c80713e1283e090831093eb0d1c55b498d93ea0d1c4c64a0d872227ea504c4d325a1281626e8b3c94030d1c69449ff8aee19042ab8559062627f6090803293f70bd417b803293bf0efc4ef49f9818e032430249f79bc2131471c49f58a222daa4efc12b13bd1fde3fb92cc93e32cec1a98ada93bf388418982f50065145628a88fa939744540198123096526fe054845a931b146459f4987a5d22c02426c4d91575135e4268b6d170a135c5cd484da5c2136c26c8b6a9087144428c892890472cb41a98ace900f0d341a38ac88213042408586448fef063c0b747a7837a05b23d1ca2506a628e23c0c19506c90d661ac89868a2b133c47641d180ba132442681d089fb11d420e44d5a35e248a0e8c05d099201dc0e88cbf0a8a18bc19c42a788b6320c218913483a30174264807703a213f4153918100ba074427e87f700ee132415384d489fb) (ReplayFast.packedGroup 6 0xc4403e92d509c604c207dc5fb01f506168b691670cbe033c06680cb018202240138017011608bc1168325044e0a1403e81850c024a34271841316822d140b68d550eae0234044845901162da47838f191cb62dc479a40fb81f610a440685a7102d10a60468429108e218c87a88328853169c41f8851176220aa07dc85d1082216c4168bb1101d004600880fb019a032c21485f50b0a217c42d86ff25ae197c1b246ff819a032c1b383e48d930d4c33b45f5819a033c30280cd0052086c0468e01011617d4701858110b510a631b80cd0052086c065808b0f6a0cec1f287cb10b61f842c283531bf90f9669a80cd0052086c067808b0c0a0f9421485f50b0a1f241a987de8beb37ec2e38e028853381c2e38e2c87cb0334014821b011a389c6ec8e01167e0c643e44011819a032c04587f90022019631b87b480231fe406680cb01160044032859a8023004406780cd0c01061606780cd1f31019632087b4802301945f680110ff203ec06680cb002e00a42fa83671a9e2f9489d86c9041613146fc40658ff20334065808d0116141432187b480231fe42bf80fb019e032c04680890056005c0c28d351b7237645f684f31aa614ac28286350c7e166c1f28dd507b6019400843e58716118c1fd84450dfe0f920c2cd350afe03ec04680890056005c6e88db91bbe376427a8469030a0e2c5fc84290e0e1c248f4823f07ca3b7425d83f907f637246ee8dd5095e0f6a5fccddf011a37646e884f517f2363441d4bf98c9e02346ec80891b7200ac00b8443088a37541ec8bf58cba0f723fcc0fb0eca34d43fc8bf91bb51fe669a8bf5019e032c5f68d5317f62ff4295808b011a38340448dc10056005c40283db0ff238225fecbed1aa60234044802b002e0cbc6dd8deb153220141ed8de70ff3116467887f897f72fb406780cb0a56354c046802b002e022c40283db0a0a190c678833b0fa92fe62628e4097eb2fd46e984c51c552fd60468e2701123714327802b002e2a644028b6b07b633c471184590ff311143fc4a99819e2a625f9c34d1c312fc696b8c8f1b3d2fbe045833f05912f960458cd485331e4443182430fc5071e6e08df104d2381207dcbe5038e03ec14c84d717db033c065852c97d70cbc7124299819a032c04586430f6a37a40458e0b1c4a0cec14c40fb9bd2023407d4299865e1f920e3c64f22da193c0458e0b011244ec19281c70446087c70982851bea098c39341c78afe37a40458e0b019a032c00b80291bfe16840e3906d0c821b5c8fe8beb1bea082c13083410532378a5f5c08b1c16071c6f480891b8e0334065826721ca0a641958de297cb2f943ab4be78056005c40d83dd0846354c41d40658056005c6b6841d00ca106207dc50301f620ea5f2c0cf019a00a4302821b179f38ec2c18dfe979b033c06685c50c092f2e0458e0b011a38c471d85c710ca47dc42d4bc98bb232ca5e3c031005e0bf220bc3cd082e1f4a5e2c4930a092f0e07880ac83eb15640fa87d2978307e414342ef85de04541824bbd8bca2e425dbc0f300952ed645088c3023621b25d9cd4f1b3d19b6336861c975f18841814bad836614fa5d5c1c317430a440074b9b921616cc4824b999172079c4a24b9789b224da169c2d30c292e461a98674971f405c7b6831920f92e3619092ba97170c9c64744ff868a430c1b6823d24cd0e7e1cf84ff08811c0600d8700970f16d48684b8581d20d5a5c1c1fd16fb176c2bb4b79879a12c2169c47905a5213e2d7884e956f192433784550bb634aa032c3dd09be0f62030c05f00c201946eb454d81ce3eea011c0310052008c00d90ec808f011c55b44dd8d560e4c00443a780ae12c204dc5db09b9004623c86c6800f09a400880070dae1a64344809b03da15341d3856896eb17642be4b738216140259ad0730b0a403256bcb3506a62b5a5b8c267088a223a5b6c0e100e50abe157825e96d713848b34b69967e40a486b858921ed2cfe59f90230b0240aa59fc5850b064362547ca8f02be056c73e4a8f9cde05847c349a5934a395a3aac7551c9d2a16771815d1de9269677b815d1dc91d5676c815d1ddd1b3e77f8e5d02ba3baa365c16102be3e3a364c8590f2a079c3db46c7856a1802006c199001a12bc2a246a988462a120d3c02d025d068e1df85de823f00ac1ec40fd8202054a07dce3709ea38c2006c0e3001a068c364803f093214bc1b480fd0d9606640d386c70d52047c67b80fb0a82495c6e846cb8a5e0da407186c9007e068c36781a68d93068c36480370d9605e477446cb86d201c2364c0e3001a373a251c17d1e91113e191912c8007161400141a5853a1a9a0d1c1990a8a12bc0b0815d1dd1064e04a889e8177006425140b78326477a006c1990a8a137c59f8199134a151407684af0a82324407a83690a5e12645478227045a113c3aa800d016e02ec0bd8f5c81773c840b080fd03463d7c7ad8f4d1eaa1b1c2c28d511df102de7b080fd1e45003605d86c9001a3d0c0b080fd0d963d4a006c29100c602045b4858908d63c4405b800d1ea206947834b699e6e058407e86cb1e9d1b263648b691e1603f47ab4b69852a019423580b71fa91b267ac80fd1e1d02ee0bd80bb1ea23b440b086c88eab167c7538e931d7a1d540bd8e628eab1d542358ec48eab3b0c2c287551b9a3a3a07ec0fd0349128e01783d8889f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7262f081c9233e21620e4c205059101963e7806500de20ec90a834325ae0d4c3f2409382960cd2037c0cd0196022c26b86430f6a03ea032c86510ce17943e790c90fe9007e16c82448023091c0328be5019a032c014821b030a0d7400887e50fa21f7c192823f166900460328185048e004403780930fea007c3f8418597ca36a2049c24700ca0044037836907ca1d9400fc0cd01962f941ae80290436033c046808b064a08dc2fa81f9039245b40c2852d0c0a2da400f901d09ea024c3c243e5819a032c0328be506d20d74123802904360044037885f0f920c941a2823707ca07e43c4824310b5091e03282470cff0c946c545f5847e0d4c3dd43e58112022c2fa42478afe01945f280110112022c3f287cf048e167c4ad83e51b3e1e5438387f5068a219412185f59d3200dc070808d0116412c640904887cb022404581f9026e088c1424247802201943e78be50fca15fc17f80cd01960234044808b0bc20f941308da703f208143fa835d050a0a2c42c834505b2177443388650b6a19fc2fa8247103d19fe42c808d01123adc7448be70ace3ad22fac0e1006e2db4347868903d63fcc6408ff487cb1f3c3f28d9b0f290e2e01b85c116da1a9434b42c98f6e0224045836d0d060ae40f08284848b02240458d3e80cb00440328764847f0d1c1a687b883933e942c28f9680cb07246a28065047e459c327802b002e2b4439c87350eae28043ad423f8056005c06580c1037a1384272871307ae1cf4112c4031b2d072603280cb018206dc0e44065819a032c045865f00ca03ea0e4c017004e04bc1128d55011208fc271872503921cf2112c017004e04bc112823f819a032c044872519da1cc41b28739069a34b2112c017004e04bc044872502a6100c39e84e309ca1d1467e874a8393100c0a940bd8bb2358a04ec3c30279024e3ed8243105d01fe12187db08461f5a00fc01f0b061604804401fa09e161480540118022033c066801f012601fc11582250cf2071a03fc555170602f40e480cd01820b9c04e8679043a01fa0e4c555019e0334065808b25ae1ed431b82e10f6102f62aa80bd1706367a0e3c6010b3d02f62aa80cd01960d745c1809d819a03041738679045202f43e78bf30fe9024e0e3809d0e0e004400f8093019e033430281c907ca2f2a04ec0110c92030406681c7003e027490282e6813b004400f81c70126022c6cf809d0681071e00885db003e024c06680cb0112022c8a28b8305b219041a0835d03921d543f840938112022c04985db228a2e0c11786410c660d0411f4093845608bc06680c101260b9c2e985770c8218cc0e3823fa2da0334065835d0052086c3e787f50fca217c1a28b34838f0334065808b06ca0cea049c08b17e20b846cf83430682211442f918f10cd007e06680cb0116007c1a18093038e1ed431b865f10ca34a442f41c7819a032c1b241539f12269204ec1c90c6e197c42f4093803e004432480cf019a032c04585550e121c1c3da8637240a1ec203fc0cd0196022c21487b480eb071c03a8dbf04c6370a03ac26504ce37ca00fc011011a022403f808b0592007c3ba87230f9e21943fa92d71a6a1f942fa83451bca381c6e28e271c22374c1228243048e0394231838b0302040404e80750cfe108c11f809302a51dd6008801f05921dd405e81c90fe11dd6008801f019e033405e860503921d542e986168393033406786050052086c0e48bce8eab0334067860510ba1f2442d85e5069a38b205ec0cf019a47dc05e85d30c010f961f281c910b517d60458e0b17d637a20e4c5850be902f62aa864f0b42131c0ce401f803e1d543ba8d35011a022c1a387910f9a0bc458187f9045a0884934916d03921ebc327818504861e943d68f9b0a9e02f23fcc089011629e23e6c08901161f2c1218e99207209a47ec822d20811e4638487268eeb4b5c39a4755a5ae0b243e882c90fe61eec17887091b221dfa37fc2270b410b26044808b25ae356c6cf401f90ca1f3c066801f0056005c045802901f61fd438487950592086c110867910ce4b6415f87e5068a090c81c42c98e121e5407d87f510ca1f3c37f885f059244bc3f246ff8fea022c37f8345067e1f92384c0890116356a07dcbef17e1004607d80108dff02240458b35045a1bfa07dc0fb0ec91c1e06680cb1b3e0d7237fc28514f21e52214c63721b50b26045833b19f22e0207dc0fb019e0334164832522da18dc32786050c3608ac18742c981f6005c060807d07f2181c06780cd019600a4214916d225a199432784e30436181452992d5168235541644429802e030403e80fb004e1bfc409842916891bfe193822701f6005c060807d07f2181c06581b705923554214c4e3179a202a164c017004e04bc39280891a7a1d544d2858520da16fc35286de830b023431a850481f702340c2863501f614145f640fb81960614066808b0c6e1ed419d80c10112005c214912d045e08b41648325050a01f48d68017018201f404686350a0e022c06680cb0c6e1ed419d864f0bf6022401380fb16823a045a2816d1aaa1bfc3ef87c910821fc477987768dff1bfc42a87cd0f6649dc3c846ff811205b42d385eb1cbe1dd2214c08d0c6a141c06680290c9e086c04580cb0c6e1ed406080170cb62fc4214866500f910a606680c1004e005c01480fb1ac6177417382330416) (ReplayFast.packedGroup 6 0x480c0b883c70261032e1b8806f04020c4c32184d70e8d01fe037801f06c62f943ed8d45030a1db425287d080df007c013801709e601fc0378d45025d01fe03f837105fe007c0088089004e005c5f287e30fc216e42d687d50fbe08044d192030fae05c41e384230eda04c409e407f89e6059c03f806f803e02240b682ff005601bc127407f803e02240b3816d06e208140c2807f0ef21d9c3b7912f0ed501fe0668167030a032c1958371003e081400882ff053216b412382a306ba17642798d3d027a34bc39c807f068a1f2a123c08902da1ddc42d8d5f0f11059e17f801f0112059c12381710ef5091e0b383710056007c0088089004e005c2dc85ad06ee091a1f2c20106e10dde044837702e21da21bbc12b0ee21ddc10083c72405059e0898371004e005c0ac814b025e04c4102809d02ce1d0404a8726813b176404e437185fe0dc214cc08902da1dec14c8d3c85ff007c6a282ff06c700ac39642ff803e0bfc1648be5030a0d8c1f28376894b007c5f2818507cb1cd416480cd01960d7469783450e610dde17f8d530ee6327c0084363830a1dbc69e8be50fa20ddc1b182430fe50d8e160877e85ff35b417f836317ca0ddc39387410ea21d1c3ad8d470e690dde044808b0bae34ea1b1cd6d0056007c013801706c50bfe6b6802b003e009c00b82ff06c704bc12742ff9ada08143a387250e4e2f9417f8d730e690bfe5f28741011a022404580951d3a39a4211814b0fc101fe5f2807f07c9093e3d287690f421ebc211813c848b080433c402b80560bfc00f8011011a009c00b82451aa60d8c0ac812f027a093c2ea809d0db61d442db873c849f1d1c3a084230eb504f60468089049e04f47c581611ce50d8e00f8d450e490cbe26f8544848b0bfc00b8027026a091400f808902da35540088751060a0bac94b87c0848b007c01582ff002e009c09a808902da35542e983050c460bac18481e10afa0e9425287c0827b0234044824f1dcd00ae00886590022194c82680110ebe16e42d982ff004e005c015812f0ea21324665873c813b0f3409e402b9a8a007e015875f003e00442d985b90ea21cf42ec809c80df00443d985b30b7216b43d5879f13461eb200fc02b003e01bc0cc8011011a0224013801706c60cbc3d987a50f4216cc2dc85ad0f561e7c3d685550f5e2e0c211877d048a06cc0978769066a02546aa8e58848b1e6c15f8244865f032c060832f036e3564015832f00de066439c875f0e8e1d043ad8423060a0dcc31086090b950cbe1b181b306ee0cbc00b8027003e04bc01580111aaa0cd43af85b90e790cd626f8cca865f005c013801f06c606cc097806f011a022c19a8edf1e263cac2fa8379067e3c9419787db0fae108c3f045f58112394c0468f2b01163c4c78d870904ca1e343c283e58846223a1bbc02b06e31d7c6ae801086c700441b18d5d00561d7a1b1c0cb018206f41b180890bb645121b1c0cb018206e403b80cb0182367c0de402b8196030401581bd0372353c6cf8d4f00ed09161b9879a8057007c1b182451ada032c06081b7005601941bb82b900de066400b808b25e2044c1b8833f07ca19fc2fa877c8cff023404583730fda1fbc3bf87d10fe6079c6a6437186c60d0c12282b903320dc439c43778112022c4ea4065802e00a403242458056007c00b802906ee0914105437786c6007c008865306520dda2fac5f50f3628bc3cc45f5860a0bb418481e70fb90f963d0922f0fad0dde6b6802b06c60ddc089801f00de066430d85e107ca022c0448285011a1fb43f787e90fe61dfc3cd81e70d510f961f287ab0f5e1e943f587a087cb022c044828507ca1e343c2888f0fd61e1a1f2ca7b07ca098c1338ea087cb1af47434377819603041b18813036d0d8e015801f0182009c00b80291a9e06cc105812f05c22ecc54392d70c860ddc11d807d1e5a3554198c4df096500ae32485d30056353c74a8d9e8057174c0cc861d05720dcc39c401f819e0334065802b0c9a2f940c283e5003e174c1b186ab0cdd007e03780cb018206140db881302560f946b683310ea217d440e8809104e007c6a387828beb01bc0c280cb018206dc409811307ca35b43a38741090226f21f2c01107ca1d442d9875e87cb061439c806f030a03041988205019a0b9c04680890e1a023404587270ebe1d6c3a38741057e090c211903c86632f9439a406f81960304198806f036d03ee06680cb06ce03ea19ac37717dd0cc60088331036636342848d53066a3d9439c4335993e1f02198c0cb004e354c06081bd030a1b92164cd530112009c00b824782e204c2008c0110ec908fe5f28d9e80cb0b6410540118022033c015824d0022033c0158065227d07262048f3480cb44ec33f867b0592019439c80cb018206f400b8027026a02240b68d5503921cd417687a90ed2066c69e83311da9072639680cb018206f40448017004e04d40b68d550609019600880cf0056019489f88050499019603281c90f2a08fc5298247059300ac00b8ad0848f1fd46b6881b10ca1f9412182471076108c3f287f5019a032c046808b06c60d1c8254247811a140c28483470ced08fe03285e11ada206c432823f208e20ea11fc08d048d07260328d6d103621940468d4f047e17840e482478916140a0e4c7f50056005c41d842303922b443f241c9868e072211fd1cf00c9)) (q (ReplayFast.packedGroup 6 0x42a3832500cf1d84651806d00ce107488744bda18a40842c290b881a704ac25c40d1897a3dd2034c0a90ed1000688780d10e86000426f80690e5d00063a480011ae21d82068c001193e1d82034c73701a603441a6836500d115962b28f688f7b04ac035c4b70c860c42034c06900d63d8c25f907880d701b403580690f790006000866515921d22000c0d301a20d9400087368f7b2d6c7b8400180da01ac00087bd069a295c8b6864f166a200a530c5d71a6d295e0358069171d294e25e8f72949f390c89090de804317640104a49a20609cc86f4a3987864a22511d1670c6615e2509c63509c63262150c2a1196d28365ef8c6b236231d2500c5110a322a324f3d04713cd27de04a8e5a93eb103c4ee419d8bb206724f7c5d70c39275626f84b89383445425b444d875e113225ec9c1098a12f485949c1a16a12fc85f49bf8cce19144dec495092600ca409c63f102526962a2818f0a791ca63948a9f04e9128e72186091c29060e4fb8e4882f305e40c0817b030e3e120bcc4a302f2060c7a544a389463d1243fc4cf124911ce239843a90cf022c8ac486583861112431c0e900be0a54235919090bf220408d88b690bb230c26788d090b743f4304906884eb00e4073827490b32824486485581ce038473f48418c3a116c0788840840f176c10386d11b6121461908ab0909b190c2478491133e3282423c4bb097a3dc2422c6370c821672420c45b0ea6115a412c767104920fe06480d9036d20ee26f8d6b09721244097483389a2121c2859170905f293c4b5814b14711b2e3658e8502b639d208fc017023d20b62848f649057052c909482785b20f7a103c575195a081c2be41ef83de07ec0194823a2ee0bf436e481d9236046c456407387f201ca40dc9271106046c45c4817869a0d1c511481382222872407cfbb0c123f323eac7d51271203649d88f903362202404c1e10d051ff60ad8a2e8ff30d1c906467f8c6e18bc31e86430cfd1fd632086370c7a190c69382ab055e16721aec0d901b6033c967835c8fe74b5c8b1420f853a083a386c435178907462b081d080bb158402e462b8c561c323f8c5dd23f11d162ee87448fdf11d410947ed8baa115a2a6c0e90a991ca60ad87288fd70be455747e985e60eca3f2c0e91901041e00c810686b7127c1ad470787221c1a3f1c511177d0d8e1b182388fc301548b547df85221112163c053072611441ec409781ca0b1c04b47dd8ba617dc1f592728e1b18cc32086390e191f6e094812314391f5e267914e8fab21fc47b47d18b522f623e7c5d716a11f363d980768f973a0431a865c8f930b7c0d7838485cb0b941ef46c98a221b223e0c64f033a087c78a46ef883e1bbc20e41cb831e072a3ddc4790c011ee641a8d30898f193c2aa819d098e452a3dbc5eb0c151ece2ee8e948f5f19247be47ad89c233b23b9c1f30ee51eae1e688568f530e9442b47a58bb60b5c91b467d8f36130c19d41eb87aa0f6c029845a829b053463985f118e905362f285eb18e10206040805f01c241d2003c1c300c609a402080810dae001c34c86890cfa053417781ea84e3025413847a187864042183c5eb060d0b4e169861c837b03dc0de479f978e2d0a3cdc2b1043517b6191830f0c6e17b21c0c5091b790b5616a83808f330b7c1c2479587862dd23c8c06d14191e3602b8b4d07b51e265a1913e8f0f006c01681308f0b031c55e4783805a00c49778bc907b51dfe093812114391df6402864f1de248448b68b6b064a05c4099477b90fa248408d88b28ef303bc058477782e2013c0b7400b8016292419d47758bae3102386cb4307e51be63868fa90df216dc2d88c648df33ea463685611f521be23b9ccad0af11dc6093870887e30fc460c8cad1b624b4a3b7c5d724491db62bc864106250f3e1e784b68ed715544f747698bba0a323b3c02f003a04ba3afcb9714251d6e04684711a351c8e3918ea91d22098c74f47578a2230d23aac51118711d463a8893d0996249a3a8c4d314ad1d2e12183e320850c1e2d3860a82bf0bb40f38a610486451c0af83068e8f0bdc0908cd08e8b199c69b4741878212e239ec31d097a19da39cc50514ee2fda39ac1950a551cc62ee89be8e4f0ad468f472582ce0d341a988d28e471c8c81f82671fd51c8e13482651fbd1c365e88bdb17aa2f8a384c2f306251a860f686a10d291c1e1cd84b68dcb0a9410d420f8632083a12fc33d04bd1b762c885990c89139e2c784e68d7b007403e46a98632385a353c02f028519fe693825e8c4711dc12645f588ee17fa149d1ab00e505f60be82930d4d12961cb8d0a888b1614007439f88e20e7a1f2c5d705b22f021eec3dd15aa0d4c59943dd869a0d1c560437795ae0d341a38ac286e3270436e43638bfa08ea1a2c345068e03341a6884c868b208c26c82ff95a60d4c59842c995ea227a151cea311a10a66448886902362212127cf39088a396a0ecc03103b229f41ee424780b20f72032c0650515059e54e88bc827b100c1c540cd868e0d3455f40cb869a27d203fc04d00f901be720840321b900ae170823a804f04ac409401f811a022c19d86430a0900460088089003e00ac17f837100de01fc01387a50f661ebc16485ad02da1eb43b485551a7a2e0c121877c804f01bc1b882ff003e00440448027002e032c16483e5106616e42d687fd105a) (q (ReplayFast.packedGroup 6 0x845ee8ca317f900862ea83cd0042120c09287e097bb25d46d08c2695c74694571897517a7194c5ee4ae395c6469445347d192ea1f445e94ae395c6127c66a855d0c7e2e5e36681e114f92b8e5cb85a9234a127c5e98ae319b70bac6cc8ccb88fa15725cbd1a512ea241a5c0c5b10b6e25d449f4add8bae0f348ab49e98b62101443e89171c96226226dc9750b62196426d892092eb25d404d89e894d717dc06e49e9893e46944ba86531652175c90b873c92eb46944ba8ccb117e196426489e894c707dc55e49e782562a2c39b84b309222b024e2c4c922c925d624f91a512ea2ca466089c4866f052c19b49c5a34a25d44e2849f19aa2ca432c84c90eda46944ba89e7116a29ac4f6c5c3236d279e24f91a512ea2ca41df83d30aaa279a4e2ccd50cb227b48d281e1138927b68d2849f12ea2ca42aa920307a60efc5cb89e7970215724bac9e70cf208044f391a5093e13e433c81e10ba6192c74a89750d9a22d44d78d93147525d6329802512e927163668a6292eb27144ba8add04e20ae41ef49e79996196426489e7234a22fc4f4ccad11d1279e4f391a50ca6291c39e49e7a34a24148d28cd5093e194c39e8d65114e49dc4f489e713d933568d288be99a306640898168999b3d941a6853106dd332e5048658998717745a84b81802218d45c04cc18022317c042917f197b0efc17a8bea844b08946788e32996b3874201908899673bc411d4cad869a2f42655cad512fe45a458647d7874a1f5a0cec2010339329e0998e5a893f127c32c4ca5933e1c2261cc1b300ed15c632485711871328603d86ee97bb2f744854c9d81920b9a64cc3bd2511320e084813098e7014402a817498db155478a8391229531961e384df0ed9317e10085588edb00443b684b1091e124462f4c6395ea15e2630c2d723f5317e10181f3006531768a4841498b7344c54a85788edb15e431f84b08ab300442bc876d0aae15645f54c59a4b211e46604c4f8a421502612c01907a61f846124ab3994612ca3f0cab30c9200442ba863f0c7218cc3f04c498c461852621c84321412dfe26984cf16fd30ee43e819b126d30e62548644986f20e41804c25802215f42bb83d316b52de61e68ce916f1210655485d5184a210261ac011065e137c4d2883f071a0cbc30d87850c0930ce76581331cb621ec48a8095112d30c62678920985f19a453d4c2d8b5224842d4887d11664a6c44c4973955217544b98840984f16dc8c44c258bc23b32610d24318c5307e1c6823489b324d426c891e93970edc4e54c1d8cee487c60ac5191865304e6de84711a8130460d48e54981f3b2c0f382988a6f031429b4c0d80a605d2605c5f70b35301e3258667091a19125c9c3c9083e012425c442f885e186a5c4ced70831276e12982868cdb2e4c4ed8b88885f10bc33684e6980b17544204beb825a2faa3f6c5d503d61fb21d3c3a709652ff600885d50a7a0b4e16985448fc31f8425b4bfb80b24bb25fcc4cf11552fde568854497e710846544bf1967210625f7c4d312752fb61db8d6a97d704940194be7899e247a5efc4870a323a5a5edc1b50f312d161ac8b4497b30bcc190813692070d4c94249018e7a2432438cb8d05821d860c6918503711cf645f873d0ec223545cd882b12011d8648188708e7b22fc32c876105e20d4c39e4bd186de066429f490397a21964269890297a32f44343c1b30d0d1f8e28c87e2909b009c4264bd1917e2efc0658bd106be241432c84c917aa0ca46b787cf114e49dc4464bd58256009c565453f943214fa5e8c35b0cb12f3e054817097370d4c1c0867696532e6c32b4acb909a12ca065c0cb1596032c1a98b28904b209441c4bcd9a4e09725e5c0bb00012f262eb8ed293d326bc4f4848d0ab92f163e7807694c735c45314bc1874a044c8c54bbf921624146c3890c822304441e78032976706cc0b74bb1836604ac0b74b9789a6298a5c7c2171e112e0655e821722952dc65e3878886271e1c1894a9f953e21c24e0c0f10161000600089c090cf000443349bf800226fa4dec0011379204e00088128fc300043f0484d800221320f7c00103dd081e000820686bb00041ae47db80021f6a169c00105a50e36000838c8eb700043ad478380021e0a5b6c001194d28760008a1c8eff00043bf42d580020b52252c00109491d36000874c8e4f00043934b5b800232b256fc00115bd2d1600090ec9617000458543f180020fc24ffc00113fd292e0008a4a941f0004507435980020d624e5c001139527ee00089fa93bf00044ef499f8002267a5a1c001259d2cfe00092d8967b00049634b3580022f22599c0011a452bd60008db095af000468e4ad38002343a167c001059d2b460008ca48dab000436a471f80021c7a564c00122612b06000912681bb000406e4033800200ca55ec00122292abe7bb805c953f046c45348fd875e23f254ec7b303a12a3612185cc950f13249264a7b8c9a285a52bc647223527f616b8068909f0c8416b81f91b4608ec90883848ee702cc6d6804f096d0ab600082ac8ec3133c59e42cb80021dca033c001024e27f2000c00100ce0c9c88782cb00ce13943b04803899233b23b4c54f109d1d8689680668e9313ac20e47438baa2d42036c12b00d91cde0958ca10c8612ca397c12b096d151e5b584e11b9510e6279843880db328432184b68003) (ReplayFast.packedGroup 6 0x30b46194313857a196426482e10c361784245853c857b00840da865909920af41e3876c857b196400981b5057a3a8c18985a9069e1bac4c785f1084214248648ca90cd90c4e47a834d18760dba15ec0130cb200847518313036a0af42d484899162336c4a042bd9d460af41f2c4d318a10af618982bd11650dce4fc8b5486cf1d7c2d484d8869f0d3c4b08b9c869f32ac6298ccd17390c4e1608321171a0634172807b03710b9617082d5847608e42fe82b106f9004e010801305ca004418984df05a90c6e591864317da2d0a189c01305ca004432c84c9062604ac565431380420b9432c8013130e0c4c03b84c925320c6c91786830226335c259847d140a158c1ee8c1c8637237c18d927711110c4e01082e50cb2132406a801300ee00440ae831f02264a649178312863f12e4695817286274a644c388df062611f418d86cd0ac6149218dc4d3157d0c4e2ae8913110d0c0e09587bd06220bbe1e483b713f50b9600981b50042004432c84c905ab2b945fb85f707d63002136cb430679078e1878315024e27ea0dac6530ea219620b3c2e125760e140c68ae506cd057606380c5019206bc1b382d482330ed41f48418812b28742d040138026091408c809505ca21b208cc11910de0256009811902ba025401086530cb213245e8834d02ce06d442e4167869a059a04ac15d0232004c0108653012a06d428a8658836b0bcc40a8a771645025608c81e3156a2b5456c89c30a96090c42085cd159a178404a8d750c350576009815d05e609b41728cb903690ba676488c084db004c010811902ba1fa432c84c916fe035413683430cee19d428485e11086335c6718ca910160edc9248ed684db1a2c009415d82ba09b4172cbbb05724afc864426d82ba046439281b5a2d2231a0aec11900420574392875c82bb09b415c82e3036a196426480d50162057411187250cee19d428485e10b3e4924138cca9108505761af81bb0e4a19dc7558fbf0a6205749098b3084db2dfc32c41e391ee222c6c988d2836b2b544e18ab515b2152c12185d104da108404a86db1599058e179852719260cea08cc1190025052617a831282330b045c6818d15ca045652383668027008400989a310ae0e9408c8149022a058c4b586591b5e33341a684c9033214fc4b741638022254c45a885707720f2c33c87dd05ca2cb42fc8c93168a364c4b441158042004c4c389a310ae0e9433c81e1023205242e981150c3a0ae41f28bbb1359052651389671c9626aa08cc021002619e40f0898702321b3464f897882330084009867903c2268c4c385d30d9a078430e82b9230627241388ae8822b2b84009c119002604544b589670cb2132426d8cad02910456010849f09b6004c08c81150cb213240a4832f102a26941778ae51726066408983651076058c1db84ad10721fcc2828daf105d052632c8149135a33344db4149916a35c45288d931eca290428483011952280208aca271356025432c84c9022a0cbc66882ee8233004c01084db0cb206d494c41159ae228b2009c01309b6045408c82eb004205244c48659060a044c26482ef199a26620a4d27712ae196466684c9195a257208cc0130042136c0da8d7110f1045600984db093e00844bb897f130625540f386590992346418483a50226338c4ea897b1af625f2009c14909b6127c17482eb0afe181c01083f9057a16ec3518659060a1324089811502320c0c66b82ef0026070c0f1831b069a2782177ccd7065e20544d28331049245f431a863f1815004e175831f00250ba601084db036a0524175849f0afe181c1fc82bd0b76196435183050992044c08a8119063e0c0c66b801303c6225a009c915128224d43a7892b0a1a004c2449122857b0bac181856302cb332c312414985d2136c24f857f0c0e00841fc85510b762bb44e78b170f8e1f1456a87110d4a0bbc04a91bf0b620dcc517836f02ca0aec15e834f02ae146c0a445b18332066c1978b0c8aa30ba426d80210b62270c3108373057235c44e688150aa2186a310c19903360cbc4e645b189b6079c32c83090606132408986210f1e15b2174c02109b606d424f82e91ae22c320dac2e10022137c19789a515ca186c0da8a6a85d3221c17081e70b622bc4936823d0d060c0c56282e90fa20cea2d8c1e705c20c2432c81130992335c46092bf233e108c46244db893e327c26d8a8312da26cc45a8a6f1452364c51e85b1149a19641a684c917a21cf22d8c54b05c216c42b3926d047a0cfc3e8c3430ebb4afc33a45b1a4d610842118a7f0c3617842e686750ce608f41a185090676190c28344db993e257c64f84db0d9a230a26dc1e709b6272224fc021093e17541e086db01aa117c26f8cb708320fac8a48cd3091a326c02789970a562dca24fd2a1093e230c32c84c917fa16c439eca4d199a2a022d8c49f11861b3424f88c309b70bac26d449f8fae127a26dcc0f0609127e0108a15196e1964264841e87cb19642678a6f24de09c206ac3c10db6339c62e402192ea03540108bd281ab16e401085b112ea2522010c01115c600842e98c19040229f431f8557093e2fac5594021804225d457186530e7a1f44483854f0be234a406a85cc804325d457183e5002200845c085d3040227fc53e86410be50f962eb83e503f20b64261875d05190086010897513d21962010c4db15c6)))) (q (q (ReplayFast.packedGroup 6 0xc764a68909109e0c8c8b68637061e362c359831c8dd71c741d146c1996a4272343d09d1c3a1024840431d86461a1c18e838506fe08ac0a780d90d820fd465a431d83320c72360c9390d820e1415c86108d83066429c431d8a722c3c62b831d16b115a61d685690c3e1282343c323225a138449183230cbe18dc188811322e5105e2d385491b0507d633387ae8003105c04e83cd0bb22a2c22f8051000207d405580c908824552342d11f0a5a17dc400467f92861da449f466d891a195e26783930a0918863fc87fd245d0d2e0fb8000863b0d4c8c740658bae022c0448065051104ee1a5813b063918361e68cd283df00c416c81ef0bae276a2fec3e5062110d621a85048be744d418045bba39a23b22d8c12902462d6a2d4c85f1249158e2fd90a48abb26940db42078ba617cc4ff4205840a1d1c1034559909a1cba036c20100d9127e43d921d11e50f9632183e484db009c24f401f803e09b2248c669178907660148490839b07340ec44db8a7e2cd2036c4db004e01b2181c0270605155e01389e68aa300bc512453f8aae3262145c48f146504fe335828d027e0a2a28dcbe51615145601487ea8007100c001449180361e0a0bec0eb02f9076600d81d881df03bc55b4489941e078a196c3210aaa0804378808500ae260217bc32d02860bdc188402197b20b5c190813703f21934010848884630c846d1812d17b20b5c11882ab0921136e01389de89b3085c0ef4231826e07e41188ef100fa3694063867e899f3504609843a89730eb41d5890e892307e46598da4891308ec3fa8c7b1b49120e1048d6a885f45040dc80f3085e08e2052c0a500b50fc60ff805706290f9617a8beb079e27ea1e0c4c90a8a1d421a7c5e5131a18321a2c6ff08310cc619086430922123c156420987920edc5f58abd066106d6009865682cb19ac08492f0804317741e040138042004c0b284d918ca1964329885c82cb08242d988c90027196410481b5069e00841a281b509be08242d9801302ca25048db8ceb0a120d345d688f2802708240da85b307ca08242d981b500420d14009853f0022122425c88df10f620ac49543e592822bbc4794345836a0d1432c41b5836a136c0104335818a30420dac1b500420cd40b283e50412319432c84c90136194c36091650a2a1e4c35643e5804231941f2433580420cd400884cf22fe194c32c84c9195a14521f2c2090b5a30c432c433580220f1c19a8d6b0ab204942478ac08413004c1f883e480db04ac03684b70412298a1f8c013119e0084009851b0aa20fc429f84828aa30084632851a8a7f137c5ea450d832a053a267c64105ea0bdc57a86f088fb31cc13fc27f1a090fc600983f10042059428683c718bd0fc600988cf0042146c1f8801309be11f465688f888fb004c44081650a36004c010801107e2122425c847d158e2f7c584447d8026004401081650a360fc4244847c8973137c6718ce7163a35041db843a88fb11f4472448989be0c843268e9517b2149c2ef81f103fe2af48bc447d973620ac49843e597de19621e0c3210c9a07e416b8bd9026e1fd4143437b84121daa0b2c02109b20dec0b28c65099d0dee0b2837b0b6622c21bdc165002622da0b2c37b02ca16cc2d6848909b2008426f8b930026194c632883b218e267458a83a50782350c2ae8c0308fa123461e8c21138e44621bdc1650b66122426c802109be2e4c329801118ca20ec464855d0d9a0f9455e81e1081e085c11b823506520dec2a2416580261364010848918ca059429f437386e62af2244c489097216b42a88afb0ef6350a2a8c5ad1196465443e44b98026249400984890a7e252425c894c8a7f004c46744b985d61a1432c44898cb212e40998489013600844d18203016614fc4618d430a36196426484d913da48d229fc11b1cb6350c174451b8026143643f86588407080c3b544898cb212242d98be689b3136401081b509b70f1c651876c89b319641a783f089a717645bc44cf993e22aa25cc4cf10e9122600984890972327c54444b98cb212e42678992897346544924489946a2bfc8d38984890722dc0b2c2eb129a250c2a5816487e319640098bee868b004c1a243e5802218d40f28abc86e7094c5c7434f8b66134c49a434597ce16cc43f431f878e120a18dc3c108bd0b2627a872880272f2400942bd8a0a140c3218a7681ab0c04281401380420af406a80130ba6004452f83c7184a18fc83f8b5a802703542e98013069e035415e85d300420044164831f0be608044ff42c98636035432485d31d2a004c010865300221964164875f06e60fc460c801904ba02bc570835f06520d1433a8eab2082160c1328267201a415c10e8fec86cf14643ab431f8c820bd417b8af520210c6e06a802106271e8431c8d7e81ab0af41b380130042004406a881509be2e4c4d291650a120c6c18940d5857a0d9c00980210cb2132406a8ea306e60f94095831e87cb12e424483e4897316a444c92771165127e190830286cf0af400983670d0e1964264853d0a123a8c24f85a917cd127e7b288f4890312048914313862619da1b3c01306ce1962189c3dd0b520dda15ec013057a0c4c2e9834f98b21852189c6590992004c15e8313069e127c2d488f317a20f741a682f31a122c5a24fc4c91d4632b447a434f8626004c15e8021186a004c4b983730162) (ReplayFast.packedGroup 6 0x8740cb41278112023422c409f813e2c92092c30f046e0bd410d40d387fa3fea05ec34b2282212a015c02b024a102c2028e2e80d7199c50f402b824a43442038e42804300bc1ed400d801a0c840108769062900361908021001a049c908879900f900860698b030041009e0ca89f28043003401080bd01a600ac191802709d2068c0f081b30a82362c38e86c100d5068e19187970366078c18786430c7a190437e817108aa114c89d86eb0a81009e01384d10f7900ae00680d3064600ac0d191fb03660c5423e82968347003409380d300560c8c8fd81b3034609fc0b841a3864647ec0d9830f0c7a1bf40b3c28102e100ae00680d3064602f4274802b0f79034e0b380bd889e003406981a3064207dc1de80bd091107de06981f700b200340d1832104620f6c1c880210f8908c6013812b07c907de00681a306420c5409081f7017a136a0fbc0d306420fc400687370a4e0f6c3aa89008347034c00681f70aae0d6c19083f107ae068a0fbcbd507a9034e00680d306b604940d1c659121904968668e3f081243ea010c125001a00840b381a3064600aa010c44f024a003401281f702561cdc01084b283ef0034012812506b60f542138a7a824b0494006816706461ef40d1c85109d1059e00684ed176213ba092c00d089e0c843b7916500ee00943438900815b43cc88385c720a90036190800c804318ec24780590e860f62006c021001a158c16f80f3070901ae48589070db22412015d16d225a18dc2578310801b0084118800d061e0c5411f863d05ea04b469b80c300d60eec65e802b0bbd027e4d48b6310563132035c021013e003418786430962138431e8d37062a04b43208527046208ec17085790f1e2402006c0210462003411f8b8d05c20cc41fb823905c22e340f8864d0f36059c179879b09ce186a006c231004201ac02c823f03ee08c411f8021013e01ac02c81a303e22f6c09280c3015a177c1c98d37070e002400683f706f20fba0d1c4af062208fc31e89fb09a2068c69b406b804208c403584b1047e0cc2035c231013e0084035812d09c208040f8851b0df21d1c1b58d37076619fa28dc02103e2027c035812d030a030c10084ab0462146c11c82d10e9613dc33f85a31a6d146e0f8851b0616087410c838506fa06b43da451b84b2097406380d701b6146a1d9c4f7044a2ca43628be0863b1ca44a842c18a3224ca04fc2310042027c1878527062a0bd46cf812d01860b0404f830f0042190c258876109dd0b062578391197a17b43af409f8042027c18e84ef05822e34170874f228206340dc80c10662186c2598605061610ba18ec6ff013f00843d0831d013e0ab410086f90f06391c1d989dd10411e3e3c7867e8f43008418e8629040207fc0f887a1030a030c1c887c597ae2efa3d0c021063a061419884b0855b0ab442c41f783ee0efc06142318462008218ec4ef013f194c0108369013e0c723c9c74f07051e3e27b8224876721642fd83b322111e0e6718783055a43ea3c1c8590fc6148c882476da2820e12061c9fb01850ab650482ac8ed7210c853476984562edc1c2459786460e12010c0210b2e1da4160832124220c523b4c59700420c84015476186462c023aec0571905165e0108597045a2edc6584597864207e43ae844f00420b841008a470472186c2cb875f97ae24022cbc59704e51d7601084ed06461bfe6c582e489ab00c489f402180420c8426a875d09da1bfa3aec021064245b46c58b030c6e0c3c0f0872e8dff1bfc851472f929a1cbc4a346ff80261bfa3abc45f08790086010865306b613b4009832121450f5e1eb875587222f5a3a7c0c701ae06e23a5c55b0b3e482c1d14037807200dc72d474784721e6c1be4225844a293a39ec3850ec20df2362c34f17c519fe2ef887308b117f610f914a8ac7012c03e812d0629134625783e5877617f2156c4d11279049619884b109660eec09283e50559001e0e1800717410cb62ec8b5082c7216c87d409f82c6027c19643b39ef6242a196c163227617ec196890b1ef60c8c17b8f6f0ac6212c8a081cb0765158e120834b076742a41fa84c52121058e270844e813f0c8c896809f227617ec19683232276058c425914107ea45b431b830f06222edc257873c865b08c43624163a2760c8c1a583f522da18dc187831103fe12bc39e913d1a71027e118913b06460cb4425837d2282072c16883f502c6096c6de809e865b08c489d832322da0cb431b83b2865b4664120834b1b7a0fd404fc09f12762394481893081872fac188409f958e2c7c3a589d080430084264844f06b5008604f890d0642030c04f84ed0ac600841968a470cfd1ca62da89448cff1ca449340c392a2027e061867f0646362c581884f120e223404f89048cff19fc061473d8bca36aa394c72922662322394d133177a237a33fc32322762c0c33f85fb123e16d42f290aa8cff44cc33f40c39216249489d8b031292030c4a1437b8a321d521a5c0db238909060ca82410e690c7647b831d0e52253a186c3c706f6480c186834a8e53200c394472f8db22502394c3231b161ca44a685fb214a17ac4a34729929a0c8c6c584e31606197c31b830f06220784089917318521b646114711a12240642c290aa8ac705342b1431d91ee0c744a784c9089d0c7647b831d129d1bfe5f08c75141a16bc660832d18e1)) (q (ReplayFast.packedGroup 6 0x160c2c0901a82bb129c24e84a0829f0aa41734137803a00c404689bf087904c653b852a824b04e4433833a822b08ec3728236820f06d40a68ba521922c8207dc55d0a89030e49e819b11f502f624f924b18a9027e04f831c815b0bcc09b87e8813f16e42db89428127239c46882f1036a1c9444f88e70666253a042c0db1939005661d88f480270c8400992bb19620634170861b056a27bc08a4013864200545ed800d0c9a004c0428da3062a0c44534818503fe18f431b89fb013e45b405582dd076a1c3422c83990862105405684c90686196404940ad97b60df490482d1035a0372009c0ad040207e40f88321002a2f6c006864d030a004c65d91fb00ce08ac04f8359017a3a52009c0ad03f2291c00a8321015a004c115837d030a0d2c0f880fb001a19941a181ff0262042c01781b50126141450c86e6802702b40fc8a47015a07c40fc83210616004c1be83850cc206343da82b10471004e0568015030a0034009853d05a2143490484fd15ad004e05681ff002a07c40c280fb04020c84061800d0cca1944098864d002645842fd814d08f60422009c00d0cca1944098864d22c2004c1b58108818702b40ff801503e2061407d81310186003426481f1030a03ec190866505a2044c5ed9209035a14ec06e8b7307d610641d281b5094e265460b8bdf169d03ee0068209066235aa056c015001a0c843268c090a4e190c31e86370c820bd407d8483013e320c03c80ad064208ea056c3210a4e02b4061c379029e06542a080148127220c49988d10126239a056c321002a149c07d800d0c9a3024320864305ea120c31b863d013e320c03c82d10eba2f6c1bf81ad01ba02b41f58124815b1064006409f997647ec0d9814f032a150200ac32103c607e400a8a69047e027c1708cb125760574438409f801a0c8400a83110c6e45b40f181f9047e07fc4fd86410c7a190c534864d01860d2c12081970dea027c18184eb0ea202b4083839902c6141c0fb837b00264412083d2f102e619bc1da8106813f030c190801514d200340f181f9062208fc0ff89fb032e090431b916d0c8606e41cc85070e7a48e404f8013108625447ca894a83730c8400a8a690e7a0c8400681e3002a0c440fc823f0c6e45b4115874905de10620cbc34b0c8218dc1f487b081870c8400a82f7001a0c4431b916d03c607e411f81ff13f6190c534820103e2030c18184eb0ea2065c0dc839907ce02b41c181a90a56141c62140ad85a20b7c06e80ad046106e627581b904ba17ec0e580db056e088437741cb8bf61d44275821b0aca058c58f8b1924ca2c9a0dcc21d04d9065e1f4842904421072061c321002a0bdc00683110c6e45b40f181f9047e07fc4fd8643040207c40cb81b904ae086c061822b04da1e4420f40c38706072c2598501018509b6115841b076e1d442b282a32145095e320863707d210a43d8821d0ed906e6190801503c607e400683110c6e45b411f864309d60bbc25b419785a21e4a04fc36904560de429188431d8e39247e887c31f5d00560f181f9064208fc00a82e119624aec04f807702bb05741a587270c35027e1908015257632c40c682e103c607e411f830b03fe07c4006864d10e2027c33486350c7e2af4641409f83721d3c217807b06c500560f181f9047e07c404f806703fe005405689bd032d0056190809f0256005467680c38ea208c200ac321013e04ac0618015099213ac2cb837d03320d0c12b837b0a6a24ea12bc677231e0d9a061c1e3030a027c36a81f90186124c05681978d021402061c00d013e09b41908d8b0ea213ac118409f83c6005418581f906421acc39e401583c607e404f8077030a078c04f86d5001a09b410e820103f20c8417b801519da1d448518231015a053c2b288d1119e16cc46440ad892610d419a4015830a078c04f86d5001a09b416f82d1064213ac8b68635002a02b406e84370a0902b60d48501032a212a00ac32103c6003404f826d09d645b431881f904020b4412b81850daa0b7c115864d015a005406e866f017b0f9c05e40158642078c006826d09d6148c1008d8b03c203640d4912910960d0c18783230e5e030c1cc801481870c848b685230c6618c431a800d01860ed469b8171020f114c1d140c3887a005205ec5c90bbd02b619085230ed5027e0f182df030a08040068197133e042c14b809f0d160d0c1ac846f07d611d4283830f015a487c1c340ad908643fa04fc297032e0c8404f8d8b017a093204fc1e304ae0a5c0c28197133e042c19081f90402041c0f881ff0186087416f82d10456003432684eb0ea2109c8518593013e02b459c87bf0a0d02b61f580dd16e6004c0ca856511a1027e3a884eb2292148c009809f143602b214bc1e30456003420e81e303f20a5c0e59209148e090214bc1e303f2291c14b4387926a169c49b43238a220d9c2d38c14861f487c49d42978642078c0f881ff030a065c06184eb1b16267c0858201017a44a4373850704ae078442180150e5d065e0f1822b030a0c2c0ff800d0c9a00bc0988331076e0a5c676819708350a5e0f181ff005e04c400684e3030a0cc41db864d061608ac20c819787d22ce41ce8651032e1912118c523188507de5108c7516ca364c59341e386420c3c31b916d0642149c0da88e711a21b2449e41a38cce19ac00484dd0ead065e004842507ee) (q (ReplayFast.packedGroup 6 0x32435e4303854a0fca17fcb99113d0bde2d485eb0ef50bd623a854085e3203c7e542ef878e053c2ba42e7913e2464099881b016227dc44142dd8be222d2037c06f21fd0b2e133903a856f18ac4ee8574855b292c22d42a98a22492c6468676854b1d9c383428b8ece0a2a151c3ad229d0a5e35d83d5044900a6014803284ff228c4358bdf115909160f3856f12e20912136d1d91169008e129802284af035c06c860484ab272c56f424997e2115a122ce7b0ad508fe8dc837e82d711640b584b6846f2a5422f42318c62189a103c835245d0816418833c840342dc2c4901e80ab0154379812e83ff052c1ba41f7922a247c1d4890483df12e40fb4029805207ba0e5c01b039507e6509865c83e3004c4114111851604420eec4711049074e00981d2839700a4165412b891a195c09541ad978e3b6a0cec14f0af1064611b82a52255053e31f85b1096d05366a081cb19c505260d98e54825704ac669412d87960ee459f40b985ae02e207ac0f5051904ae3b384ce824b0d9c2f5837a82431e74499405180a209fa087c64110250006306800081f716d42b440bd8ea202f2066c38d0c39030691c861c817b45cc49340ad89fa1bba049c0c100f9021e5478a851cb5015e02b893c80f70afc308406d923224cc02bcd7b129d007e1c686ba8027007c02b80ad064a0bbc0da801303f2175c47384ff11a1004e0568325036a007c009809280cf06d4473404f819a0bfa00fc01f00ae19a4530401f85e62f9402b804f003e0804103401f809e007c179866900ae02b4192864d185e019c0958559052e07fa033c057009e01dc326801f05e619a40568325002601b455784c900ce002c23c853c80cf015c027864d0cd201dc00980ad064a007c0368aaf09922f941ad861b1016107429e89a508ea0e32027c01f0026013c179800b01b22c8a027c057009e2d5400f82f3015a0c94009806700f6137c07d407b836a0a8c4a58d09164a1f546d7406d836a31ac6338b1b16de2e7a033c0ad00ae0b740908708809f02b402b880b009e048402b801f05e62f9433480ad064a004c03681490ca2019c1a081dd13ad013e0568057024202b4192801300ae202c00f82f317ca01b40a4807b06820774018801b009e1944603404f836a013a03dc4c3068101b633e825500da307a033c9a51645013e59180d90882019a00fc66900ae19347bb804f00ae004c1798be5055201dc03d85f90bee0d045b68c9304b204e43b88031003e1a1203dc057009e01dc17982a917ca167c03d8b5507d62b9406e911f16d9013e02b8bc9009e015c12282f30cd202b41928013055202f42fc85f70682324c11e825905ce00c43a1843b010e2d44197881509be184c1248ce303e208d2043c1b5010e043c65482bd0a6e0492087c1b5021d02f6009804f00ae09140568b55017a186c07d822909be0b9a05ec057015a02f4090c2290c3502f600980ad064a06d4027805705e60aa42cf808707d60fa45aa8be50e120b9c7108beb025a287426c8515015608f453b80bd087632a4087ca1b036a19dc12b826d13c642ba05ec5d50635021e62a8b1b25462e7a027c05705e62f94334864d010e02f40fc82d90bae0a343848ef1009e08d42ca84e70b1e0dcc64140bd85e6015c04385f90682178433482a9192609643848149017a2d4430982352422041e2458540817b004c1798057010e17e41a080ad192619e411e85e1064a0ab405e81b5103e095c33a40bd836a02f2043c0570c9a497403dc2f300260aa42cf8b2301b21354036c0d71535019e27782ad0376064459185231436031481890f3220e3f3c8028f8100fa0a7c04384670d7e391202bc0ad064a06d44a88013015a0c9402b8067036a27c4087406780ae01ec05683250026026c0da89f1035a019c68b89d91722274a033c1b50471015e0da80ad064a015c0368067029a126c33a406780f608043b88be50e1204845ad86f1040a0bcc00980670552053a036c013015a0c94177805700da06d411f810680db01ec100806d05e60674901809b25de39aa02bc057056e0bcc0568325002608c215bc07b04021c241798be5015a026c18682b684630cf41a1810fa31e041a02bc1b5015a0c9402b82ef047e252a02bc07b04021c241798013033a480c04d80570b4a0aa41df8e21021e12b452e859f019201f411842ef802602b40da832511f5053e209840d029e08d2151cba91a122e9211fd0d311a107fe38481ff05e6004c59f838f164602bc54941919646064419e407b802602b419281b5047e27c403d423f815a0c941798341047a06d411f41ad836a2ea456d89e51b262cea03dc2390ce9019e00982f300ee0ce415482a300f6019c2cf81ad0f76150a033cbe50e121dfc17983e907d6019c2a18a770a290a8e009823505461a2a173c70905bb0bcc15bc7871cd50aa6331834085470e3c5a342978ca20e5a136caf3069a2dea12bd19d1751095606d8197136108c61c880130c9a19a45f282310dba287489f81df04aa327411a423f929e08e440f8944821f043c5914239929e17944a840c38186220a118cbe517d63292104c2730c2907de47f88fd120907c603d841301f5078e0f18353069a2caa0f1cab9068e2b320e5cb371b7906e620490ac815b02b4009835f0e4a41da0d6c0db0d8e4a520a7c59f18f2053a0cbc0db24010616770821282c7) (ReplayFast.packedGroup 6 0x4a340e640fb8786076c45b888501f6229c2d782b281f7076c45b80fb114a0afc5dd88a081f709fc0e640a183b622dc07d88b901422fe432a40fb83b622dc0e68289114e09e445888ab099a03ea13cc1cd0512229c13c88b307c6076c45b85af0bd6176415b85fb21d50a2640291ad116614240ed8f95116d076e1f881db11560f6c14488b1039a0a1c8d988a704ff139467641db84fe22a40ed83db03f2138c167828d054d09fe13f83db0f960b4a13fc3db0baa2a94620866904fd0b4e1698b4b0baa0f6c5528af70c76148c657842d227a0ff2169c5d50e5a06d445c84e105a6471a0edc44303b622bc01281b511721384167cced050d076e453844303b622c40da88b904f24b1416e88b2851300940e6c8ab115e073423f8289057a22c425083af1152175428942bd8ba6144a159c27911650a260da88b9115e22dc144913b18d222ca144c8af114a0f9c90f40cb8ac2032c14488b2854f2d2c33b428d836a22e4450834d19da229210ec1b511722d2c7ca867b1165076e454856103b606d445c821d036a22e4144c5c509920f5a143c8a5116222a410e88b3050e139414488ab082e22dc33281d7101617841f74289902a20b44504287843a22cc45888a919f6229a10ec8b10c9e2014453821d11520eac8a84279914e193c13c88a9050e2dac08e88aa850f15543278287116e29f442b8c6d043e362a143c8af258a179445a42798a7e1764263425389c2094c2e18f9484a71714459421d96d622aa0edccfb1165033606681938b5e16d41ce40cd8f6e22cc04d88b1075639b445a40a18b7216b42d988a71166268c4584025804a02842e985410a8a147c30e9259019a19e442b84d7043a324431a8f14819b00942e980a10a82147c62780cc82430484232846d21b1048686a846721d1030615983e30ef502ae090894e805329c42bb4025804a02842a04025804a174c30a84790c921adc0ca836a804b02842a285410ba600945dc83a324a211e41f28604804b00a40128321071a0c8c3ca4029818219e42e98193005204fc1e880aa8327030405085410ba619e422d847124b1030605085410ba619248d080c1054d02862e9861d014208a411581051afd02860508a7d0c7230fa053c54f0b1502862e98ae10332192474a81b5060d023648c81931105022e06c818f0dcd019683090671e420c4470a402981e229ca00fc01f0cce1754913866e803f175403284330116468c0148521003d00a601480650baa468c1cf8e4d03b61ce2032c5d5234218b428240298baa00a404682bd05b2019414682870142219c30c4065811a1754333866f1afe1d14014806504f2116a032c2d90c5e01942ea82890676028438f8616811b00a42ea866708660234337862f05b229dc19e834115a60284129408d805210cc04682fb14ee0b3c35d4029860249546c6850709263654053802884a71754144828d142a094c3a6430180260c020a7c18d0e9e2b9c1b1409da5160f3404e814e880b206c65343fd9de205c21fbc0e301ca3ef21f8c8a10d762aa42f090c905c222921f7d0c911410fae589888487cf0d3445043e58aaa15d464387c087b706d445c439d9162026c459432387be08ac2e990110aa60e7419143d7915e2d2c29943c38cb222e2105c031003a082a1aac64f06aa39421dec54f0be22a321dac3b520250eee81691030b12437a1dcd02f0b0a43821dac73b0e2105f635c817d0dd10d462828522852b13cc220415b88a2472a07fc0ff02b638d41a8409784d20a543048096876711541ea43a38ba62ee423c8d8b24b10a86150845881db03b40b843978bf642aa05cd13b0ede2e2c2fd80b8871b268c012405b80f2016a11bc64f09d904fe32485db159d02a600981fd046e00b40548649027e0d8211bc0a90bb640d41e6823702e50e1e12885fe86fb0dd41b7437b948639dc67f43758332081a1b5ca910cdd0ca60da881a860f239c51788fa85672a7c47f426d845244b2068c0d114a5086e00988b483af02b429e40cb91620c1c45b40bf817e032c009837c8197004c05f821f04da032c1b5801103ae1c9433a41d78986075c33e864105f6318a0ebc1d70681073626588ae817f032c11186bb044e0ca430d82b3017e073410d43298652032c111822709c6186c05f841c8653004c1948aad06d622d42f8801314b619d41a68a368197088c009837501960e341bd40cb84460dac1ba8013116a17ec1cb84c30026075c368834106be032c1c343978bf622d43cd8387116616bc453437580260f7c1ba88a6871b0e3453385a714c90e362da85af15450dee553837b1215032e1c685af135e28ec0658d00871b26ec1bb8d0114890e1e51a8a59155617c41a690bc8707345c442437d916222cc2d388b686f716d42d58aaa86eb22cc2d588b086e712a41ed41cd839a1062194c0130ca60ca41b5c1b506d5069e00d81a686d7004c19388b886b706d42df435989e6148a1a9c5550c9e17f219cd0071ffa37e480087e51fd10cd631a8b6b02e606ea049c01701250cc62348002865f174c92c425b80ee096a192c7db096d0c8e624841886430f0c012431d8c722e0a004c35f00110c6e5b8913e8487227c12188e6800703a41488002862b100c2de431180723202187c8c7069a23c2068c84701a106e685d81b91c510bd617a878880430064010430da22612d2185c3f507e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c184807a803f007c499894f00ae25142a5801300f6121c29288d080af0a340618951002601ec1b48025127a015c48c80a9110606ec56e892702661fc427887fb1df9015e00f8933018625440128056851b007c177891901560a340468448851b0a3400f82ef1232253c44f80c312a224cc009807b00ee00944a282ff0a96284402e83090ada2f04493428d803e0bbc055894f01862544009807b0172090c14686831ce225140f0867912950bbe4a7889f01862544009807b0baa0bbc4a286491d2a02e417688070665069608981a485df253c06189510a960a340e88840851b227c009807b04a335f405c416983c20c020a6c0b900260a3206ac113199d007e00f89510187253c57788d080cf026c4a5401f85de019c0098369003e0354012814d04a2220c04680c302d2206c2468bff0a0909460128076829b209c06ac2ef00ce007c48c8667002601ec4a28307113e035444189b90f9e249a06ac01f0cce004c3b28551029a035492e87cf0a3e489c048825115a10c1e4a2801300f6079c180c6cd11a10bbe009807b05de188444142ef868e004c1be807a85bb07343a042c1929e246449982c10855053649e8919128a05343078926829b24f4151814d00d900ae01581da859f0b3c1fb8e8485a711540b84083836a1d8c04180130e561bf2004c669001103b690880ed00f90196032906a8593414c7dc8f191f3e383c1649050859f039c28b40d39ff2034c6fb40f59de203d403e42c380664b54097428d8d0601ea04fc09f03b5008e011807682a305441468644857b1a0c05c42b789ee1162155c23d066d069603d922f0171018e03181a480572f5c4ee802a854b0a9489f428fa42212da143c07d009a12da122c285055608d208bc8691116066c44a40fb80b2074a066cbaf0ad9032e14781c51a2902e606584c901724ad446e40cb80ce032c67688d2819722ec05c92a311b902e603380b909ca33b446980670172139429e882d117502e60338647019a03ec05c85d9234102e6009807b019a238c07d80b911b2076c0658e7911bd02e603384e119c633841e6811311be438c05c40fb91b6238c0ed80cb01f6236473c88df004a322447240fb802601ec06680670196138426988df048a02e6033828701722392066c1db11ae032c47180cd11be009447285e50c15033661580cb80ce033406588df03f2076c07d88e10b5e239401285d311ba20cc62088da81f7032c46f80cd00ce193c5b588dd01f60af447240fb80ce15fc009807b0e6644ec45d828911a5032e066806701f6076c2d588e1019644ec46e85110e4a19da07dc067019a004c03d81cd225a22ec1938725242a236c60d8cd6819b004c03d88e311b211fc03380cd11ba045c1d2914f0992459c32780fa822f238c46c847f00ce045c0ed880501f5045e16188e5056e237c46c85af023a23844b188d6819b236415b88df08fe01ec2659197141614bc03d88e30fce22ec08b80cc8587236423f82b711be238c01288dd0996004c413807b0942465c3d480cc856f238c46c801300f6266c45d42a3839a13ba05cc2a30bba0adc16180b90df90b0e32387b306bd0ade1518b8b0c8e1ecc2ee81db0b6a19bc3928d888547076c143889d05462244899889a8547076c143889d019613ec44c428783b62f2414385d5111e047444880cb19f62262143c1db17920a1c44c82090b560f8c6ce86fc850f2f240ed864f0b8a2dac26482a31121076e0ed890883fb155414341db83fa23a445f81db15de242a0edc1db056e22fc0fe88e90ba643242f085f10c2e241c114867883b70adc009807b117e07f447481db15de242c8b68633172d07f60ed82b7064e44ec0fe8907111a153c2f88a8d11aa4a042fd909e856f076c48282b705860c9c89d876f120e242c2d3834e858723a4161890b15de22fa161c8e9056e473c93d88be856f2414009807b111a079c41442b3863a0cb2144c34d17760dbc16182888327064c61b42a7872a0dca146c10d028506062aa8b7c81fb060407e41cb805a072a0f8c59903e10a2617590c91eca1b348a9846d02fe37320fec2d70f4a07f453a42878c9e31b42bc42798ce614245f985ca84a7193c8b685c50ba6215c3e0840d0722131a10ec21d1316267210ec5ab0b5e26820edc1b5121907360ed8bc909c6328c4a784e31946004c10e82ff128a137c49e854b039a264412941cd89c6328c009821d128a07340ed86db051610840c982431915094e03d806d2286334a10ec1db063e261c1e38322839b138c65184df127a076c0e682d9257e4b120e6c4df09c6328c0ed80130eca073403d82ff0d06124447341db9946138c26f893d12a21e2c4a741cd8ba60bba0c9c01f0be50336066807701f7238481988ba819b21f4819886c8143004c03dc0a100f622bc88092b48197193c5b5407b80f60f6c0ed8253116d02861ed807b03b622dc144821c80f7076c050807b116206d445c80cd019619941938286819b01ec45888ab014222a41d781db116e229c1ea8b8680f701ec26480cd19da0f6a066c8a503b622dc450834d0706229445081db116e026c86988b280f7028445481db116e0f0c07d8193114e033444281cd116644ec03d88a4839b076c3db88b683270f0c07d81db116e073440284e5251a22cc67686330bd622945c183ea81f70f0c0ed88b701f6064c4538b830c66) (ReplayFast.packedGroup 6 0x1c2061d0d30185031e06983ba80a3014401285d3018e2a6429b8ac8818f0364129832e815f031c25e406f9dc2040a028c5d307be03c417088270ca600942b0860704a602bc03783f906260144071857d081a104c1978ee121be38cc2e086a50d2e0e2c42a8c6f1d15038e1ef88270ba601bc189805107f202bc07886530ac2181c114822b22da18cc808840d1c36423c1c58eac80df1924037866706c20f7c2e980f100de009407184e880df0f7c12982e3004a174c07884e9154201f4104806e81e309b466c40af815e094c1ef82e1032e0cba057c5d307be0b8c1708827004a181c07a82290e3608bc2be863f02561e541e580af17fe141c1fc86530ac233e4078412b8ba60f7c07a82290afa336411783e1004a13a41e68bff020f32a4037c1db108601ba07ac0f507be45b43198a7d0456174c01482e305c2209c32985610c0e4a2c0578107242e1c92083d07d1c3204f475540f5a2da18cc80883df0ba600a431a82e3104e03d41fc8313015e2ffc283812d07be45b43198a7d04560b8432980250ac2181c07840f5a25a009427440f18e4a210c75c8e2b07164302071cbff1951034e1dc85830b024092047d0c91eca11b41a682eb06da0dbc366915301d605fc04740c782c60802041c22703f9014602880f11a5615f2031c08300c5030e0418288817b020c0be40b381061bda055c08310c502a60418958813f020c93c408f81063732046c1970e6902060f3815c80b7028c02d4071836a007a036c81d10ed01a613282691fb5015e1fc829280971b8c0a8403f810605fc0b080e304ea1a4c34f81a10d3600fc03880570576012a02bc03f02c205fc038836d02fe058407182750d261a7c0d0850f02fe058413a868f0d32331c221869b04c200fc0388199022602041a4808f02da0ba2025c50f24f1010e67a805700d20b5c0218a750509010e16b8ced01e6010c6c5876f0096088420885fb076a252484f860920b101a68b686370c62323c16b806c8087015c67a916d0c6e18c46768d8b06d206fc8428c8f05ae01b4759804300d101b60c686470cde0a0c13e823305621ed2034d05d04c23acc034879b03aa0884142406981e6404c42482910cca1b0c0ac8aea80af362c16b82d4803f015c034848d003e1084282401f8002007c48c805700d2111c1d282a319c501a6000893d00da007e02b894f011a359400f89450f56252c2a785f10566090c2e6401f802601ec02b801f11f602346b280b905da17544a7854b013e44948ba8be9113e078416d8068813f253c009807b00ae007c47d808d1aca02e4176888302be227c341877505b6078449982ab058902364a7895100021e2c49e40578026015c40d80010179019e2d581da80af000400980570842249c49e808d1266019c0cc87510f71019e009807b0002253c03380770172090c49e8c9700ae1084046893309ea1d4429a408d8a0a140c3a884951031019e02b8067015207d4055406780ce015c210873080cf251448c8001124e183c49e405780ae019c4a8801f0ede23ea033c08d047a015c4a78c8b1aae019c4a2408d803e23ec02b8927011a078404f894505ae0b141428919011e113204fc01f11f61e9402b408d80ae023400f87a511f5023600f88fb00ae251416b894f124e004c03d909712320c246d9881a80af00044a7801300f6227c02b809f0486099c046409f929e004c00089270166027c17f85d10c3e153c4a592030ea2282a04fc01300f6027c15e40b3802601ec00081e1011a07840a64057913e253c02b81e10166090c13740b383c2027e009807b0002023603b881b0611015e000894f00ae01dc121808d013e08e42e7409f802601ec4a7889f000201dc1219147128a175419080c3113d0236224891880af227c009881b02661014046805705ce02cc4e080c9003a10ec78282631e3d015e009881b013e114402b8b7505fd02360098405113e023404f845308a2030e137894f00263c0417f409f802604cc40d80011e0a0bfc3ca84f10ff63cea046c0130266206c17380b3018e032400d801d04b210ec78b400180020b04009808d12a2009404f8bc905fd027e0468951004a2514009809f000224644a790970256249a046c6670002246404f8883002601ec4a785e5011a1ebc4a2854b137209e4493408d929e1794000809f002602340618779080a0e0433940c3929e1794083409f8002030c00f88fb0366027c069855101ea123457e40f580260242069c93301a6249c000801f11f624644a788110a121202069c0010156246406983a5088d034e04f80c30eca067204fc01f11f6000448c894501ea027c1d5890d039a459204fc169003e23ec07a8c41091a027c09481b30002030c4a7801302e2133c336850505020e646b5922103b63bc41a180d319d60bfc3ba895082d3007c47d81b3000224640558171011e112a07ac9450002246449383af124e007c47d81b308fe0f04250409f803e2ecc47d40018186007c47d801300f600044fe889f013e25140e88250813f007c47d80c30002192441e85d9234218e449987d30af6249c1d289c50e410006009807b0002350c46840019106030c009807b0226206c00082dd128a027c05c8d7d113e177488e8cc318820f3c49980f503fd027e4a781130026206c00089450a960b7432587b31aca0bfc04f856a8187004c0b4807a80af)) (q (ReplayFast.packedGroup 6 0x13dc1604195832a0a7a0d7c243035e03ac14482e985c61d6a173c35921350b9612182aa85c7035c8b742e188fe189216ec375145d07c625b82330246256c0f8884485ab12ac04e8224859342740ed8e1c857f190431b859d08ee10a2155c2891072000214dcfad21fe13d4878426b9b9e3cf41558f408443373c7a081db1e6d07de71e84f51c8107be7e48fc709ea3e320b2c7c908b9052611084a0821b0afc135910c820b09f40b840e58f020cfa04ec10d2125007e00f8070804f0394790402583de07da00fc7ad064e004c0b2801f1e5a04cc3e4809d0291007e012827f064e0a6c0d9801f07fa04140ae80270bbd0a6e3d68327002605940998f2c804b09fc3d6913b064e004c0b2802505c22ac409986bb05ca3cc41ea830b1e4e0ac4794416582ca0a6c0098bb5059200943b78ecb00f649dc14c42c98536004c0b2832922761dec19382c905ee16a409e83968593004c14d816504fe0ca214dc113176505e67e18fcb03b637ba0b2c7ad00e1043684d84f51f4101d60b289eb0aaa193c1e683bf07a60f1c04d8dad05ba053404d864f18da00445a185ef042e00cc086855505ba042489d81bb1b160d4c113822305aa44fc27b90270e3211841ae817905c601d42a68037013e0b2414d8c7e85c706ec08b837105e234b44b242d583760b54034886885bb19ac2634165813627ac1e6816522760b8c2aa864f05ba0532171d24900110b760b283bf07a600445a1863d2276193c1df83c7227e31b47708f0303e1059632783cd077e0f4c1e3801103ca00cc2aa864f02ca131a034c07503b601a216dc49f0546203216acdb703b6054a169c32705c90b2e0098a54846f13b411b916c858b063c5d142c18486089215ec3f90761099e1fc826683b7100c0ed42bb880e076a159c3ff03b50ac61fd81da855b10240ed42ab8816076a153c3e303b50a8e2da81da853f13cc296429789e6125a149c4f3087d00062808000851b140c00042898a0a0002132c437000107ee333800080df2a5c037405b83f6016a018c0510061025e02080968293007c0a44263852e076a0b2c01902c907be2b081ee836b16140da4137874204da059c34d01660dba034c26500d23a6c1318ea480d301a4165428380762e1413181c50d410a0622e84b684f3073420e427583263652018c03100362fd438041d58176075209ac45d096e13a200bc0171b3e04d43d342659fb63a2c1328fe484df362c038426d81e201ea0dac1b50629099e0da85bc84a749540004243891a000211cccd3000108ce192814c844b141c00040eb9b7a0002013cced03b619ac0d9802707fa03aa110c3a903b504865af84630241007e0da8c61064e007a10ec4cd03b506e60168bca81d7150427083f90d0e0894009865b09ee1c5c23a839b169a03ac03d83170442082410e8bb5046606e41a683270b7508ce0ca870a843b0bcc5a6816e83a708d403d8809017107265fd8235054e074a02cc3d500b200842ee82ac835b08740ed4181844a076a075cf410392373a014c5db0aaa0604728802901d61c0c3e040f581ea06b207dc0f501f5054607a8150845703d43cf422181ea0bd2104c0f5063504de07a813682cb03d40b2420781ea2f320e9c0f503a5080607a8f7683e303d40f841ff81ea1e220fac0f5142d078607a86dc83ab03d425241d181ea2d9a0d0c0f52235042607a8108833b03d4358417f81ea32fa0bec0f524b905b607a8b3c82d303d474a416381ea2cca0b0c0f51a4d057e07a828282bb03d4337414d81ea1912096c7cb00e103461af80d1009e0ddc2858f82823b03d43e6407d81ea1abc0e9402781ea19bc0d982d2800304b44778001004e01c40ae81db227624b467d81611255009e0388ced09c200040ae81db023a246a000c07d122203d40388001004e2a7494f892a804f06cc1938cbb004e08fa092c6c103b5027641e86310cbd01f6038807d19da0574274407d81ea000403e87cd122101f603880011222027489d83270f92057c03e8a57125604945ab8c4b188e0ef4503412582ba00340a681251f2a2c145018c4516a60bac6c8412586ce1d6436c407d82ba000431d8caf0a4617ec03e842d024a11ea0afc65f0c622a920a6c14d14550576038815f02ba33b4272816180e2014449489310f1624ba0afc12d00e2057c2728ced11dd057e462807102ba33b4271892b125201c467684c91236057c36480b882bf03d423f8001153a3604488415d825a23ba0a6c9b5116a364c51f412d825a028209ec5af03b504b60968893027a079c36688c4827b24bc038892b118a01445778930825b04b40cc836f069a2312096c12d000201c410391eb017104b62eb813c819b03d454e406d83ce0332000c01300da01ec47781b5025a00040a6892b00a204f609e8930829b004c03d88c524ee05344988bc911250536009806d00f623bc09ec0c3118904ee1d681da825b231409688431ec903c6078808e825b01b4477412b81ea1eca036c1b5003e33b403684e1123611fc67684c90142465c43b406d9252148c676806d09d201b428881db002644ec193892d07c60c0c846406d99da138c2728523002601b4099832712521444797410387f20d6a07ac64700e103ae334864f077e2d0c1a985710c5102ce1a6915302760db47b290c9053e03ac28e80b281e315242928cc501c713047b240d3a276) (q (ReplayFast.packedGroup 6 0x941178dcf04520d5c7834005801a00947a0801104463c341148f07045e373c06f80e71df601bc0de81bb01823b440c781591e663ba479f86a90dae46fc28c80fc800701c4006841d09c601d47a084191e6e373c15c80e9000a3c3411a8291066216140018f3f08d6118c05b8f431e723b4409c83931e66091c18c8451042a00dc02b40059e823cdc00280e9004a087c783803b00e61a3437080cb017e15fc10b81031902182479c8f430726054c78c82af0cc604ac2394153a33e092a05fc025043e02fc78340cb804a087c7838f4104ce15fc05fc0bf098648bc0658f1880eb01c40128f411b9e158402880751e42054c79b8221000a099c0da857f1e1a087c2618156800b03a4012870f0d4a470434b8073000a00ec3ef8f07043e3c320a9c0751e42054c03880250cb615847a082ad1e6a2774636809b043e198c0abcf0705063c620a9c071002601ec26481f91a8645cc4614115801a3cf40a280b723c23bec79f85431e6614c4187407580e23d0401280750c9e04540a7822f1b9e0ab46368f34829f088c012411580ea0094038864f044608a404d8f152406021420683e90d6901d62b08f41004a04540928dcf044608a47868f070076070c0a7808522523d0c2c1807504cd02160068084829f00941118f0d04523c1c0e1803b04c20b340f686d30d4a099c0da85831e6e17d47a14125845e009208ac025045e0452041c071045a020a080c071044608a40fe40e1801a0612037c00d01ee01ba060c00d18ed026600688170f45024615385eb027a2922012c071001a009433282f109c6004c03d8099011a41dc392809102663cb45da834d0b75024629b80910409026603880250132422433281652136094c0a184c51ecd026603880250cca05948b686350c9e2ce41128071004a19941a840398202055a012c025213200e484482b3213900e601c80990616387204cc039004a426415d89dd210100e60388629004b0034009814f1e5a054c0b58025107e08dc1fa80c12111009601c908102d6054c84e82b1055a422470e8ef1176e026415b8024813301c45978578807305ac0a9814f1e5a06fc70e80390131027622a815c813306fc70e8159024a1fbc1c880991d5e337404e409980e2003407087150d361a3c13086990132110c1ea87d900a2064411d416b82a605ac11b81a70a821c7484483fd0591069e038816b02a6053c79680131b1603042a0871d211105ae274815380e2053c270815302ca08e20a9c07104de054c84484e1059201fc29b909b054e0bd20b2c51905cd053e038814f02ca362c0a9416580e2004c5a68d8b07e6053a0a9c07109ee138438e82712135053e8448013213a0b241588049210212bc0768132813b027414641058e320bb2072c00d048603ac14482e301ca11c41088104829704ec93040d3801a20fc0c7829e816b01c4272880501923282021c00d00e223b402180510142230c078891e8087004c03d89251186003406188ec803f1c1427b913f003a0e6c89e816b0449003603883270296007c02180a1001a21e48ca88c6801b01c40a580d3008633b42648013001a02d43bd9172816b31a405a414b816a003400f80d3123a31a449040b5816a0034492801f0086004c00685a919fa24ea08ac2211e82373c4ee82ad1e69021e043815305621b2c367409185d20d6419e86430511010e0388043022a30e4048411580e2010c04881b3022a02e40a586c9112a0ef449c414b80e202440d98ced09920aa4463411580e2362c04881b3017224dc36488ca821707640e5409199ea02443e48e54812301c40068013022a0dfc13f811d02e205bc0488b4d021609041a5814b0dce02720a5c1fb02ba114c14640b580e202d4038827f2542052c0b2814f00e2003467684c9055224720b2c07100a233b426482a91269053e0388a8719d9052e038800d1b160144050890f122e2454460847f23d9045603880b5801a33b400f84e880eb1c3c35291c10d2e003c05a8072801b01c4193800c80ab01c40288074801b01c4676805509c63bc4038800d19da138c6c582fe80ab01c46768165227600343d68115228206fc109814f00aa01c40068ced037e05943d6874f227645b41b1863706f20cf407580b90a32052c7d5414f80e244ec169411580e233b42718165001a44ec4ee84af0f5a1324242805502a60a9c17a8533126d015643e888118d221e2006c071064e06bc1c280710cbe18d467684e305be0a04038865f0c6a12dc03881f705a2197c31b814f0c620c9c89d816519da138c0068767034e045402a8c93065a0d0417282930a1a059a0fbc071106e06be038865f0c6a0c9c89d816519da138c3d6914107ea0a3c092414f80e244ec19381650f5a0b5c67a814f191d05ae27b816682cb01c4193816482cf0a6c0b3816b055a06a60fb8dec82d7432c27a8fa682cf390415690ce82cb01c41808ced09c61eb48b68d8b0c6a12dc0b3811d02ca06a411f816b167204920d4c071060245b431a84b719da138c0b28d8b01b20fd4092416780e20c048b68635096e04a411881af0352059c1c241af80e21eb40d7823f008601da0d7c071060245b431a84b719da138c3d69211035e0d6403884e3024a13dc16a430180e20c9c0388ced09c6362c3e4807f05ff277409242f7910e079c46442f58a2224da178d12d00e10bbe0fd820085db) (ReplayFast.packedGroup 6 0x7cc00b811d09d2020c065819909ba12a40d0809d00fa081c0e08072802f005c00c81f30036175c10082d900d5006e01b816b042207cc00b8019028a020c10784c90332180400d840d07d2492429c8013099208e403d801d11ba2cfc02d81131a620a3200ec2dd0081006e01281430196166c2cf855b044e2e2405140198036068200bc019002e006c0fa4017804a00dc00981cd023a05ac108802f041e132406581990382180400e8535009e005c03c87b10b3a1034208821f042e00cc0d280a480f3004c50e83c500f210642c881d2809f142c129402f804a006c00980cb0ab607441f48344803700940b5820f019618e400491b50d560e642d0822702310066012816b041e032c00c863d001246d409b86aa8033006c0178019006e05ac264819903e6084459f82532336013a00dc03702d613240cc801b0c7e156c03b843b0422013c8cd8224809f013c11d401b81de00dc0e680cb0035007600982208037007400d801302d601dc21d82fd029a084414b828c81df00dc00981cd039d020e012803701961554009809b0106054c0e68a390406017c0b582050cd603bc62d92f081df0424978408380a200dc2aa80cb021e14ec04181cb003e1ec2041c0cb021e0644077809b0aaa06ac041810122960864331806f067d04062ec809b002600745a692f081df07ec29f820a8107009408780cb0322042c04d825d0362020c08081990cd607dc0f28181043e03bc03941f7804a19ac085809b04ba004c08080cb045607dc9018d0d00e701cc0d38a7906de003a087c0250136004c2aa8051006e032c02f816b040a19ac03b82090f61028e0b980a3021d08ee1b780408443010403d822116221ab44e6423981ce073448e423789ee321c11ac167051908a611488c68463232402592a3126908a64d388c28443030c49d4215976a0d340f6807a832b065c0ca41f3830a03020f2c0cb1e29042e0f9810a80e3032c0f2400d801a0b6a018c03100e1084e00682ca805300a403840d1801a034200ac00d002901460288070811b0034046420f801a2a5a106c00d0585002600680088417131c03841fd83fa01c208bc00d022d08161f2807083f70d5403841f980e2003419a41f786a601c20cbc00d032d013e006804e83c700340f141ed801a16ea0f5c00d0fa90766006849e8397003441f41c1801a44aa0dec00d101906ee3e08070836f471c03841b58efa01c20d9c00d0f0906be00683dc834f0034392419196d601c20c4c00d16810616006838e82d7003477041658a5201c20abc00d0fed0556946807082a720140384151801a4b7a0a1c00d25a904e64f58070822b00345914103a3ca01c207ed1ad00e103a633d807081cf139403840dba2ce01c2065c64f00e102fe0068b94817b00345ce40b7801a23b203ac00d16ed01ce006835e80df00341b24063801a06da02fc00d0375015e00688ea809700344794047801a21ba022c00d11f1010600688f0807b003447b403b801a2e9a01cc00d11e9009e00688bc801f0034445400589c201c2001cf4100e2003c01280031e6e00141168027081e3c1c208830d1e6a288c2b3891f19fa24d2002c0031e6e003c6e7800504d60ab42748f35020a324428c8f3e800b00346e7805f00063cdc00780051e4200e401d86ef08c211dc77081971e863bec7998609017900ee0388039000a3c846e780031e6e009432d8075081a3cd401e868d0d2a1b848e086a300760104786821f0196159c7834041800a3c846e7803d0d1e1a640018f3716723ce40098cc9041a160c11a8f430c46082c1308c7d02be396a01dc0031e6e001479080131992099c08185670c0e182478380bf1e863c3423b862320da08ac10583871e3100e6038800d000a3c846e780e900be000c79b8025199215fc32783e9006e103479a803d0d1a1a548e086a304ce040c2b386091e0e3d0c10f858d1e1a05441488ba120da3b4410a81c11e320c6479981391e7e06246908f3908e6325409582ae806f17140384003800a3c841f080370006088201bc0051e420094113822d004e3c3478382910b0a219436f86a504ce159c79a841300723cf2007c071001e009c2728f3d006e3cdc01cc4bf09763b4405b8f3e806f01c40078027100a00941138f0d045a3c1c0e18f41167227d479c8f350ace0e2402280370dae1a7434482bd03da110c1278261008d00de038800f004e201401282271e1a08b478381c31e8200148438f430c4611dc3538ed1041e3ccc15a92070de9009e01282271e1a08b478381c3000a3c841488f411de2396c01382690df63d0c0088bab0fbe15fc1398f368023010413486d71aa21a2437681ed054647d2007c071001a373c00784e51e8208841568f350722324438290271e7e065c7a186711e65003e0088070800b01c4012822f000a003c008c26b0b8a075a007c071001a00940028547045e373c7a0807509ca088415684f71e6a0e4438283d503d6036c06485d51f810016038800d004a088c78682291e0e004434691c1000a070c1178cc9006e477c0a180b723c205dc0168f3f1e66018c14e811508ca003c32d807500963ce42bf855e806f003401282231e1a08a47838f4100221a348e090871e86070c768820f1e6604e47688f3f001a062401282231e1a08a478381c300221a348e0820f1e6605541af8519065600e47744011800a)))) (q (q (ReplayFast.packedGroup 6 0xa9406e80f9009a016c04a4021800e01cc309814f108a39aa00fc0070196005400e80e90032004425b80050026064430e8615024a17dc152852b2396041a00ec005002601cc1458274802b0044002801900e6005409584b70baa051c3a94015800a01cc00a817d1b5900560088019096d004600380e9002a032422e8010802b01cc3348019000e032c00a82fb021206740748013000a036c1a0815d04ee08f42aa84af054a005c02d859f0bc20074033804e803b001400380cb0322076440f81ea802b0014009812f0092004600380e90026001406580db0ece12bc0c8801709ee1c5c0b38078800b00040b78123000e032c06d801300e6004400282bf00b60be40c88129095e08341f68016800b001c07480cb0322001406d800106b205bc3bb80ed095e0072008c0070196036c03981910286000400c8669046612bc6068162800f0004038801f024a007c01180591de200ac1fa802100e6001c00a803f054e3ffc760906504d2045c0be81eb037a178c0534007803e008c02c8ef100560fd400080071f623eec7e18e8300b60042003c01f00460164778802b07ea00047e28fbd1f663a1402d8fb7054e001a033c0591de200047d88fbb1f863a0c008cfb50522070c0088444809f00047e5403f827a019c0de805103b100ae011801f0032032403f82808047073400c84b1076e0e9c0118b3f00e5008e04680eb06864852010c01f000201cc90b81430042013401581cd04aa036c17c80230c6606140cb805900b614540ef817101ae09f412d402b803e00041fe4021803212c40e6801f096e0124076401f803e008401584f713ba1c740b3402b8042007c1ac8082804301cc0e680db0c6e1bbc06c8114803f007c1608b3904f2008400f82c1167200140008017009e05e401584af002a0a9c0ad80031c6600fc75e40218026007c1608b39000a0004039826502f2064c0de80910029007e0028001003e11d423c802102f20054153802921c100860e680ac803f01cc0028019051204c4171873505e6067c0ee400580e6485c072807680030064004806f0042007c00281cd02d60fd40c084af010e055c0004087803e0734002806f001205ac1fa82c501071464027401f8032007a010c0190106007e25884b3003e0082041c00500bd01be00c806f039a007c258406f81e600649088286803301cc31a86430322036c255801902a2017a00cc06f048618d40c8835901b6073409c801880df18d406d84ab039a3bc40ba80870c6a036c0e6808300b629b406b80d9024a481c301824303220d6403986690c8607fc247808b087204840bb863f027201642bc81ad200601bc816906b018e02a2043c08301b218d406d81cd027201cc334864303fe3bc425580868117123c1218139052a0a82041c643022a01ca03cc24309ee01e4160404fa1fe013c86e407989ee0d42039c1a7143248540754071800a1512037c3590a323f4201dce61021900be07380fd00d202b2014c0290be22332014c0290be2086a014c02f005217c42f585e10076473c0074029a4ee17c401780bd005e17ac2f88028805f0bac9438587198a038c312402980a200ea00fc01f096618d406d401f876e002400f824d0f7e06dc0b5401f876e062c256811307920f1c1d28009005e049402d80f3002600a400f812300de06dc0c4820d0182008c12b80d080df04b40048509031e065414f8b3f08f211c430d806f00e202bc9178a311eca084a038d22f013101be0378b69015e06bc0f1842323e62d82037cb5d08562d22014c12d05550096014802480d706ec01240699016009202dc2270049016611680248067087c012402f9d9e008600492110055007e02f80d3036d005e20c8180801300dc00481b300be00cc065819102aa020c00b83d50e2600840df81cb0a76007c038805b04c61ec40178053143900be1ea8013005e0164583405b804a032c01b800900be06440418155002e0f540e5853b003e06cc11180f70b3e168403186010c7e156c04587ec805f004c017812b048900be0998259005e08540014033831a01ba017c13314f20a640014017804a032c01b800900be05540e5853b003e01c40d9857f005e0604113822f045a1a44214825f0676069c01940098196005c0aa8009036a3bc40b94033806642b415890b08067407c75d8ff7000e417a004c0370196005c0aa853b001200660c084f70469002606580170322020c0aa80130f1a00241d98172801305740b982c70011005e00b803702d613a400c80e1005e00cc908801c806707e425b4019806e005c00c84e902d6472c2548033031e2e8c1444033806e05ac00b801909d212a48e5803302b20894012803702d6083c0df8317190e020c05d91cb023e1c040a280cb0afe07cc30087b112b6167c50e81d5044600d402985190672016c7bf910b0306430483790e7030e02aa02dc04f1d7e418c04b90e8809f076c7204033806e005c00c84e902d612440f98211006606fc8e58c870952089428c81a921fe076c86e4033806e13a40b58013019600bc0d182090302484407981f90269006600b803702d600642ea8211006600bc22f403382d600640f984dd03e9006e03487228033005c01b811d09d205ac10780cb03e618041088019024e00bc0d1801b048607c2017cef1003b08dc0c0401b8026068c22c80f50529006601b816b041e) (ReplayFast.packedGroup 5 0x2ca00dc0010186230c20b924d1196054c10e40198002004c03d8011002a030c1144015800202dc0258057075e00543ff8040802f01b40074015800202dc1d784170072054c1518e6d00790046009807b119e250c0788044801b004c0068001000601ec08d81330022350c46440118006046c0a592630022017c8c18d430ace009c463819b1dfd00460b280fd016a063c031400d9102011c009807b018621b2003c33d067e190c0b988610511001601486748007010c000c00701d2004c002800301b20a9400180d901ae001c000800d029e071a006c0110006036400380cb032203a400c800d002e472c1a88106801b0014009807302560a2c0c98c048003003435d800d13de001c07480510022000c062800501960644000801900e619a4058801702f200c407d811710a6006a006c011000605dc0628005000e032c0c880e9000201cc334801702f202840de801519861ebc64281d9001a07ac167801f047a007440f81e9094617a42f3809e803f00440038003002e031400280730cd200546618c8506820a140198428803b01cc0b4827b200500560088001000e03a40658191000605e400b80c501ae001400c80730cd21d4c01181170036058412c401180060314008800701d200641434003800e03a400a8093000e000c00c8011096e032c0398013000a0a2c1e7816d005a2d0c8ef8110802b007400c8011000612dc00380cb09f201cc334812b01f60054002819101d200040bc81d90142003408b81e72005007600c8011000612dc00380cb09f201cc334812b079e036c0748013000a0a2c00a8705019e03240428b4300fe07840e440038022001c07480cb003201cc33484b7003a1c141c880cf000631b41e98b4303c1000e00380cb01b603a400c8011096e00740028391020a324427b801503220004039832b09320f6401a81ef0006003407f85191f5d007600c8011096e00540028007019603a40c8857f000201cc334832b003a0224778877300a63214012817904c2057c0dc8bc3143a037c16381d9001a07ac0a081031efe01842f0817b103e467c86f900300ca07142318400803b006400884b7074a00540028007019603a40c8800100e619a400f87af0176047c00e817903b2003473681ea803f008c010801f000e03a433181fc8047006400884b7000e032c039866900fa15cc03540218032004425b801f000a001c06580e9032200040fe8055029e1c8c02d811702f1007e00a80730cd2177c0ae401d800e032c00c80730cd201340b1800700b610a200ac015003a01440088005000e032c07480130002006403984b702fa02ec380811f003e008430d85f70bf2)) (q (ReplayFast.packedGroup 4 0x21b2007c87b0002010c03d811b001a45cc2648037127d0026004807b000207b418282eb004d002600a80090022012c0668bcf00f609440074015801a00e2008c0010022012c00a80b7001a005c00d80750c1e02fa00dc001016e464c01b40178002012c05b83af00ad0056006815300710046002804b1792000405b813b002e01ea006c0110a9201ec00682eb05c20014008800d00f600042a486cd0a4a079c24382ef112100460068007009600a4864400d800e23240068001118500362bf8011074a04ec1d7800d118100460028bc900f601b4443400d800a1aec09285d50491001e028800580260014003800d00f600442f292cb0029006623f821d0291005606188868023030c466400d827e0032003c005002601ec467834d129a34a40474005801a001c2ed8169034e026c0028038800f0114009800d00f6009c000800f016e46546a18047022600f46c98ceb01720d0c3348169107a001c8238056801b004c03d80110096003400781e70d9a009a006c011002a0034009807b004e03546a1401180220054006801300f6006405c81a706f50066008812b00290046008801300f6006405c801b01860bdc01d401b912e03c4443401980f61a0c06182f6802b0044006801300f6005400c801b0186232200dc52f02b2006c460873f05d6) (q (ReplayFast.packedGroup 3 0x640068001926e269c0004019801e039c007803703ad004600780070022039c009807b0462005e4d3800f01ce03c44634011800e004c004400d80260032007c013000e0014004800f02fe1aec15c923f0171003e007801100322452008c0051792002400e80370992003c09d807b010201ec006808f110d003e00e800f000a032c06d84c900f60024006801b1792017400b808f03ce1a0c008401780f6003404780168037002403d800d011e006a00ec00d127e0034465826d0011000600089208037000457c40178002272200ac001123d00460008aba801f0004007807b0022010c09d92628023003c004807b01e2) (ReplayFast.packedGroup 2 0x4c0008007001100060078003000200dc008823880030034007800101ce00140aa853d0c6e170c017854508f206640058a2f1eca2b0a001c00500064b142f080688007000c00380150032004c004807b002e00da00ac007003200dc00880148033)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33414 : (runProg 6 (evenMask 217) (s33414,get4 s33414 0) p33414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33414 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4491,Z7554,(R u1 Z4 1)⟩,⟨(R u84 Z905 84),Z5285,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1827,(R Z5739 u117 117),Z1827,Z1827⟩,⟨(R (R Z2875 u117 117) u127 127),Z6812,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4748 u12 12) u76 76),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,Z5375,Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z5984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z6940,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4841 u12 12) u76 76),(R (R Z7847 u40 40) u104 104),(R u1 Z398 1)⟩,⟨Z1296,(R Z5471 u91 91),Z1296,Z1296⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R Z6288 u77 77) u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3645,Z7081,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),(R Z4961 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5612,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2619,Z6576,Z2619,Z2619⟩,⟨Z4215,Z7287,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4562,Z7604,(R u65 Z25 65)⟩,⟨(R u84 Z999 84),Z5310,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6847 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z7763 u28 28),Z289⟩,⟨(R u7 Z1149 7),Z5401,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6052,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z6982 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z472,(R (R Z4863 u12 12) u76 76),Z472,Z472⟩,⟨(R u84 Z1431 84),(R Z5501 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2431,Z6356,Z2431,Z2431⟩,⟨(R (R Z3895 u12 12) u76 76),(R (R Z7123 u40 40) u104 104),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R Z780 u12 12),Z5044,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5643 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),(R (R Z6656 u40 40) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4272,(R (R (R (R Z7357 u28 28) u40 40) u77 77) u104 104),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4656,(R Z7643 u28 28),(R u1 Z41 1)⟩,⟨Z1027,Z5333,Z1027,Z1027⟩,⟨(R Z1923 u117 117),Z5825,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z6875 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R Z7794 u116 116),(R u71 Z318 71)⟩,⟨Z1198,(R Z5425 u91 91),Z1198,Z1198⟩,⟨(R u43 Z2202 43),Z6136,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3447,(R Z7020 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4890 u12 12) u76 76) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1498 u77 77) u94 94),Z5525,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z6432 u40 40) u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨(R (R Z4008 u12 12) u76 76),(R (R (R Z7165 u40 40) u104 104) u116 116),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨Z811,(R Z5208 u91 91),Z811,Z811⟩,⟨Z1749,Z5682,Z1749,Z1749⟩,⟨(R Z2692 u20 20),Z6719,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4332 u91 91),(R (R Z7463 u40 40) u104 104),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4711 u117 117),(R (R Z7713 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5355,Z1076,Z1076⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,⟨(R Z3120 u128 128),(R Z6901 u77 77),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4821 u12 12) u76 76),(R (R Z7826 u40 40) u104 104),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),(R Z5447 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2280,Z6212,Z2280,Z2280⟩,⟨Z3517,(R Z7059 u77 77),Z3517,Z3517⟩⟩,⟨⟨Z663,Z4932,Z663,Z663⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5581 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2560,Z6500,Z2560,Z2560⟩,⟨(R (R Z4042 u12 12) u76 76),Z7247,(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨Z864,Z5241,Z864,Z864⟩,⟨Z1765,(R Z5703 u117 117),Z1765,Z1765⟩,⟨Z2825,(R Z6762 u116 116),Z2825,Z2825⟩,⟨(R Z4408 u117 117),(R Z7512 u28 28),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4516,Z7571,(R u1 Z10 1)⟩,⟨Z910,Z5290,Z910,Z910⟩,⟨Z1834,Z5745,Z1834,Z1834⟩,⟨Z2885,Z6821,Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4770 u12 12) u76 76),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),Z5379,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2100 57),Z6004,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3325,Z6950,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4845 u12 12) u76 76) u117 117),(R Z7851 u116 116),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5485 u91 91),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,Z6304,Z2401,Z2401⟩,⟨Z3666,Z7095,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z723 7),Z4985,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5626,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z6596 u116 116),Z2632,Z2632⟩,⟨Z4236,(R Z7300 u77 77),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4582,(R Z7621 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z1007 84),(R Z5317 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,(R Z5779 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2950 121),(R (R Z6851 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z293,(R (R Z4788 u12 12) u76 76),(R Z7767 u28 28),Z293⟩,⟨(R u71 Z1165 71),Z5406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,Z6072,Z2164,Z2164⟩,⟨Z3388,(R Z6990 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z484,(R (R Z4876 u12 12) u76 76),Z484,Z484⟩,⟨(R (R Z1443 u76 76) u91 91),Z5509,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2451 u127 127),Z6380,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7130 u28 28),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨Z787,(R Z5052 u117 117),Z787,Z787⟩,⟨Z1723,(R Z5648 u117 117),Z1723,Z1723⟩,⟨Z2668,(R (R Z6676 u40 40) u104 104),Z2668,Z2668⟩,⟨Z4288,(R (R (R Z7378 u40 40) u77 77) u104 104),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4665,Z7653,(R u65 Z63 65)⟩,⟨Z1044,Z5340,Z1044,Z1044⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z5830,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6881 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4807 u12 12) u76 76) u91 91),Z7799,(R u71 Z322 71)⟩,⟨Z1206,(R Z5429 u91 91),Z1206,Z1206⟩,⟨Z2242,(R (R Z6152 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3472,(R Z7037 u77 77),Z3472,Z3472⟩⟩,⟨⟨Z606,(R (R Z4895 u12 12) u76 76),Z606,Z606⟩,⟨Z1558,Z5537,Z1558,Z1558⟩,⟨(R u57 Z2509 57),Z6448,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7179 u77 77),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5212 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1753,Z5688,Z1753,Z1753⟩,⟨Z2738,Z6731,Z2738,Z2738⟩,⟨(R Z4352 u91 91),(R (R Z7480 u40 40) u104 104),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4734 u12 12) u76 76),(R (R Z7723 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5359 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5857 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6920 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4826 u12 12) u76 76),Z7831,(R u7 Z340 7)⟩,⟨Z1235,(R Z5454 u91 91),Z1235,Z1235⟩,⟨(R (R Z2290 u76 76) u107 107),Z6232,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3545,(R (R (R Z7063 u40 40) u77 77) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4938,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z5590,Z1606,Z1606⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6524,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4060,(R Z7253 u28 28),Z4060,Z4060⟩⟩,⟨⟨Z884,Z5250,Z884,Z884⟩,⟨Z1794,Z5712,Z1794,Z1794⟩,⟨Z2829,(R Z6772 u77 77),Z2829,Z2829⟩,⟨Z4428,Z7519,Z4428,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4539 u117 117),(R Z7591 u28 28),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z5298,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1853,Z5763,Z1853,Z1853⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6830,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z263,(R (R Z4774 u12 12) u76 76),(R Z7753 u28 28),Z263⟩,⟨(R u7 Z1135 7),Z5392,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z6957 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4851 u12 12) u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1337 u94 94),(R Z5491 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6320,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3794,Z7107,Z3794,Z3794⟩⟩,⟨⟨(R u71 Z748 71),(R Z5017 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6616,Z2655,Z2655⟩,⟨Z4244,(R Z7308 u77 77),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4639,Z7627,(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),(R Z5322 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1898,Z5786,Z1898,Z1898⟩,⟨(R u121 Z2954 121),Z6863,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,(R (R Z4793 u12 12) u76 76),(R (R Z7777 u40 40) u104 104),Z297⟩,⟨(R u71 Z1172 71),(R Z5413 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u110 110),Z6092,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3422,(R Z6997 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4880 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1464,Z5514,Z1464,Z1464⟩,⟨Z2461,Z6400,Z2461,Z2461⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R Z7135 u28 28) u116 116),(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨Z799,Z5197,Z799,Z799⟩,⟨Z1735,(R Z5659 u117 117),Z1735,Z1735⟩,⟨Z2674,Z6692,Z2674,Z2674⟩,⟨Z4302,(R (R Z7406 u40 40) u104 104),Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4680 u117 117),(R (R Z7673 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1051,Z5345,Z1051,Z1051⟩,⟨Z1957,Z5838,Z1957,Z1957⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6889,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4811 u12 12) u76 76) u91 91),(R (R (R Z7810 u40 40) u104 104) u116 116),(R u71 Z327 71)⟩,⟨(R u84 Z1213 84),(R Z5435 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2247 43),Z6176,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3495,(R (R Z7048 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z620,(R (R Z4901 u12 12) u76 76),Z620,Z620⟩,⟨Z1564,Z5559,Z1564,Z1564⟩,⟨(R u57 Z2524 57),Z6464,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R (R Z4028 u12 12) u76 76),(R (R Z7210 u40 40) u104 104),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5219 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5693,Z1757,Z1757⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6748 u77 77),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4372,(R Z7486 u116 116),Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4739 u12 12) u76 76),Z7731,(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5365,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),(R Z5864 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z3231 63),(R Z6925 u77 77),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4831 u12 12) u76 76),(R (R (R Z7835 u40 40) u104 104) u116 116),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R Z5460 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u76 76),(R Z6248 u77 77),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3550,Z7070,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z4946,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5600,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2596,(R Z6544 u28 28),Z2596,Z2596⟩,⟨Z4076,Z7258,Z4076,Z4076⟩⟩,⟨⟨(R u84 Z892 84),(R Z5264 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1814,Z5725,Z1814,Z1814⟩,⟨(R u63 Z2836 63),Z6794,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4452,(R Z7527 u28 28),Z4452,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4546,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),Z5304,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5768,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6839 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4779 u12 12) u76 76),(R (R (R Z7759 u28 28) u40 40) u104 104),Z269⟩,⟨(R u7 Z1143 7),Z5397,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨Z3373,Z6973,Z3373,Z3373⟩⟩,⟨⟨Z457,(R (R Z4857 u12 12) u76 76),Z457,Z457⟩,⟨Z1358,(R Z5496 u91 91),Z1358,Z1358⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6340,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3823,(R (R Z7113 u40 40) u104 104),Z3823,Z3823⟩⟩,⟨⟨Z758,Z5036,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5635,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R (R Z6636 u40 40) u104 104),Z2659,Z2659⟩,⟨Z4260,(R Z7332 u77 77),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4643,Z7634,(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5327,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1919,Z5820,Z1919,Z1919⟩,⟨(R u121 Z2958 121),(R Z6867 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4797 u12 12) u76 76),Z7781,(R u7 Z313 7)⟩,⟨Z1182,(R Z5420 u91 91),Z1182,Z1182⟩,⟨(R Z2188 u110 110),Z6112,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3441,Z7006,Z3441,Z3441⟩⟩,⟨⟨Z493,(R (R (R Z4885 u12 12) u76 76) u117 117),Z493,Z493⟩,⟨Z1484,Z5518,Z1484,Z1484⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6416,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4000 u12 12) u76 76),(R (R Z7158 u40 40) u104 104),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨(R Z806 u76 76),Z5202,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1741,Z5666,Z1741,Z1741⟩,⟨Z2683,Z6714,Z2683,Z2683⟩,⟨(R Z4316 u91 91),(R (R Z7429 u40 40) u104 104),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4688,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),Z5349,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5844,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z6895,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4816 u12 12) u76 76),Z7822,(R u71 Z331 71)⟩,⟨(R u84 Z1221 84),(R (R Z5439 u91 91) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2254,Z6192,Z2254,Z2254⟩,⟨Z3501,(R Z7055 u77 77),Z3501,Z3501⟩⟩,⟨⟨Z652,Z4926,Z652,Z652⟩,⟨Z1581,(R Z5568 u117 117),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),Z7226,(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨(R u65 Z853 65),Z5233,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,(R Z5698 u117 117),Z1761,Z1761⟩,⟨(R u126 Z2815 126),Z6758,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4390,Z7503,Z4390,Z4390⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4744 u12 12) u76 76),(R Z7737 u28 28),(R u84 Z183 84)⟩,⟨Z1108,(R Z5369 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5964,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,Z6934,Z3317,Z3317⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4835 u12 12) u76 76),(R (R Z7843 u40 40) u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1279 121),(R Z5467 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6268 u77 77),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3632,Z7076,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z707 7),(R Z4956 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5604 u117 117),Z1640,Z1640⟩,⟨(R Z2610 u116 116),(R Z6560 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4108 u117 117),(R Z7270 u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u84 Z901 84),Z5271,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,(R Z5734 u117 117),Z1818,Z1818⟩,⟨Z2858,Z6803,Z2858,Z2858⟩,⟨Z4472,(R (R Z7541 u40 40) u104 104),Z4472,Z4472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4494,(R (R (R Z7559 u40 40) u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),Z5287,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,Z5740,Z1828,Z1828⟩,⟨(R Z2876 u127 127),Z6817,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4749 u12 12) u76 76),(R Z7744 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5376,Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z5988,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,(R (R Z6941 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4842 u12 12) u76 76),(R (R (R Z7848 u40 40) u104 104) u116 116),(R u1 Z404 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5481 u91 91),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6292 u77 77),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3649,Z7083,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4962 u91 91) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u128 128),(R Z5613 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2620,Z6580,Z2620,Z2620⟩,⟨Z4216,(R Z7295 u77 77),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4563,Z7612,(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),(R Z5313 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,(R Z5775 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6848,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R (R Z4785 u12 12) u76 76),(R (R Z7764 u28 28) u116 116),Z290⟩,⟨(R u71 Z1158 71),Z5403,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6056,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3384,Z6983,Z3384,Z3384⟩⟩,⟨⟨Z473,(R (R (R Z4864 u12 12) u76 76) u117 117),Z473,Z473⟩,⟨Z1433,(R (R Z5503 u91 91) u117 117),Z1433,Z1433⟩,⟨(R (R Z2448 u107 107) u127 127),Z6360,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3966,Z7127,Z3966,Z3966⟩⟩,⟨⟨Z782,(R Z5047 u117 117),Z782,Z782⟩,⟨Z1706,Z5644,Z1706,Z1706⟩,⟨(R Z2664 u116 116),Z6664,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4274,(R (R Z7358 u28 28) u77 77),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4658 u117 117),(R Z7645 u28 28),(R u1 Z42 1)⟩,⟨Z1032,Z5334,Z1032,Z1032⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R (R (R Z6876 u40 40) u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4803 u12 12) u76 76) u91 91),Z7795,(R u71 Z319 71)⟩,⟨Z1202,(R Z5426 u91 91),Z1202,Z1202⟩,⟨(R u43 Z2204 43),Z6140,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3469,(R (R (R Z7029 u40 40) u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4891 u12 12) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u128 128),Z6436,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R (R Z4010 u12 12) u76 76),(R (R Z7166 u40 40) u104 104),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5209 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,(R Z5683 u117 117),Z1750,Z1750⟩,⟨Z2731,Z6720,Z2731,Z2731⟩,⟨(R Z4340 u91 91),(R (R Z7469 u40 40) u104 104),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4712 u117 117),Z7715,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5356,Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5853 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u116 116),(R (R Z6912 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4822 u12 12) u76 76) u117 117),Z7827,(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),(R Z5448 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2282,(R (R Z6216 u40 40) u104 104),Z2282,Z2282⟩,⟨Z3519,(R Z7060 u77 77),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4933 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),(R Z5582 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2564,Z6508,Z2564,Z2564⟩,⟨(R (R Z4043 u12 12) u76 76),(R Z7248 u28 28),(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨Z869,(R Z5243 u117 117),Z869,Z869⟩,⟨(R u43 Z1773 43),Z5705,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2826,(R Z6764 u77 77),Z2826,Z2826⟩,⟨Z4412,Z7513,Z4412,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4531,Z7577,(R u1 Z11 1)⟩,⟨Z915,(R Z5294 u117 117),Z915,Z915⟩,⟨Z1838,(R Z5748 u117 117),Z1838,Z1838⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6822,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4771 u12 12) u76 76),(R Z7750 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),Z5380,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),Z6008,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,Z6952,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4846 u12 12) u76 76),(R Z7852 u116 116),(R u65 Z422 65)⟩,⟨Z1322,(R Z5486 u91 91),Z1322,Z1322⟩,⟨(R u43 Z2402 43),Z6308,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3670,Z7100,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z736 71),Z4997,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5627,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2634 u59 59) u179 179),Z6600,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩,⟨(R Z4239 u117 117),(R Z7301 u77 77),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4628,Z7622,(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),(R Z5319 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,Z5781,Z1894,Z1894⟩,⟨(R u121 Z2951 121),Z6853,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R (R Z4789 u12 12) u76 76),(R (R Z7768 u28 28) u116 116),Z294⟩,⟨(R u71 Z1167 71),Z5409,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z6076,Z2166,Z2166⟩,⟨Z3390,(R Z6992 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z485,(R (R Z4877 u12 12) u76 76),Z485,Z485⟩,⟨Z1447,Z5510,Z1447,Z1447⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6384 u40 40) u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R (R Z3987 u12 12) u76 76),(R Z7131 u28 28),(R (R Z3987 u12 12) u76 76),(R (R Z3987 u12 12) u76 76)⟩⟩,⟨⟨Z788,(R Z5193 u91 91),Z788,Z788⟩,⟨Z1724,Z5653,Z1724,Z1724⟩,⟨Z2669,(R (R Z6680 u40 40) u104 104),Z2669,Z2669⟩,⟨Z4292,(R (R (R Z7389 u40 40) u77 77) u104 104),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,Z7654,(R u65 Z64 65)⟩,⟨Z1046,Z5341,Z1046,Z1046⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5832 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6884,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4808 u12 12) u76 76) u91 91),(R (R Z7803 u40 40) u104 104),(R u71 Z324 71)⟩,⟨(R Z1207 u20 20),(R Z5431 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2243 43),Z6160,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3488,Z7038,Z3488,Z3488⟩⟩,⟨⟨Z609,(R (R Z4896 u12 12) u76 76),Z609,Z609⟩,⟨Z1559,Z5544,Z1559,Z1559⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4024 u12 12) u76 76),Z7193,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z830 1),(R Z5214 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1754,(R Z5689 u117 117),Z1754,Z1754⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6732 u77 77),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4356 u91 91) u117 117),(R (R (R Z7481 u40 40) u104 104) u116 116),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4735 u12 12) u76 76),(R (R (R Z7725 u40 40) u104 104) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5360,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R Z5858 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),(R Z6921 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4827 u12 12) u76 76),(R Z7832 u116 116),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5457 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6236 u77 77),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3546,(R (R Z7066 u77 77) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z689,Z4939,Z689,Z689⟩,⟨Z1614,Z5591,Z1614,Z1614⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6528 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4064 u91 91),(R Z7254 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R Z885 u20 20),Z5251,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1797,(R Z5713 u117 117),Z1797,Z1797⟩,⟨(R u63 Z2830 63),(R Z6773 u77 77),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4437,(R Z7520 u116 116),Z4437,Z4437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4540 u117 117),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z5299 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1859,(R Z5764 u117 117),Z1859,Z1859⟩,⟨Z2908,Z6832,Z2908,Z2908⟩⟩,⟨⟨Z265,(R (R Z4776 u12 12) u76 76),(R (R (R Z7754 u28 28) u40 40) u104 104),Z265⟩,⟨(R u7 Z1137 7),(R Z5393 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z6024 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R (R Z6966 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z440,(R (R Z4852 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1339 u94 94),(R Z5492 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2409 63),Z6324,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3795,(R Z7108 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u71 Z749 71),Z5018,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6620,Z2656,Z2656⟩,⟨Z4246,(R Z7309 u77 77),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4640,(R Z7630 u116 116),(R u65 Z34 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5323 u91 91) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1899,Z5817,Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R (R Z6864 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R (R Z4794 u12 12) u76 76),Z7778,Z298⟩,⟨(R u71 Z1174 71),Z5415,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u110 110),Z6100,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3425,(R (R Z6999 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4881 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5515,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6404,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z3995 u12 12) u76 76),(R (R Z7140 u40 40) u104 104),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨Z800,Z5198,Z800,Z800⟩,⟨Z1736,Z5660,Z1736,Z1736⟩,⟨Z2677,Z6708,Z2677,Z2677⟩,⟨Z4304,(R Z7409 u116 116),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4683,(R (R Z7679 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1054,Z5346,Z1054,Z1054⟩,⟨Z1960,(R Z5839 u117 117),Z1960,Z1960⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4813 u12 12) u76 76),(R (R Z7818 u40 40) u104 104),(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),(R Z5436 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2248 43),Z6180,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3496,(R Z7051 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z621,Z4921,Z621,Z621⟩,⟨(R u63 Z1566 63),Z5561,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2525 57),Z6468,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R (R Z4030 u12 12) u76 76),Z7214,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5220 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5694 u117 117),Z1758,Z1758⟩,⟨(R u126 Z2809 126),Z6755,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4374,(R Z7491 u28 28),Z4374,Z4374⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4740 u12 12) u76 76),(R Z7734 u28 28),(R Z163 u12 12)⟩,⟨Z1103,Z5366,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z6926 u77 77),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4832 u12 12) u76 76),Z7837,(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),(R Z5462 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R Z6252 u77 77),Z2295,Z2295⟩,⟨Z3609,Z7073,Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z4948 u117 117),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5601,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2605,(R Z6548 u28 28),Z2605,Z2605⟩,⟨Z4084,Z7261,Z4084,Z4084⟩⟩,⟨⟨(R u84 Z894 84),Z5266,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1815 u107 107),Z5730,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2839 63),Z6795,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4456 u117 117),Z7532,(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4548,Z7598,(R u65 Z22 65)⟩,⟨(R Z969 u91 91),Z5305,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1868 u116 116),Z5769,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6841 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z270,(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R (R Z7760 u28 28) u40 40) u104 104),Z270⟩,⟨(R u7 Z1145 7),Z5398,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2140,(R Z6040 u77 77),Z2140,Z2140⟩,⟨Z3375,Z6975,Z3375,Z3375⟩⟩,⟨⟨Z459,(R (R Z4860 u12 12) u76 76),Z459,Z459⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z5497 u91 91),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u63 Z2415 63),(R Z6344 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3854,(R Z7118 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z774,(R Z5038 u117 117),Z774,Z774⟩,⟨(R u65 Z1700 65),Z5636,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z6644,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4264,(R Z7334 u77 77),Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4644,Z7636,(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5328,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1920 u117 117),Z5821,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),Z6868,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4799 u12 12) u76 76) u91 91),(R (R (R Z7789 u40 40) u104 104) u116 116),(R u7 Z314 7)⟩,⟨Z1184,(R Z5421 u91 91),Z1184,Z1184⟩,⟨(R u43 Z2194 43),Z6116,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3443,(R Z7007 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u43 Z512 43),(R (R Z4886 u12 12) u76 76),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R Z1495 u94 94),Z5519,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2487,Z6420,Z2487,Z2487⟩,⟨(R (R Z4002 u12 12) u76 76),Z7159,(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨(R Z807 u76 76),Z5203,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1743,Z5667,Z1743,Z1743⟩,⟨(R Z2689 u20 20),(R Z6715 u77 77),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4320 u91 91),(R (R Z7439 u40 40) u104 104),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨Z87,(R Z4696 u117 117),(R Z7693 u28 28),Z87⟩,⟨(R Z1073 u117 117),Z5350,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5845,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3107,(R (R Z6896 u40 40) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4818 u12 12) u76 76),(R (R Z7823 u40 40) u104 104),(R u71 Z332 71)⟩,⟨Z1223,(R Z5441 u91 91),Z1223,Z1223⟩,⟨Z2256,(R Z6196 u28 28),Z2256,Z2256⟩,⟨Z3503,(R Z7056 u77 77),Z3503,Z3503⟩⟩,⟨⟨Z653,Z4927,Z653,Z653⟩,⟨Z1582,Z5574,Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R Z6488 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),Z7241,(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨(R u65 Z854 65),Z5235,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z5699,Z1762,Z1762⟩,⟨(R u126 Z2816 126),(R (R Z6759 u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4392,Z7505,Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4745 u12 12) u76 76),(R Z7738 u28 28),(R u84 Z186 84)⟩,⟨Z1109,Z5370,Z1109,Z1109⟩,⟨(R Z2024 u104 104),(R Z5968 u77 77),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3318,Z6937,Z3318,Z3318⟩⟩,⟨⟨Z387,(R (R Z4836 u12 12) u76 76),(R (R (R Z7844 u40 40) u104 104) u116 116),Z387⟩,⟨(R u121 Z1280 121),(R Z5468 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6272 u77 77),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3633,(R (R Z7077 u40 40) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z710 7),(R Z4958 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5606,Z1649,Z1649⟩,⟨Z2611,(R (R Z6564 u28 28) u116 116),Z2611,Z2611⟩,⟨Z4112,(R (R Z7273 u40 40) u104 104),Z4112,Z4112⟩⟩,⟨⟨(R u84 Z902 84),Z5272,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,Z5735,Z1821,Z1821⟩,⟨(R (R Z2872 u117 117) u127 127),Z6806,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4482,(R (R Z7547 u40 40) u104 104),Z4482,Z4482⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4498 u117 117),Z7561,(R u1 Z6 1)⟩,⟨Z908,(R Z5288 u117 117),Z908,Z908⟩,⟨Z1832,Z5741,Z1832,Z1832⟩,⟨(R (R Z2877 u117 117) u127 127),Z6818,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4768 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z5377,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),(R Z5992 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,(R Z6944 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4843 u12 12) u76 76),(R Z7849 u116 116),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5483 u91 91),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6296,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3663,Z7089,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z720 7),(R Z4963 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5615,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2623,(R (R Z6584 u40 40) u104 104),Z2623,Z2623⟩,⟨Z4224,(R Z7298 u77 77),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4567,(R (R Z7613 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),(R Z5314 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z5776,Z1885,Z1885⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z6849,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z291,(R (R Z4786 u12 12) u76 76),(R Z7765 u28 28),Z291⟩,⟨(R u71 Z1161 71),(R Z5404 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6060,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3385,Z6985,Z3385,Z3385⟩⟩,⟨⟨Z476,(R (R Z4865 u12 12) u76 76),Z476,Z476⟩,⟨(R u84 Z1435 84),(R (R Z5504 u91 91) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2449 u107 107),Z6368,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7128 u28 28),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨(R Z783 u12 12),Z5048,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,Z5645,Z1712,Z1712⟩,⟨Z2665,(R Z6668 u116 116),Z2665,Z2665⟩,⟨Z4284,(R Z7363 u77 77),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4660 u117 117),(R Z7648 u28 28),(R u1 Z45 1)⟩,⟨Z1038,Z5335,Z1038,Z1038⟩,⟨Z1931,(R Z5828 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2964 121),Z6878,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4805 u12 12) u76 76) u91 91),(R Z7796 u116 116),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),(R (R Z5427 u91 91) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2207 43),Z6144,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3470,(R (R Z7030 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4892 u12 12) u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1554,Z5527,Z1554,Z1554⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6440,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7173 u77 77),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5210 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1751,Z5684,Z1751,Z1751⟩,⟨Z2732,Z6722,Z2732,Z2732⟩,⟨(R Z4345 u91 91),(R Z7472 u116 116),(R Z4345 u91 91),(R Z4345 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4716 u117 117),(R Z7716 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5357,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5854,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6918 u77 77),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4823 u12 12) u76 76),(R Z7828 u116 116),(R u7 Z337 7)⟩,⟨Z1228,(R (R Z5450 u91 91) u117 117),Z1228,Z1228⟩,⟨Z2285,Z6224,Z2285,Z2285⟩,⟨Z3521,(R Z7061 u77 77),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4934,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5584,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2570,Z6512,Z2570,Z2570⟩,⟨(R (R Z4044 u12 12) u76 76),(R Z7251 u28 28),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨Z881,Z5245,Z881,Z881⟩,⟨Z1788,Z5710,Z1788,Z1788⟩,⟨(R u63 Z2827 63),(R Z6770 u77 77),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4416,Z7515,Z4416,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4532,(R Z7588 u28 28),(R u1 Z15 1)⟩,⟨Z917,Z5295,Z917,Z917⟩,⟨Z1846,Z5750,Z1846,Z1846⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6823,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4772 u12 12) u76 76),(R Z7751 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z5390,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R (R Z6012 u40 40) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,Z6953,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4847 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z5488 u91 91),Z1328,Z1328⟩,⟨(R u63 Z2404 63),(R Z6312 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3756,(R (R Z7102 u40 40) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z739 71),(R Z5008 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1677 1),(R Z5628 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2651,Z6608,Z2651,Z2651⟩,⟨(R Z4240 u117 117),(R (R (R Z7302 u40 40) u77 77) u104 104),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4632,(R (R (R Z7625 u40 40) u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z5320 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1895,(R Z5783 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2952 121),Z6855,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,(R (R Z4791 u12 12) u76 76),(R (R Z7771 u40 40) u104 104),Z295⟩,⟨(R u71 Z1169 71),Z5410,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6080,Z2171,Z2171⟩,⟨Z3413,(R Z6994 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z486,(R (R Z4878 u12 12) u76 76),Z486,Z486⟩,⟨Z1459,Z5511,Z1459,Z1459⟩,⟨(R (R Z2453 u107 107) u127 127),Z6392,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R (R Z3988 u12 12) u76 76),(R (R (R Z7132 u28 28) u40 40) u104 104),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨Z794,Z5195,Z794,Z794⟩,⟨Z1726,Z5655,Z1726,Z1726⟩,⟨Z2671,(R (R (R Z6684 u40 40) u104 104) u116 116),Z2671,Z2671⟩,⟨Z4296,(R (R (R (R Z7390 u40 40) u77 77) u104 104) u116 116),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4667,Z7659,(R u65 Z65 65)⟩,⟨Z1047,Z5342,Z1047,Z1047⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z5833 u117 117),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6885 u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R (R Z7808 u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R Z5432 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2244 43),Z6168,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3489,Z7041,Z3489,Z3489⟩⟩,⟨⟨Z615,(R (R (R Z4898 u12 12) u76 76) u117 117),Z615,Z615⟩,⟨(R u63 Z1560 63),(R Z5547 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2515 57),(R Z6456 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R Z4026 u12 12) u76 76),Z7204,(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5215 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z5690,Z1755,Z1755⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6733,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4360 u91 91),(R (R Z7482 u40 40) u104 104),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4736 u12 12) u76 76) u91 91),(R (R Z7726 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5361,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),Z5860,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),(R Z6923 u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4828 u12 12) u76 76),(R (R Z7833 u40 40) u104 104),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5458 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6240 u77 77),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3547,(R Z7067 u77 77),Z3547,Z3547⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z4942,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5596,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6532,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4068,(R (R Z7255 u28 28) u116 116),Z4068,Z4068⟩⟩,⟨⟨(R Z887 u20 20),(R Z5254 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1803,Z5714,Z1803,Z1803⟩,⟨Z2831,(R (R (R Z6774 u40 40) u77 77) u104 104),Z2831,Z2831⟩,⟨Z4440,(R Z7522 u28 28),Z4440,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4543,(R Z7593 u28 28),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),Z5301,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5765,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z6834 u40 40) u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z267,(R (R Z4777 u12 12) u76 76),(R Z7755 u28 28),Z267⟩,⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6028,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z6971,Z3357,Z3357⟩⟩,⟨⟨Z446,(R (R Z4853 u12 12) u76 76),Z446,Z446⟩,⟨(R Z1340 u94 94),(R Z5494 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 Z2411 63),Z6328,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3799,Z7109,Z3799,Z3799⟩⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6632,Z2657,Z2657⟩,⟨Z4248,(R Z7320 u77 77),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z35,Z4641,Z7631,Z35⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5324 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1902,Z5818,Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6865,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4795 u12 12) u76 76) u117 117),Z7779,(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5418 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z6104,Z2186,Z2186⟩,⟨Z3427,Z7001,Z3427,Z3427⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4883 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5516,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6408,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R (R Z3996 u12 12) u76 76),(R (R Z7147 u40 40) u104 104),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨Z804,Z5200,Z804,Z804⟩,⟨Z1739,Z5664,Z1739,Z1739⟩,⟨Z2678,(R Z6712 u116 116),Z2678,Z2678⟩,⟨Z4306,(R (R Z7418 u40 40) u104 104),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4684,Z7682,(R u65 Z69 65)⟩,⟨Z1060,Z5347,Z1060,Z1060⟩,⟨Z1969,Z5841,Z1969,Z1969⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z6892,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4814 u12 12) u76 76),Z7820,(R u71 Z329 71)⟩,⟨Z1217,(R Z5437 u91 91),Z1217,Z1217⟩,⟨(R u43 Z2250 43),Z6184,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3498,(R Z7053 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z623,(R Z4922 u91 91),Z623,Z623⟩,⟨(R u63 Z1571 63),(R Z5562 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2535 121),Z6472,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4031 u12 12) u76 76),Z7216,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z849 65),Z5222,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,Z5695,Z1759,Z1759⟩,⟨(R u126 Z2812 126),Z6756,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4376,(R (R Z7496 u40 40) u104 104),Z4376,Z4376⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4741 u12 12) u76 76),(R Z7735 u28 28),(R Z164 u20 20)⟩,⟨Z1105,Z5367,Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5869 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z6930 u77 77) u116 116),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4833 u12 12) u76 76),Z7841,(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R Z5465 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R (R Z6256 u28 28) u77 77),Z2310,Z2310⟩,⟨Z3611,Z7074,Z3611,Z3611⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4954 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1637,Z5602,Z1637,Z1637⟩,⟨(R Z2607 u116 116),(R (R (R Z6552 u28 28) u40 40) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4100,Z7262,Z4100,Z4100⟩⟩,⟨⟨Z897,Z5269,Z897,Z897⟩,⟨(R Z1816 u107 107),Z5732,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2840 63),Z6799,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4464,Z7533,Z4464,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4560,Z7602,(R u65 Z23 65)⟩,⟨(R u84 Z997 84),(R Z5307 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5770 u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z6843 u28 28) u40 40) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z271,(R (R Z4781 u12 12) u76 76),(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),Z271⟩,⟨(R u7 Z1146 7),(R Z5399 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6044,Z2145,Z2145⟩,⟨Z3376,Z6976,Z3376,Z3376⟩⟩,⟨⟨Z460,(R (R Z4861 u12 12) u76 76),Z460,Z460⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z5499 u91 91) u117 117),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6348,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3866,Z7119,Z3866,Z3866⟩⟩,⟨⟨Z778,Z5042,Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5639 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),(R Z6648 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4266,(R Z7337 u77 77),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4650,Z7637,(R u1 Z39 1)⟩,⟨Z1023,Z5330,Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z5823,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z6869 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4800 u12 12) u76 76) u91 91),(R (R Z7790 u40 40) u104 104),(R u7 Z316 7)⟩,⟨Z1196,(R Z5423 u91 91),Z1196,Z1196⟩,⟨(R u43 Z2196 43),Z6120,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3445,(R (R Z7017 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4887 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1496 u77 77) u94 94),Z5522,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6424,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R (R Z4004 u12 12) u76 76),(R (R Z7163 u40 40) u104 104),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨(R Z809 u76 76),(R Z5204 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,(R Z5668 u117 117),Z1744,Z1744⟩,⟨(R Z2690 u20 20),Z6716,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R Z4322 u91 91),(R Z7442 u116 116),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨Z88,Z4700,(R (R Z7695 u28 28) u116 116),Z88⟩,⟨(R Z1074 u117 117),Z5352,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1975 u110 110),(R Z5847 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6899 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4819 u12 12) u76 76),(R (R Z7824 u40 40) u104 104),(R u71 Z333 71)⟩,⟨Z1224,(R Z5443 u91 91),Z1224,Z1224⟩,⟨Z2259,Z6200,Z2259,Z2259⟩,⟨Z3505,(R Z7057 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z654,Z4930,Z654,Z654⟩,⟨(R Z1600 u91 91),(R Z5577 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4039 u12 12) u76 76),(R (R Z7243 u40 40) u104 104),(R (R Z4039 u12 12) u76 76),(R (R Z4039 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z856 65),Z5237,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5700,Z1763,Z1763⟩,⟨(R u126 Z2818 126),Z6760,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4400,Z7506,Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4746 u12 12) u76 76),(R (R Z7739 u28 28) u116 116),(R Z189 u76 76)⟩,⟨Z1112,Z5371,Z1112,Z1112⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨Z3319,Z6938,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4838 u12 12) u76 76),(R (R Z7845 u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),(R (R Z5469 u91 91) u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z6276 u40 40) u77 77) u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3642,Z7078,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z713 7),(R Z4959 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5609,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),(R Z6568 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4192,(R (R Z7284 u40 40) u104 104),Z4192,Z4192⟩⟩,⟨⟨(R u84 Z903 84),(R Z5273 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z5736,Z1822,Z1822⟩,⟨(R (R Z2873 u117 117) u127 127),Z6809,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4484,Z7549,Z4484,Z4484⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4506,(R Z7564 u116 116),(R u1 Z7 1)⟩,⟨Z909,Z5289,Z909,Z909⟩,⟨Z1833,Z5744,Z1833,Z1833⟩,⟨Z2878,Z6820,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4769 u12 12) u76 76) u91 91),(R Z7747 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5378 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5996,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3324,(R Z6949 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4844 u12 12) u76 76),Z7850,(R u65 Z415 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5484 u91 91) u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2347 u77 77),Z6300,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3665,(R (R Z7090 u40 40) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z722 7),Z4971,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5625,Z1659,Z1659⟩,⟨Z2626,Z6592,Z2626,Z2626⟩,⟨Z4232,(R Z7299 u77 77),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4576 u117 117),Z7615,(R u65 Z28 65)⟩,⟨(R u84 Z1004 84),(R Z5316 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1888,Z5777,Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z6850,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R (R Z4787 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),Z292⟩,⟨(R u71 Z1163 71),Z5405,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6068,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3386,(R (R Z6987 u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z483,(R (R Z4866 u12 12) u76 76),Z483,Z483⟩,⟨(R u84 Z1438 84),(R Z5506 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6376,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R (R Z3984 u12 12) u76 76),(R Z7129 u28 28),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨(R Z784 u12 12),(R Z5051 u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1718,(R Z5647 u117 117),Z1718,Z1718⟩,⟨Z2667,Z6672,Z2667,Z2667⟩,⟨Z4286,(R (R (R Z7372 u40 40) u77 77) u104 104),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4664,(R Z7649 u28 28),(R u65 Z62 65)⟩,⟨Z1041,(R Z5336 u117 117),Z1041,Z1041⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5829,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6879 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4806 u12 12) u76 76) u91 91),(R (R Z7798 u40 40) u104 104),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),(R Z5428 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6148,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3471,(R Z7034 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z605,(R (R (R Z4894 u12 12) u76 76) u117 117),Z605,Z605⟩,⟨(R u63 Z1557 63),Z5534,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,(R Z6444 u116 116),Z2507,Z2507⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7176 u77 77),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5211 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,Z5685,Z1752,Z1752⟩,⟨Z2735,Z6724,Z2735,Z2735⟩,⟨(R Z4347 u91 91),(R (R Z7474 u40 40) u104 104),(R Z4347 u91 91),(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4724,(R (R Z7718 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5358,Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6919 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4824 u12 12) u76 76),(R Z7830 u116 116),(R u7 Z339 7)⟩,⟨Z1232,(R Z5452 u91 91),Z1232,Z1232⟩,⟨(R Z2289 u107 107),(R Z6228 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3524,(R Z7062 u77 77),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4937 u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5588,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2576,(R (R Z6516 u40 40) u104 104),Z2576,Z2576⟩,⟨Z4056,(R (R (R Z7252 u28 28) u40 40) u104 104),Z4056,Z4056⟩⟩,⟨⟨Z882,Z5247,Z882,Z882⟩,⟨Z1792,Z5711,Z1792,Z1792⟩,⟨Z2828,(R Z6771 u77 77),Z2828,Z2828⟩,⟨Z4422,Z7516,Z4422,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4536,(R Z7590 u28 28),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),Z5296,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,Z5761,Z1848,Z1848⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z6824 u40 40) u104 104),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z247,(R (R Z4773 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),Z247⟩,⟨(R u7 Z1132 7),Z5391,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6016,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R (R Z6954 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4849 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),(R (R Z5490 u91 91) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2406 43),Z6316,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3793,Z7106,Z3793,Z3793⟩⟩,⟨⟨(R u71 Z740 71),Z5015,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1678 1),Z5629,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2652,(R (R Z6612 u40 40) u104 104),Z2652,Z2652⟩,⟨Z4243,(R (R Z7305 u77 77) u116 116),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4636 u117 117),(R (R Z7626 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),(R Z5321 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R Z5784 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2953 121),(R (R Z6858 u40 40) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R (R Z4792 u12 12) u76 76),Z7773,Z296⟩,⟨(R u71 Z1171 71),(R Z5412 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R (R Z6084 u40 40) u104 104),Z2177,Z2177⟩,⟨Z3415,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1461,Z5513,Z1461,Z1461⟩,⟨Z2454,(R Z6396 u116 116),Z2454,Z2454⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),(R Z7134 u28 28),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨Z798,Z5196,Z798,Z798⟩,⟨Z1729,Z5656,Z1729,Z1729⟩,⟨Z2672,(R (R Z6688 u40 40) u104 104),Z2672,Z2672⟩,⟨(R Z4300 u117 117),(R (R Z7395 u77 77) u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4679 u117 117),Z7672,(R u65 Z66 65)⟩,⟨Z1049,Z5344,Z1049,Z1049⟩,⟨Z1956,Z5835,Z1956,Z1956⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4810 u12 12) u76 76) u91 91),(R (R Z7809 u40 40) u104 104),(R u71 Z326 71)⟩,⟨Z1212,(R Z5433 u91 91),Z1212,Z1212⟩,⟨(R u43 Z2245 43),(R Z6172 u77 77),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3491,Z7044,Z3491,Z3491⟩⟩,⟨⟨Z618,(R (R (R Z4899 u12 12) u76 76) u117 117),Z618,Z618⟩,⟨(R u63 Z1563 63),Z5549,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4027 u12 12) u76 76),Z7208,(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5216 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5691,Z1756,Z1756⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z6743 u40 40) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4364 u91 91),Z7483,(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4738 u12 12) u76 76),(R Z7730 u116 116),Z141⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5363,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),(R Z5863 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6924 u77 77),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4830 u12 12) u76 76),(R (R Z7834 u40 40) u104 104),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5459 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6244 u77 77),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3548,Z7069,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z4945,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5598,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6536 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4072,(R Z7256 u28 28),Z4072,Z4072⟩⟩,⟨⟨(R u84 Z891 84),Z5263,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1813 u107 107),Z5715,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2833 63),(R (R Z6788 u40 40) u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4448,(R Z7523 u28 28),Z4448,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4544,(R (R Z7595 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),(R Z5303 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1866 u104 104),Z5766,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6837 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4778 u12 12) u76 76),(R Z7756 u28 28),Z268⟩,⟨(R u7 Z1141 7),Z5395,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),Z6032,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3359,(R Z6972 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z450,(R (R Z4854 u12 12) u76 76),Z450,Z450⟩,⟨Z1353,(R (R Z5495 u91 91) u117 117),Z1353,Z1353⟩,⟨(R u43 Z2412 43),(R (R Z6332 u40 40) u104 104),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3800,Z7112,Z3800,Z3800⟩⟩,⟨⟨(R Z754 u77 77),(R Z5032 u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1695 65),(R Z5634 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R (R Z6634 u40 40) u104 104),Z2658,Z2658⟩,⟨(R Z4256 u91 91),(R Z7323 u77 77),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4642,(R Z7633 u28 28),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5325 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1908,(R Z5819 u117 117),Z1908,Z1908⟩,⟨(R u121 Z2957 121),Z6866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4796 u12 12) u76 76),(R Z7780 u116 116),(R u7 Z306 7)⟩,⟨Z1177,(R Z5419 u91 91),Z1177,Z1177⟩,⟨(R Z2187 u110 110),(R Z6108 u77 77),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3428,Z7003,Z3428,Z3428⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4884 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5517 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6412 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z3998 u12 12) u76 76),(R (R Z7153 u40 40) u104 104),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨(R Z805 u76 76),Z5201,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1740,Z5665,Z1740,Z1740⟩,⟨Z2680,Z6713,Z2680,Z2680⟩,⟨Z4308,(R Z7421 u116 116),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4686,(R Z7688 u28 28),(R u65 Z70 65)⟩,⟨Z1070,(R Z5348 u117 117),Z1070,Z1070⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5843 u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z6894,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4815 u12 12) u76 76),(R Z7821 u116 116),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),(R Z5438 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2253,Z6188,Z2253,Z2253⟩,⟨Z3500,(R Z7054 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z625,Z4924,Z625,Z625⟩,⟨Z1574,Z5563,Z1574,Z1574⟩,⟨(R u121 Z2541 121),(R (R Z6476 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4032 u12 12) u76 76),Z7220,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,Z5696,Z1760,Z1760⟩,⟨(R u126 Z2813 126),Z6757,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4380,(R Z7502 u28 28),Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4743 u12 12) u76 76),(R (R (R Z7736 u28 28) u40 40) u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨Z1106,Z5368,Z1106,Z1106⟩,⟨(R u71 Z2022 71),Z5956,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z6931 u77 77),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z7842 u116 116),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R Z5466 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2313,(R Z6260 u77 77),Z2313,Z2313⟩,⟨Z3613,Z7075,Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z4955 u91 91),Z705,Z705⟩,⟨Z1638,Z5603,Z1638,Z1638⟩,⟨(R Z2608 u116 116),(R Z6556 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4104,(R (R Z7267 u40 40) u104 104),Z4104,Z4104⟩⟩,⟨⟨Z899,Z5270,Z899,Z899⟩,⟨(R Z1817 u107 107),Z5733,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2857,(R (R Z6801 u40 40) u104 104),Z2857,Z2857⟩,⟨Z4470,(R Z7537 u116 116),Z4470,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4561,(R Z7603 u116 116),(R u65 Z24 65)⟩,⟨(R u84 Z998 84),(R Z5308 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5771,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z6844 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R Z4782 u12 12) u76 76),(R (R (R Z7762 u28 28) u40 40) u104 104),Z288⟩,⟨(R u7 Z1148 7),Z5400,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨Z3378,(R Z6980 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4862 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z5500 u91 91),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z2429,Z6352,Z2429,Z2429⟩,⟨Z3868,Z7122,Z3868,Z3868⟩⟩,⟨⟨(R Z779 u12 12),(R Z5043 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5641,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z6652,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4268,(R (R (R Z7338 u40 40) u77 77) u104 104),Z4268,Z4268⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4652,(R Z7641 u116 116),(R u1 Z40 1)⟩,⟨Z1025,Z5332,Z1025,Z1025⟩,⟨(R Z1922 u117 117),(R Z5824 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z6874 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4801 u12 12) u76 76) u91 91),Z7791,(R u7 Z317 7)⟩,⟨Z1197,(R Z5424 u91 91),Z1197,Z1197⟩,⟨(R u43 Z2198 43),Z6124,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3446,Z7019,Z3446,Z3446⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4889 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1497 u77 77) u94 94),Z5524,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6428,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z4005 u12 12) u76 76),(R (R Z7164 u40 40) u104 104),(R (R Z4005 u12 12) u76 76),(R (R Z4005 u12 12) u76 76)⟩⟩,⟨⟨(R Z810 u76 76),Z5206,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1746,Z5680,Z1746,Z1746⟩,⟨(R Z2691 u20 20),Z6717,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z4328 u91 91),(R Z7444 u28 28),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4704,(R Z7703 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),Z5353,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5848 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6900,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4820 u12 12) u76 76),(R (R (R Z7825 u40 40) u104 104) u116 116),Z334⟩,⟨(R u84 Z1225 84),(R Z5444 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2279,Z6208,Z2279,Z2279⟩,⟨Z3506,(R (R Z7058 u28 28) u77 77),Z3506,Z3506⟩⟩,⟨⟨Z657,Z4931,Z657,Z657⟩,⟨(R (R Z1601 u91 91) u127 127),Z5578,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2556 u117 117),(R Z6496 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4040 u12 12) u76 76),(R Z7246 u116 116),(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨Z859,Z5239,Z859,Z859⟩,⟨Z1764,(R Z5702 u117 117),Z1764,Z1764⟩,⟨(R Z2821 u117 117),Z6761,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4404,(R Z7510 u116 116),Z4404,Z4404⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7741 u28 28),Z194⟩,⟨Z1114,Z5374,Z1114,Z1114⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5980,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3320,Z6939,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4839 u12 12) u76 76),(R (R (R Z7846 u40 40) u104 104) u116 116),(R u1 Z392 1)⟩,⟨Z1288,(R Z5470 u91 91),Z1288,Z1288⟩,⟨Z2332,(R Z6284 u77 77),Z2332,Z2332⟩,⟨Z3644,(R Z7080 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z714 7),(R Z4960 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5610,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2613,Z6572,Z2613,Z2613⟩,⟨Z4204,(R (R (R Z7285 u40 40) u104 104) u116 116),Z4204,Z4204⟩⟩,⟨⟨(R u84 Z904 84),Z5275,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1826,Z5738,Z1826,Z1826⟩,⟨(R Z2874 u117 117),Z6811,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4486,(R Z7550 u116 116),Z4486,Z4486⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33414 ok33414)
