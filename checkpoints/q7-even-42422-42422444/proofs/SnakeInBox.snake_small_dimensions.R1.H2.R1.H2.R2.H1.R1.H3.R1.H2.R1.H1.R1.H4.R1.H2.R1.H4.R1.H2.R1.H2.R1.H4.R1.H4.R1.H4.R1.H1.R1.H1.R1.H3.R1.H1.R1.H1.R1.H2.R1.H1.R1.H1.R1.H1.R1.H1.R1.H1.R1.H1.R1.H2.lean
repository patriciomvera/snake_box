import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150539918246993887276) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 15301640278) (lf 15369412773) (lf 15369412773)) (lf 1035941177349128326) (lf 2040053)) (node (node (lf 42334217805837) (lf 12080332852) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 134699570298892) (lf 4228243499) (lf 4228243499)) (lf 12396716473473078771728) (lf 3260687)) (node (node (lf 46732801187861) (lf 8855473083357955145782) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 6494019600652427411464) (lf 105015642841239) (lf 105015642841239)) (lf 15101304989) (lf 3342687)) (node (node (lf 990895282651873428) (lf 16107765872) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691389105) (lf 999917870841004064) (lf 106115691389105) (lf 106115691389105)) (lf 131407143297191) (lf 954873082634993692))) (node (node (node (lf 1335431) (lf 9150666019036560490540) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 15435874394) (lf 127005875298467) (lf 127005875298467)) (lf 113813212455107) (lf 66528373178456)) (node (node (lf 647185) (lf 9150666023434607001652) (lf 647185) (lf 647185)) (node (lf 16174686381) (lf 1103503965503078436) (lf 16174686381) (lf 16174686381)) (lf 46734814781461) (lf 3178785)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 7010429357724455305228) (lf 12953526455) (lf 12953526455)) (lf 53332689952801) (lf 954863182198259723)) (node (node (lf 12819095707) (lf 8855464088253328293964) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1071957877524906022) (lf 14161584323) (lf 14161584323)) (lf 60480320979018) (lf 1008892084881113116))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 9150621013826612281444) (lf 101166882259080) (lf 101166882259080)) (lf 121509793849485) (lf 17249018097)) (node (node (lf 2214731789) (lf 7822338321638029361206) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 134703463465030) (lf 12282388643) (lf 12282388643)) (lf 48934106488855) (lf 3178801)) (node (node (lf 12416376969) (lf 1008922878186094676) (lf 12416376969) (lf 12416376969)) (node (lf 12819194011) (lf 101164465651724) (lf 12819194011) (lf 12819194011)) (lf 7181475939) (lf 126452897726550)) (node (node (lf 2617548835) (lf 1117009263874228308) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 999907981276201030) (lf 117111478853827) (lf 117111478853827)) (lf 1974385) (lf 125354795368476))) (node (node (node (lf 145136608681988) (lf 8265096207105371308084) (lf 145136608681988) (lf 145136608681988)) (node (lf 26391299260428) (lf 1103472077786349576) (lf 26391299260428) (lf 26391299260428)) (lf 6375989319) (lf 3350935)) (node (node (lf 5570207763) (lf 1035927976699150390) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 134704670769240) (lf 1499191) (lf 1499191)) (lf 15101272277) (lf 3342663)) (node (node (lf 87421711769747) (lf 1026943873765376096) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 891795194289324054) (lf 12684992669) (lf 12684992669)) (lf 134155788370116) (lf 9150395794262824747036)) (node (node (lf 29140078338083) (lf 131955623329876) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 118754235842640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974931) (lf 8855256905078282829868)))) (node (node (node (node (lf 155659) (lf 1008900880974168108) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 15435874390) (lf 125906229436549) (lf 125906229436549)) (lf 119310502109321) (lf 8121147495)) (node (node (lf 81000834017453136398098442) (lf 8855446060660679245876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 134702523662358) (lf 7449600047) (lf 7449600047)) (lf 6107603027) (lf 3195157)) (node (node (lf 12147925139) (lf 12214681654) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 101164197216264) (lf 135802505322647) (lf 135802505322647)) (lf 1826911) (lf 3309929)) (node (node (lf 1302559) (lf 8855392030659290234956) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 765702103586127908) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1071983720075411622) (lf 1080973872201596956))) (node (node (node (lf 1597603) (lf 7527091336166825705524) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 8486529217773582450784) (lf 11208532105) (lf 11208532105)) (lf 13691871426) (lf 1153058410315284696)) (node (node (lf 647199) (lf 8412580088802280210486) (lf 647199) (lf 647199)) (node (lf 16174817457) (lf 134701315129382) (lf 16174817457) (lf 16174817457)) (lf 46734747664404) (lf 3326241)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 666609716033650700) (lf 16711622839) (lf 16711622839)) (lf 53332622835744) (lf 1116992772206690358)) (node (node (lf 14966841503) (lf 9150621000632472748108) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 792726999885283370) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 1116978477548617756))) (node (node (node (lf 13221568645) (lf 1026930678283665460) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 9150666049822886068324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 112713499443340) (lf 17248952513)) (node (node (lf 3288473609) (lf 9150503894947532996662) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 16443179112) (lf 1482805) (lf 1482805)) (lf 4353854988144777773126) (lf 3326257)) (node (node (lf 14564139157) (lf 1117009269243183188) (lf 14564139157) (lf 14564139157)) (node (lf 104466222497946) (lf 828747003763834900) (lf 104466222497946) (lf 104466222497946)) (lf 15504023779) (lf 704523)) (node (node (lf 6644097059) (lf 1008922871877861460) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182403) (lf 111063023288394) (lf 125908377182403) (lf 125908377182403)) (lf 62129454063665) (lf 10469851164))) (node (node (node (lf 17716871177) (lf 8855392017465150701620) (lf 17716871177) (lf 17716871177)) (node (lf 97318390243469) (lf 1103486371437723656) (lf 97318390243469) (lf 97318390243469)) (lf 14966972619) (lf 3260681)) (node (node (lf 12013707411) (lf 1116992771199811638) (lf 12013707411) (lf 12013707411)) (node (lf 531458844581576742) (lf 5460866824533992112136) (lf 531458844581576742) (lf 531458844581576742)) (lf 136904298930377) (lf 3211601)) (node (node (lf 1286173) (lf 1117015866312949856) (lf 1286173) (lf 1286173)) (node (lf 1432179870104141854) (lf 1071957876451164182) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 1892455) (lf 7822239228152575868956)) (node (node (lf 55528894275589) (lf 131948912263254) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172896167501956) (lf 8781650096957661364312) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 679987) (lf 105564659515436)))) (node (node (node (node (lf 548883) (lf 9150593961442522431532) (lf 548883) (lf 548883)) (node (lf 1324087980348203042) (lf 16107044950) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 118760746303624) (lf 7986798647)) (node (node (lf 112710479093893) (lf 8855464075059188760628) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605713) (lf 134701985955872) (lf 35737416605713) (lf 35737416605713)) (lf 6107586627) (lf 3277079)) (node (node (lf 117110136283283) (lf 1035937878343729216) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 5534689831825006821388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123160269275294) (lf 3285391)) (node (node (lf 6375612447) (lf 1080976068271849548) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 855785095410728998) (lf 4765294659) (lf 4765294659)) (lf 66527500755045) (lf 954848888681562140))) (node (node (node (lf 1409359877) (lf 8264961099116549947444) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 125359358771296) (lf 12416589989) (lf 12416589989)) (lf 44535388921869) (lf 1153058410180837560)) (node (node (lf 1302673) (lf 954873084379824182) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 134701583761450) (lf 3691421747) (lf 3691421747)) (lf 121510330671253) (lf 3211559)) (node (node (lf 10671546515) (lf 136352327729216) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 8781316788803793485836) (lf 16711622837) (lf 16711622837)) (lf 1153045214564942040) (lf 13422878810)) (node (node (lf 53330676293661) (lf 131955086458956) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 972874282441506864) (lf 1613893) (lf 1613893)) (lf 62129856897071) (lf 8412724189696705167388))) (node (node (node (lf 11074183301) (lf 13423247412) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (lf 1695823) (lf 3187075)) (node (node (lf 5436219409) (lf 8412670160794827784246) (lf 5436219409) (lf 5436219409)) (node (lf 29140413874196) (lf 1103503967784779846) (lf 29140413874196) (lf 29140413874196)) (lf 66526426882133) (lf 3195205)) (node (node (lf 118759605059732) (lf 126457259802710) (lf 118759605059732) (lf 118759605059732)) (node (lf 1548469) (lf 999880487445200916) (lf 1548469) (lf 1548469)) (lf 15504007331) (lf 15301640203)) (node (node (lf 15235063971) (lf 8855464092651374805076) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 122058139566174) (lf 125908377215173) (lf 125908377215173)) (lf 62129386946608) (lf 6715425585324827770924))) (node (node (node (lf 13490069641) (lf 1008905279020646452) (lf 13490069641) (lf 13490069641)) (node (lf 846773498580123788) (lf 134699301863432) (lf 846773498580123788) (lf 846773498580123788)) (lf 16040845519) (lf 3195149)) (node (node (lf 14161207443) (lf 1008906379203444790) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 6493884492663606050824) (lf 101717107957911) (lf 101717107957911)) (lf 1117015867454554312) (lf 3342673)) (node (node (lf 18143888187405) (lf 1117018065336205412) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550622) (lf 882806692369694746) (lf 105565935550622) (lf 105565935550622)) (lf 65428391780423) (lf 8486322014807327686684)) (node (node (lf 12148056227) (lf 1035951066443415638) (lf 12148056227) (lf 12148056227)) (lf 1468229559387799623) (lf 2007219) (lf 1035937877001551916)))) (node (node (node (node (lf 1204357) (lf 9150620983040286703660) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109418018) (lf 15033172058) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 58829979623499) (lf 16577781943)) (node (node (lf 918820095555379332) (lf 9150620987438333214772) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11216124826914795126800) (lf 1103475378200330276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14295916691) (lf 3195163)) (node (node (lf 12147925125) (lf 112163071557696) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 6124985642184786214924) (lf 12416639157) (lf 12416639157)) (lf 14966964382) (lf 3187075)) (node (node (lf 4228112407) (lf 13690945612) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 101166210482214) (lf 5570617411) (lf 5570617411)) (lf 1621361844068098150) (lf 8855392004271011168284))) (node (node (node (lf 2483134469) (lf 8855256909476329340980) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 9150666047623862812768) (lf 101166882275492) (lf 101166882275492)) (lf 42336164282380) (lf 2007261)) (node (node (lf 1695903) (lf 1035937877672640566) (lf 1695903) (lf 1695903)) (node (lf 1482931) (lf 134701986218032) (lf 1482931) (lf 1482931)) (lf 9003002017000365523092) (lf 3326247)) (node (node (lf 819742003734659206) (lf 1080976074177642572) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 828753600296828940) (lf 16711688377) (lf 16711688377)) (lf 140752589668568) (lf 116557292945492)) (node (node (lf 87046201075363972919820304) (lf 1080980466318360660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505150469) (lf 909834889216999492) (lf 55530505150469) (lf 55530505150469)) (lf 131957436235982) (lf 8486529180390187106332))) (node (node (node (lf 1237127) (lf 9150503893848021368884) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 16643981418) (lf 26941055082509) (lf 26941055082509)) (lf 7449747535) (lf 3260675)) (node (node (lf 96766755176584) (lf 9150539923744552026166) (lf 96766755176584) (lf 96766755176584)) (node (lf 9002857885867424759956) (lf 134703731245130) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1549304248956297302) (lf 3211591)) (node (node (lf 1269787) (lf 1638486) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 999900282278887444) (lf 12953559213) (lf 12953559213)) (lf 57181383442500) (lf 7822194192156302082076)) (node (node (lf 12013887651) (lf 126458065109076) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 999906875724660804) (lf 117111747289221) (lf 117111747289221)) (lf 16175186096) (lf 7822239236948668891180))) (node (node (node (lf 221195) (lf 12080300084) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1103463281961631756) (lf 3288719399) (lf 3288719399)) (lf 12396716473473078771788) (lf 3326221)) (node (node (lf 1220629) (lf 8486529194683838267446) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 74772159660040) (lf 101717107859607) (lf 101717107859607)) (lf 51683154083866) (lf 3227993)) (node (node (lf 17594132365324) (lf 15436677222) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584096) (lf 107757508788256) (lf 4362584096) (lf 4362584096)) (lf 131407143526567) (lf 100066027552796)) (node (node (lf 12148121765) (lf 1035953265466703958) (lf 12148121765) (lf 12148121765)) (lf 927851487757353094) (lf 1859795) (lf 954857684774584364))))) (node (node (node (node (node (lf 155653) (lf 116559775957036) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 126450951569494) (lf 15369281669) (lf 15369281669)) (lf 119310502125765) (lf 2007269)) (node (node (lf 80999653353768227677749252) (lf 8412724202890844700724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1103503963892465676) (lf 7449468971) (lf 7449468971)) (lf 12396716473473078755344) (lf 3293455)) (node (node (lf 10182836931262867980292) (lf 9150620988537844842550) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 828755799051681800) (lf 100617327796375) (lf 100617327796375)) (lf 14832804045) (lf 3178857)) (node (node (lf 990895282651873420) (lf 16644636792) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744825) (lf 118754235842592) (lf 141300197744825) (lf 141300197744825)) (lf 135805189808295) (lf 109961632464924))) (node (node (node (lf 1597575) (lf 131952938975276) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 868442) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 113263389532354) (lf 8121139304)) (node (node (lf 385035) (lf 131953475846196) (lf 385035) (lf 385035)) (node (lf 132504104607917) (lf 134701181108260) (lf 132504104607917) (lf 132504104607917)) (lf 48933972254741) (lf 3211553)) (node (node (lf 117110136348821) (lf 12885606464) (lf 117110136348821) (lf 117110136348821)) (node (lf 136902151184567) (lf 7231790286609372577804) (lf 136902151184567) (lf 136902151184567)) (lf 53332287299617) (lf 100064618528822)) (node (node (lf 14966579355) (lf 9150611993433217990732) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 8191246172719034187814) (lf 15235326147) (lf 15235326147)) (lf 60480320978986) (lf 1026906483659030556))) (node (node (node (lf 9463472261) (lf 954873084245606452) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (lf 121509793800333) (lf 17249018081)) (node (node (lf 3288473613) (lf 8265060179407863906358) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 16443179088) (lf 12282388627) (lf 12282388627)) (lf 47834326425623) (lf 3211569)) (node (node (lf 14563860617) (lf 1026937276695609428) (lf 14563860617) (lf 14563860617)) (node (lf 12013887643) (lf 101164465848332) (lf 12013887643) (lf 12013887643)) (lf 6778806307) (lf 131948912230411)) (node (node (lf 2885984291) (lf 14227816532) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 108864000032838) (lf 125907571876035) (lf 125907571876035)) (lf 62129856913489) (lf 8855473069064303984668))) (node (node (node (lf 145136608681988) (lf 8412670159695316156468) (lf 145136608681988) (lf 145136608681988)) (node (lf 97318390292645) (lf 1103473177297993736) (lf 97318390292645) (lf 97318390292645)) (lf 7449731143) (lf 3178761)) (node (node (lf 1812127763) (lf 1080963973643943990) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 134705073422430) (lf 30239992635415) (lf 30239992635415)) (lf 136903762026697) (lf 3162443)) (node (node (lf 10671595675) (lf 1035951073020133472) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 828753600967917590) (lf 1564735) (lf 1564735)) (lf 134155788370084) (lf 98966515908636)) (node (node (lf 55528894275619) (lf 136353669906516) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 1071975465952673872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 974899) (lf 9150404810258172526636)))) (node (node (node (node (lf 286731) (lf 1116987273641672748) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 131948912394326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118760746303684) (lf 8121147479)) (node (node (lf 112710479126669) (lf 9150593965840568942644) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 1103503964563554326) (lf 1450033) (lf 1450033)) (lf 6107619411) (lf 3227925)) (node (node (lf 14295408787) (lf 9150666024534118629430) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 999900281473581064) (lf 135801968320663) (lf 135801968320663)) (lf 53332690034775) (lf 3342697)) (node (node (lf 2214846491) (lf 116561923440716) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119024) (lf 792723701350400036) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1108012517094375590) (lf 1117002669220626460))) (node (node (node (lf 873787397950718084) (lf 7822239241346715402292) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589991) (lf 1026943867457142880) (lf 12416589991) (lf 12416589991)) (lf 13826089154) (lf 1153058410315284664)) (node (node (lf 647215) (lf 8855301946572114755638) (lf 647215) (lf 647215)) (node (lf 16174686353) (lf 1103503965637296166) (lf 16174686353) (lf 16174686353)) (lf 48384216432660) (lf 3195173)) (node (node (lf 1252030385236402194) (lf 9150611986836148224064) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12953526453) (lf 7969660049559096819724) (lf 12953526453) (lf 12953526453)) (lf 53332220182560) (lf 112163608911948)) (node (node (lf 999903581552459926) (lf 126457528238156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 101166478917674) (lf 14161633475) (lf 14161633475)) (lf 62129856929895) (lf 10469687324))) (node (node (node (lf 10000375941) (lf 1035937877538422836) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 131956697071716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 120960038027404) (lf 17248821441)) (node (node (lf 5435957257) (lf 112162400469046) (lf 5435957257) (lf 5435957257)) (node (lf 29140480991253) (lf 134706147819630) (lf 29140480991253) (lf 29140480991253)) (lf 4353854988144777773078) (lf 3162431)) (node (node (lf 14564139145) (lf 14228717652) (lf 14564139145) (lf 14564139145)) (node (lf 103366039781530) (lf 101165002129428) (lf 103366039781530) (lf 103366039781530)) (lf 15369789635) (lf 1106010)) (node (node (lf 11208532131) (lf 8855446078252865290324) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 130854232637520) (lf 117111747322053) (lf 117111747322053)) (lf 62129789796432) (lf 9150666010240467468316))) (node (node (node (lf 1122437) (lf 9150539922645040398388) (lf 1122437) (lf 1122437)) (node (lf 103915460010125) (lf 1103489669972656136) (lf 103915460010125) (lf 103915460010125)) (lf 16040714443) (lf 3293449)) (node (node (lf 14161191059) (lf 12214550582) (lf 14161191059) (lf 14161191059)) (node (lf 531454995955236886) (lf 6051162634893771505672) (lf 531454995955236886) (lf 531454995955236886)) (lf 15101272265) (lf 3244369)) (node (node (lf 18143888236565) (lf 15034024032) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575607) (lf 101165404782618) (lf 12953575607) (lf 12953575607)) (lf 61029942616135) (lf 819740899860201500)) (node (node (lf 10773132750418740527108) (lf 136347495645270) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 1071978764487688286) (lf 1630279) (lf 1630279)) (lf 64877763379250) (lf 954873083708735532)))) (node (node (node (node (lf 548899) (lf 123156845821996) (lf 548899) (lf 548899)) (node (lf 1324114368627269666) (lf 16643981398) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 118760746287240) (lf 7986667575)) (node (node (lf 112711552835717) (lf 9150611980239078457396) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446957) (lf 16442327072) (lf 62126769446957) (lf 62126769446957)) (lf 6107586579) (lf 3293463)) (node (node (lf 10537312389) (lf 1117002671636545600) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 5682263784414951669772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15034212510) (lf 3309935)) (node (node (lf 2080595991) (lf 1117004865827684428) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 882806693175001126) (lf 5033730115) (lf 5033730115)) (lf 66528037642343) (lf 8265096193911231774748))) (node (node (node (lf 2483101701) (lf 8412535051706494795828) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 8855473106447699329120) (lf 11879620745) (lf 11879620745)) (lf 42336231399437) (lf 2105589)) (node (node (lf 1695889) (lf 109963377295414) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 134702523875376) (lf 3557187619) (lf 3557187619)) (lf 9003002018649834406084) (lf 3227943)) (node (node (lf 12282159251) (lf 112163608510540) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 828747003226963980) (lf 16711622837) (lf 16711622837)) (lf 123709958095064) (lf 123158725189728)) (node (node (lf 53330676293649) (lf 136353133035596) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505150531) (lf 8191327243009885143088) (lf 55530505150531) (lf 55530505150531)) (lf 13503521126143398363182) (lf 8486511165991677591580))) (node (node (node (lf 13221666949) (lf 7822338320538517733428) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (lf 5436465227) (lf 3195139)) (node (node (lf 9731940489) (lf 8486457137089800208438) (lf 9731940489) (lf 9731940489)) (node (lf 3557064724) (lf 134703462809670) (lf 3557064724) (lf 3557064724)) (lf 66526963769431) (lf 3227973)) (node (node (lf 972878684649324680) (lf 13422641238) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1548461) (lf 828753600833699860) (lf 1548461) (lf 1548461)) (lf 1876069) (lf 16644104312)) (node (node (lf 11476983971) (lf 9150611997831264501844) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 1071978769453793374) (lf 117111478853765) (lf 117111478853765)) (lf 141303419363505) (lf 810742496698466348))) (node (node (node (lf 13490069641) (lf 1026919677798563892) (lf 13490069641) (lf 13490069641)) (node (lf 846771849111306380) (lf 1103500665089097736) (lf 846771849111306380) (lf 846771849111306380)) (lf 62128917192783) (lf 3244301)) (node (node (lf 12013756563) (lf 8855446061760190873654) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 828739306377019400) (lf 105015777091751) (lf 105015777091751)) (lf 52232909840411) (lf 3342675)) (node (node (lf 17594132414484) (lf 15302459492) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581121) (lf 101166210138144) (lf 1581121) (lf 1581121)) (lf 61029808136231) (lf 819740901202378780)) (node (node (lf 15369281699) (lf 123152416637014) (lf 15369281699) (lf 15369281699)) (lf 12027736550504854511682) (lf 2023651) (lf 13423181868)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 1035953265466703962) (lf 12282290339) (lf 12282290339)) (lf 58829979639883) (lf 136356019617974)) (node (node (lf 918828891648401540) (lf 126455917625396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91882494649641645491191824) (lf 1103478676735262756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 116562394103954) (lf 3244315)) (node (node (lf 14295408773) (lf 8412670166292385923136) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 6272559594774731063308) (lf 12416639157) (lf 12416639157)) (lf 1843297) (lf 3219847)) (node (node (lf 6375596055) (lf 8412724216084984234060) (lf 6375596055) (lf 6375596055)) (node (lf 6644392003) (lf 972878685722574886) (lf 6644392003) (lf 6644392003)) (lf 1621361844068098148) (lf 9150539909450900865052))) (node (node (node (lf 4630618117) (lf 9150404814656219037748) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 131956428636256) (lf 96768164659336) (lf 96768164659336)) (lf 43985633050636) (lf 2007229)) (node (node (lf 113260302041222) (lf 1080973873946427446) (lf 113260302041222) (lf 113260302041222)) (node (lf 12148170915) (lf 1103500667773452336) (lf 12148170915) (lf 12148170915)) (lf 9003002018649834291348) (lf 3195179)) (node (node (lf 10134659209) (lf 1117004871196672076) (lf 10134659209) (lf 10134659209)) (node (lf 2039993) (lf 7453250294686092181516) (lf 2039993) (lf 2039993)) (lf 140752589652184) (lf 1008922871206674443)) (node (node (lf 10625756967207516225552) (lf 1117009263874195540) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021381) (lf 107764488208452) (lf 55531042021381) (lf 55531042021381)) (lf 16108085454) (lf 1026906484061798428))) (node (node (node (lf 1368199) (lf 112162266251316) (lf 1368199) (lf 1368199)) (node (lf 26391299309604) (lf 136355548954736) (lf 26391299309604) (lf 26391299309604)) (lf 5302214727) (lf 3293443)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 134705073340496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1549304248956297300) (lf 3227975)) (node (node (lf 10404098780955983101962) (lf 123158724870234) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559197) (lf 101165002719252) (lf 12953559197) (lf 12953559197)) (lf 57181383442468) (lf 94568469331996)) (node (node (lf 15235113123) (lf 1080980466318524500) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 8191327254005001420868) (lf 125907840311429) (lf 125907840311429)) (lf 140753663541424) (lf 8264961094718503436332))) (node (node (node (lf 352267) (lf 1008905279020679220) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1103472078054785036) (lf 4228259887) (lf 4228259887)) (lf 12396644407632502292496) (lf 3162383)) (node (node (lf 29139004465171) (lf 8855464076158700388406) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 6272631650169745866760) (lf 135802102669479) (lf 135802102669479)) (lf 50033282596890) (lf 3277145)) (node (node (lf 86322065875085) (lf 131954818023530) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738289045536) (lf 972885277557686304) (lf 35738289045536) (lf 35738289045536)) (lf 127008828350631) (lf 9150449837458353291292)) (node (node (lf 11611185285) (lf 125351439925334) (lf 11611185285) (lf 11611185285)) (lf 8486430125394151096454) (lf 1859763) (lf 8265096202707324796972))))) (node (node (node (node (node (lf 286725) (lf 1116987273641639980) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 1080990361923141718) (lf 99517413499013) (lf 99517413499013)) (lf 110514274869385) (lf 2007253)) (node (node (lf 81000833945388945089052676) (lf 8486511179185817124916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1103478675661520916) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 3326223)) (node (node (lf 10182981046450943836164) (lf 126456051843126) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 855785093397463048) (lf 105015642742935) (lf 105015642742935)) (lf 14832803997) (lf 3211625)) (node (node (lf 8117414155484147122316) (lf 954875276960628812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744817) (lf 122052770775072) (lf 141300197744817) (lf 141300197744817)) (lf 1108016365720846534) (lf 1026930676673052700))) (node (node (node (lf 1335443) (lf 136350985551916) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 16107044954) (lf 11879637157) (lf 11879637157)) (lf 113263389532354) (lf 8121139288)) (node (node (lf 647179) (lf 136351522422836) (lf 647179) (lf 647179)) (node (lf 132503030833297) (lf 1103478676869480486) (lf 132503030833297) (lf 132503030833297)) (lf 48384216547396) (lf 3244321)) (node (node (lf 117110136283269) (lf 12885639232) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515703) (lf 7305577262904345001996) (lf 1515703) (lf 1515703)) (lf 53332622901328) (lf 100064618561590)) (node (node (lf 12819095703) (lf 125358016593996) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 999890383721447462) (lf 13624729795) (lf 13624729795)) (lf 60480320782378) (lf 1035913683047989276))) (node (node (node (lf 10000343173) (lf 109963243077684) (lf 10000343173) (lf 10000343173)) (node (lf 58827026571307) (lf 1117018059967381604) (lf 58827026571307) (lf 58827026571307)) (lf 120960038027460) (lf 17249018049)) (node (node (lf 5435957261) (lf 8412634131997808754742) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 134704671424600) (lf 1466531) (lf 1466531)) (lf 65427317907527) (lf 3244337)) (node (node (lf 14564139159) (lf 1035944475950366804) (lf 14564139159) (lf 14564139159)) (node (lf 104466222563498) (lf 1071957875780075532) (lf 104466222563498) (lf 104466222563498)) (lf 7181492323) (lf 136348502523990)) (node (node (lf 2886000675) (lf 8412724220483030745172) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 1071965575314260038) (lf 117111747289283) (lf 117111747289283)) (lf 62129856913457) (lf 126454307012636))) (node (node (node (lf 145136608681988) (lf 8486457135990288580660) (lf 145136608681988) (lf 145136608681988)) (node (lf 97318390292621) (lf 1103478674856214536) (lf 97318390292621) (lf 97318390292621)) (lf 7449862223) (lf 3211529)) (node (node (lf 10134659219) (lf 1116992771199778870) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1103512765488545886) (lf 34638307581975) (lf 34638307581975)) (lf 14564368585) (lf 3195211)) (node (node (lf 10537361555) (lf 123158724952160) (lf 10537361555) (lf 10537361555)) (node (lf 35738356211759) (lf 999900282413105174) (lf 35738356211759) (lf 35738356211759)) (lf 1099004218327990436) (lf 900819991501651996)) (node (node (lf 29140078338053) (lf 123151745499222) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670170696942895236) (lf 122052770775120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 811091) (lf 100067101294636)))) (node (node (node (node (lf 548875) (lf 11543461932) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 868438) (lf 1368103) (lf 1368103)) (lf 110514207752328) (lf 8121147447)) (node (node (lf 112711552868493) (lf 123157382692916) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 1103503964831989786) (lf 35737416622125) (lf 35737416622125)) (lf 5839151171) (lf 3162391)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 101164197412872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12913153249393488019486) (lf 3162479)) (node (node (lf 2214846487) (lf 1008918473160179788) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620096901296) (lf 828755801064947750) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1108016365720617126) (lf 13423050780))) (node (node (node (lf 1089541) (lf 819754093999734836) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 8855464099248444571744) (lf 11879637129) (lf 11879637129)) (lf 1679437) (lf 9445854497302812229816)) (node (node (lf 9961593105864873607178) (lf 9150449851752004452406) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1080969475564863632) (lf 1103478677137915946) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 117112149942421) (lf 3227941)) (node (node (lf 1252047977422446610) (lf 125357211287616) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12953526453) (lf 8191020978444014092300) (lf 12953526453) (lf 12953526453)) (lf 123710025212121) (lf 116561655423060)) (node (node (lf 35736342749213) (lf 13691076684) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 101166479114282) (lf 15235375299) (lf 15235375299)) (lf 62129856929871) (lf 1026906483659063324))) (node (node (node (lf 11074117765) (lf 1080973873812209716) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 136354743648356) (lf 11611234467) (lf 11611234467)) (lf 990904631520952460) (lf 1157561459784024256)) (node (node (lf 3288604689) (lf 954863182332723254) (lf 3288604689) (lf 3288604689)) (node (lf 3557179428) (lf 1103503967247908926) (lf 3557179428) (lf 3557179428)) (lf 1777753) (lf 3350935)) (node (node (lf 101165137297544) (lf 123158724870230) (lf 101165137297544) (lf 101165137297544)) (node (lf 104465551409306) (lf 81369229426708) (lf 104465551409306) (lf 104465551409306)) (lf 15369789603) (lf 737291)) (node (node (lf 11476967587) (lf 123159530176596) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 999917876880851032) (lf 125907840344261) (lf 125907840344261)) (lf 62129789796400) (lf 131951865233436))) (node (node (node (lf 13490004101) (lf 116560312827956) (lf 13490004101) (lf 13490004101)) (node (lf 846773498580123812) (lf 1103490769484300296) (lf 846773498580123812) (lf 846773498580123812)) (lf 14966972615) (lf 3326217)) (node (node (lf 10403111059) (lf 8412724203990356328502) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 6124949611188743929864) (lf 105015777091763) (lf 105015777091763)) (lf 16711950553) (lf 3260753)) (node (node (lf 18143888236557) (lf 1035953272043389028) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 828753601236353050) (lf 106115691372703) (lf 106115691372703)) (lf 61029942616103) (lf 819740900128636956)) (node (node (lf 10773348923200854310916) (lf 737366) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1468220762757849154) (lf 2023669) (lf 109962706206764)))) (node (node (node (node (lf 9518817198302440800260) (lf 9150611975841031946284) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1324114369164140578) (lf 1026943867054456922) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 1663051) (lf 16712130791)) (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446929) (lf 134705073340448) (lf 62126769446929) (lf 62126769446929)) (lf 102157552558725185994768402) (lf 3326231)) (node (node (lf 12147990677) (lf 13423345728) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 666609712812425228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123160269275294) (lf 3342703)) (node (node (lf 4228112411) (lf 13690912844) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 891813892429758502) (lf 5570601027) (lf 5570601027)) (lf 66528037642341) (lf 8412670146501176623132))) (node (node (node (lf 4630585349) (lf 8486322028001467220020) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 126458870415456) (lf 12416491657) (lf 12416491657)) (lf 44535388872717) (lf 2105565)) (node (node (lf 1302663) (lf 1008916279908368438) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 1103490772168654896) (lf 3557187603) (lf 3557187603)) (lf 9003002018649834406036) (lf 3260711)) (node (node (lf 12282224791) (lf 1008918480139583564) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 101164465258508) (lf 1581241) (lf 1581241)) (lf 1153045214564942040) (lf 13422878826)) (node (node (lf 10625612834976808796176) (lf 1008922871206690900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042021443) (lf 909831590682116158) (lf 55531042021443) (lf 55531042021443)) (lf 132507192058063) (lf 9150593952646429409308))) (node (node (node (lf 13221798021) (lf 918833285802065972) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1117024657037197418) (lf 26941055131661) (lf 26941055131661)) (lf 5436465223) (lf 3227907)) (node (node (lf 11879456909) (lf 954863183674900534) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 134703731048522) (lf 99517816152213) (lf 99517816152213)) (lf 66526963769429) (lf 3342661)) (node (node (lf 118759605059720) (lf 131954818023510) (lf 118759605059720) (lf 118759605059720)) (node (lf 1548445) (lf 855785094202769428) (lf 1548445) (lf 1548445)) (lf 57731139264549) (lf 6715389547731715719196)) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 130854232637544) (lf 125907571875973) (lf 125907571875973)) (lf 17181843694) (lf 9150395803058917769260))) (node (node (node (lf 1646729) (lf 1080962874132316212) (lf 1646729) (lf 1646729)) (node (lf 846773498580074636) (lf 1103503963624030216) (lf 846773498580074636) (lf 846773498580074636)) (lf 62128917192781) (lf 3260685)) (node (node (lf 14161240211) (lf 9150593966940080570422) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 8781280757807751200776) (lf 105015777091735) (lf 105015777091735)) (lf 50033349713947) (lf 3178841)) (node (node (lf 17594132414476) (lf 126457259835494) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356162593) (lf 104465953177632) (lf 35738356162593) (lf 35738356162593)) (lf 4353927054535982596134) (lf 8855256896282189807644)) (node (node (lf 125905692565667) (lf 1080987063388209238) (lf 125905692565667) (lf 125905692565667)) (lf 127007083520195) (lf 2023635) (lf 918828887755554860)))) (node (node (node (node (lf 1597573) (lf 1116987273641803820) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1117018059967332442) (lf 15503515811) (lf 15503515811)) (lf 99739700883462732043010058) (lf 2039929)) (node (node (lf 918828892453732493) (lf 1116991671688314932) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11216124835161333678096) (lf 134701180911652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1744981) (lf 3277083)) (node (node (lf 14295670933) (lf 954868681233039424) (lf 14295670933) (lf 14295670933)) (node (lf 136901614297269) (lf 6493920523659648335884) (lf 136901614297269) (lf 136901614297269)) (lf 53332690018385) (lf 1116991672695062580)) (node (node (lf 6375858207) (lf 123158993305676) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 999900283486847014) (lf 13356277955) (lf 13356277955)) (lf 61030076604459) (lf 116558702215196))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 136354475212896) (lf 101166211170440) (lf 101166211170440)) (lf 121509793849541) (lf 1810621)) (node (node (lf 1187857) (lf 1117002670965456950) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 134701986414640) (lf 12148170899) (lf 12148170899)) (lf 52232775721031) (lf 3244331)) (node (node (lf 12416376981) (lf 13691846732) (lf 12416376981) (lf 12416376981)) (node (lf 12819341483) (lf 765688909446594572) (lf 12819341483) (lf 12819341483)) (lf 1859683) (lf 1080980466318344203)) (node (node (lf 10625756967207516209168) (lf 14227783764) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 11953868503918561476612) (lf 999906881764573252) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 131957436235982) (lf 8855464061865049227292))) (node (node (node (lf 1630343) (lf 954862082821095476) (lf 1630343) (lf 1630343)) (node (lf 26391299309580) (lf 1103464381204840456) (lf 26391299309580) (lf 26391299309580)) (lf 6375989323) (lf 3318163)) (node (node (lf 1543675923) (lf 1008906378532274230) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 16442523728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622493385) (lf 3260743)) (node (node (lf 85232590831888008332066826) (lf 126457259802714) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 909808493958610964) (lf 12685058221) (lf 12685058221)) (lf 55531914428452) (lf 6715425576528734748700)) (node (node (lf 8338730055520019054755) (lf 14227947604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 999907975907491910) (lf 125908377182341) (lf 125908377182341)) (lf 17181843632) (lf 8412535047308448284716))) (node (node (node (lf 614411) (lf 1026919677798596660) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1103475376589717516) (lf 7449485359) (lf 7449485359)) (lf 12396716465226540220432) (lf 3211535)) (node (node (lf 46732801122323) (lf 9150611981338590085174) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669463) (lf 6493992579054663139336) (lf 135802102669463) (lf 135802102669463)) (lf 15101305045) (lf 3277151)) (node (node (lf 846763051944411276) (lf 1638506) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362469408) (lf 999906875724562464) (lf 4362469408) (lf 4362469408)) (lf 135805726941383) (lf 105563585773596)) (node (node (lf 15369347237) (lf 1080989262411497558) (lf 15369347237) (lf 15369347237)) (lf 1035937878814244998) (lf 1728691) (lf 954857686116761644))))) (node (node (node (node (node (lf 548869) (lf 11543429164) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 1117019159478976598) (lf 125905692565637) (lf 125905692565637)) (lf 119310502125705) (lf 2007221)) (node (node (lf 81000834017446539126980612) (lf 1008905279691817012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1103478675795738646) (lf 7449468967) (lf 7449468967)) (lf 5839167571) (lf 3178773)) (node (node (lf 10537312403) (lf 1080963973644107830) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 909828288926007304) (lf 135802505322663) (lf 135802505322663)) (lf 14832738461) (lf 3228009)) (node (node (lf 990895282651824268) (lf 8265096220299510841420) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 869299194305118384) (lf 828753601907441700) (lf 869299194305118384) (lf 869299194305118384)) (lf 1108016365720846502) (lf 1035937875927810076))) (node (node (node (lf 1597587) (lf 900819993112264756) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 16643981402) (lf 12416508069) (lf 12416508069)) (lf 13826097355) (lf 8121024600)) (node (node (lf 385055) (lf 7822284278442500816950) (lf 385055) (lf 385055)) (node (lf 12953460881) (lf 134702523793446) (lf 12953460881) (lf 12953460881)) (lf 48384216547348) (lf 3277089)) (node (node (lf 7822230220957683957892) (lf 9150593972437638709312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622839) (lf 7453151215494289850380) (lf 16711622839) (lf 16711622839)) (lf 53332622901280) (lf 1035927978913873974)) (node (node (lf 14966579351) (lf 8855473095452583051340) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8781650069469870669862) (lf 14161600707) (lf 14161600707)) (lf 58830449360938) (lf 1080949679992782876))) (node (node (node (lf 11074084997) (lf 1008916279774150708) (lf 11074084997) (lf 11074084997)) (node (lf 58826892337187) (lf 15301689444) (lf 58826892337187) (lf 58826892337187)) (lf 990904631520952460) (lf 17248952545)) (node (node (lf 2214731785) (lf 8486421108292781178934) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 134705074077790) (lf 1466515) (lf 1466515)) (lf 52232641372183) (lf 3309873)) (node (node (lf 14563844233) (lf 1080980472224153684) (lf 14563844233) (lf 14563844233)) (node (lf 104466222563482) (lf 972854491232206860) (lf 104466222563482) (lf 104466222563482)) (lf 7181459523) (lf 1106006)) (node (node (lf 3422871587) (lf 8486511196778003169364) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 111063023091786) (lf 125907840311491) (lf 125907840311491)) (lf 62129856716849) (lf 1080949679992946716))) (node (node (node (lf 17716813828) (lf 954862084163272756) (lf 17716813828) (lf 17716813828)) (node (lf 95119232770189) (lf 134702523547656) (lf 95119232770189) (lf 95119232770189)) (lf 13893198023) (lf 3227913)) (node (node (lf 10403094675) (lf 12214517814) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 134706147213416) (lf 65424633159703) (lf 65424633159703)) (lf 16711885013) (lf 3178833)) (node (node (lf 86871888846994) (lf 1080987069293920352) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738356211743) (lf 101165136936982) (lf 35738356211743) (lf 35738356211743)) (lf 134155788124324) (lf 7527091322972686172188)) (node (node (lf 55528894341157) (lf 125351037190230) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 999917871512141912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811059) (lf 9150449846254446313516)))) (node (node (node (node (lf 286739) (lf 1008900881645305900) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1117024657037197398) (lf 56628540203047) (lf 56628540203047)) (lf 972888033719779464) (lf 7986798679)) (node (node (lf 95118293049477) (lf 8486529193584326639668) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 134701314785312) (lf 62126769446959) (lf 62126769446959)) (lf 5839151123) (lf 3227927)) (node (node (lf 117108525670547) (lf 136351656640566) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1071957875511640072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15034212558) (lf 3244399)) (node (node (lf 4228128799) (lf 1026932871938097228) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 828759099599880230) (lf 1597507) (lf 1597507)) (lf 62129454243941) (lf 7822338307344378200092))) (node (node (node (lf 872488965) (lf 819754094268170292) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 9150612004428334268512) (lf 12416508041) (lf 12416508041)) (lf 44535388921925) (lf 1121531563521802424)) (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 134701583564842) (lf 1466419) (lf 1466419)) (lf 119311307415701) (lf 3162407)) (node (node (lf 10256777044239291965458) (lf 12885770304) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1515701) (lf 666609717644263436) (lf 1515701) (lf 1515701)) (lf 141302345490649) (lf 13422878806)) (node (node (lf 53330676293663) (lf 9150666036628746534988) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 1071957877793341482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856929839) (lf 1116978477548650524))) (node (node (node (lf 13221601413) (lf 1117002670831239220) (lf 13221601413) (lf 13221601413)) (node (lf 11544125602) (lf 15435907174) (lf 11544125602) (lf 11544125602)) (lf 120960037978252) (lf 3162371)) (node (node (lf 5436088337) (lf 8265096208204882935862) (lf 5436088337) (lf 5436088337)) (node (lf 3557179412) (lf 134703462613062) (lf 3557179412) (lf 3557179412)) (lf 53332287348821) (lf 3178821)) (node (node (lf 118757323341960) (lf 125357748158550) (lf 118757323341960) (lf 118757323341960)) (node (lf 1581245) (lf 972858889278324756) (lf 1581245) (lf 1581245)) (lf 15504007363) (lf 15033491552)) (node (node (lf 12013838499) (lf 8486529211176512684116) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 118759604682840) (lf 112713432342661) (lf 112713432342661)) (lf 62129789599792) (lf 136349911810076))) (node (node (node (lf 1187977) (lf 98962087002164) (lf 1187977) (lf 1187977)) (node (lf 792728653582860428) (lf 1103492968507588616) (lf 792728653582860428) (lf 792728653582860428)) (lf 16040714439) (lf 3178765)) (node (node (lf 12013723795) (lf 8486511180285328752694) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 6272523563778688778248) (lf 101717107957927) (lf 101717107957927)) (lf 16711885001) (lf 3293521)) (node (node (lf 15944730714125) (lf 125357748207716) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 855785094605422618) (lf 12819292319) (lf 12819292319)) (lf 57731273252903) (lf 8412535038512355262492)) (node (node (lf 11611185315) (lf 1026943867054456918) (lf 11611185315) (lf 11611185315)) (lf 1468229558850871362) (lf 2007267) (lf 1008916279237279788)))) (node (node (node (node (lf 1106053) (lf 125355869110316) (lf 1106053) (lf 1106053)) (node (lf 1324114369164197927) (lf 1080987063388209242) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 58829040083011) (lf 16712130743)) (node (node (lf 774704907479523460) (lf 8855473082258443518004) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11215908654132681342992) (lf 16442523680) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14295916739) (lf 3162395)) (node (node (lf 14295474325) (lf 9150503900445091135552) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719541) (lf 6051198665889813790732) (lf 106115288719541) (lf 106115288719541)) (lf 123160269275294) (lf 3252619)) (node (node (lf 6375596059) (lf 1117004865827717196) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 909828290939273254) (lf 5033746499) (lf 5033746499)) (lf 1621357445551800420) (lf 954848890023739420))) (node (node (node (lf 1409392645) (lf 819754095341912116) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 15033253984) (lf 12416589961) (lf 12416589961)) (lf 43985633099844) (lf 2105533)) (node (node (lf 1695879) (lf 1026930678417883190) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 1103492971191943216) (lf 12282405043) (lf 12282405043)) (lf 9002984002601856041108) (lf 3309863)) (node (node (lf 100615985488019) (lf 1035940077903855692) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 738667311682322444) (lf 16711688377) (lf 16711688377)) (lf 140752589668572) (lf 1638535)) (node (node (lf 10625756950164884652048) (lf 1035944469373567060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 999903583229689918) (lf 55531042086981) (lf 55531042086981)) (lf 16108085478) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 8412634130898297126964) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 16107044970) (lf 24741897609229) (lf 24741897609229)) (lf 6376005711) (lf 3252619)) (node (node (lf 11879456905) (lf 8855392018564662329398) (lf 11879456905) (lf 11879456905)) (node (lf 9002857885867424759972) (lf 1103503968053215306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1549291054346977364) (lf 3162439)) (node (node (lf 118759605043336) (lf 136352864600150) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953559221) (lf 101165002522644) (lf 12953559221) (lf 12953559221)) (lf 57731139018789) (lf 900814493943431196)) (node (node (lf 15235080355) (lf 8855473099850629562452) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 8191327250706466537534) (lf 125908377247941) (lf 125908377247941)) (lf 140753663541424) (lf 900819992575393836))) (node (node (node (lf 106507) (lf 1116991671688151092) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 134699302060040) (lf 3288719403) (lf 3288719403)) (lf 62127843418129) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 101164196823048) (lf 135802505339063) (lf 135802505339063)) (lf 51683154083914) (lf 3211609)) (node (node (lf 15944663597068) (lf 1080990367828803686) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 130854232637472) (lf 4362584112) (lf 4362584112)) (lf 131407143526599) (lf 9150404801462079504412)) (node (node (lf 125906229436579) (lf 15033172054) (lf 125906229436579) (lf 125906229436579)) (lf 127007486189767) (lf 2023603) (lf 112161729380396)))) (node (node (node (node (lf 1204359) (lf 11543593004) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 15301640282) (lf 15503646887) (lf 15503646887)) (lf 99740291179273090748661770) (lf 66528440295513)) (node (node (lf 918828892453707908) (lf 12080463924) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460909) (lf 1103500666968145956) (lf 12953460909) (lf 12953460909)) (lf 48933972369429) (lf 3293467)) (node (node (lf 99516339626117) (lf 9150539929242110165056) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 828743704692031500) (lf 12953526455) (lf 12953526455)) (lf 53332690018337) (lf 12080701492)) (node (node (lf 10671579287) (lf 8486529206778466173004) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 101166210678822) (lf 13624713411) (lf 13624713411)) (lf 58830516477995) (lf 85767947468828))) (node (node (node (lf 4630683653) (lf 9150449850652492824628) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275464) (lf 1035953265735155812) (lf 101166882275464) (lf 101166882275464)) (lf 112713566560397) (lf 140753864720572)) (node (node (lf 1140957193) (lf 13423263798) (lf 1140957193) (lf 1140957193)) (node (lf 1499315) (lf 1103512762401538096) (lf 1499315) (lf 1499315)) (lf 52232775720983) (lf 3309867)) (node (node (lf 14563860629) (lf 116561655021652) (lf 14563860629) (lf 14563860629)) (node (lf 12819259563) (lf 792710507210866700) (lf 12819259563) (lf 12819259563)) (lf 6913040483) (lf 1117009264881107028)) (node (node (lf 1335331) (lf 1008922871206723668) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 107764488405060) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040902862) (lf 9150611967044938924060))) (node (node (node (lf 1122313) (lf 954862083089530932) (lf 1122313) (lf 1122313)) (node (lf 24741830492172) (lf 134699301470216) (lf 24741830492172) (lf 24741830492172)) (lf 7449731147) (lf 3326211)) (node (node (lf 1812111379) (lf 1026920777310191670) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 134706147213392) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 136904298930389) (lf 3293511)) (node (node (lf 10404368998033136959498) (lf 1638490) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685058205) (lf 999880487445594132) (lf 12685058205) (lf 12685058205)) (lf 125909316706469) (lf 7527082315773431414812)) (node (node (lf 1351717) (lf 9150666041026793046100) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 8781650087062056714310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 974947) (lf 819749697295401004))) (node (node (node (lf 1155085) (lf 1116991671688183860) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1103478675124649996) (lf 3154468903) (lf 3154468903)) (lf 101553901350691461298487312) (lf 3244303)) (node (node (lf 29139004465157) (lf 125356540198966) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841255) (lf 828753600028393480) (lf 105015642841255) (lf 105015642841255)) (lf 15101305037) (lf 3318163)) (node (node (lf 990878240020267148) (lf 1117024662405972080) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691421873) (lf 6979977248) (lf 106115691421873) (lf 106115691421873)) (lf 135805726941351) (lf 918844285615964188)) (node (node (lf 12148056197) (lf 1117018059967332438) (lf 12148056197) (lf 12148056197)) (lf 1035941177416278150) (lf 1108019663920054450) (lf 8855392013067104190508))))))
set_option maxRecDepth 524288 in
private def p25367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8a24ac6cd09291c2636687148e031b3438546ff8d9a1c02378c6cd0de11b5636686d48dfb1bfc38946fb8dfe1c22379c7110df91b4638886fa8d4f1c4435346538e36194a355c71b0da1197e38d86aa892b1bcc24a40158cbe005232dc65b0029196632c80148cab195400a46538ca60052327c64f0029330e0638cc29913038c6444d278a0a3152681c18b1a050cce1a88332989b0d4462646318c0218c260fc601183d30863008c208ac7180c2b142db8c0e0b6a16ec60705b9088e02d8222896b181425a43fb80ba0fea09cc0590271159e30185668acb180c2b244bb8c0a12ea25bc605096d12ce30284b28973181425c42d98c0e0b6216fc60705bd0b5e30382d68c571804315462f8c0218ba316c6010c590ff602e83fc87ff01741ff4c5b8c2a316a618c607186130ae1d28c2a97e7016c5f94cc399860182681c07901be05ac0ad44018a46340a0bfc6470bb905f60bf863d02f90e2e02e8400870f0e2c31b83868d2f1c6434b4d2581ce00aa691c02907cd348609980f68d0311c42dd44f589ea17aa056c6810159347e17286e49a3b13ac29d4d1b8916303268cc46f0175345e06b80ba9a2b002c1094d1386ea06d2688c2e50255018e03183ed1a1f1b5c3314d0d8d321b62685c0b3012d34263318068997732ec0dd4c93898e04b2372cc93015919ee38d86e480cb02b433d87190cc601940028c6a854b0a9405d4d0782d234160278098993302b464c812c99db33b41f64d0380d232a40dd4d018a36120267fc2e50d6d33f6238851899f7184c2f54cf9805e021a67bc0c908b6195a67ac45319e70e5c1f74cf1815a19ec38c86e708f931c663880ac99df11ac2154c67815a00cc6334ced800e0192342c685015933ae027809699d302b433d87190cc632c2673c5211829339665386ea99c719ec0564ce1838a31aa66fc02f191d31ae635821299370b9464d4cdd8d7a199e38b866700c5336e019829700c2336665386c499af32340344cd5836e1a94669c7170cce33460638068999f00cc0304ccd818e018214ec3750539332e26383ec999314842404c9b850a1ade64d86ff0d6e0844007800518f5326e33586931935324e6498216998f1a3c34d467d802a02b433e86528d7f1bfc35f46d38e2e1b4a370c6cd0dc132160568c8502b530560568481182a19ea662c3c31821330e65481b49983018c65fcca70ce532f6245850b09f1267e50d8419133d092603d824899771a3c3524cb98de21b3433c46778d7e1bfc33b4ca181aa09a4650465d8cba1bc2633cc6700c51a0e34180ac996f0c941874cb58b0e162c659c46f0b7532c601a8064995f12242f54cad88e21452645c19b191519860698660995700bc03046b38e2e1aca654c6a5194f1c5c3334ca5815a326409746c3817210aa35dc6bb0d860a62651c03100c119c638d867098d331a414c4ca1809a025a64bc71b0d75324e64b86b28db7062c0b680ad010a19ec38c866e8d5f013c04d46618086025a32ec0ad0cc21a12328c6af0d6e194432e86630dbe324a33fc67f0159195e056867b0cfe194432b86630db6324e6498064993f1c5c36d4c9d872e131c1f94c9b80c2000c09546c38e361b0a64acc9501591a3e38b868e99331a3c64bc7170cfd32563408c3302551b1e32e86c69927001c1f7468d8e321a32648c033018e323e0308c8d815a319e63386629917131c097469d8e221a7263acc750d5d32260c9812a990f1c6435746998e361a6236bc7190dad321634c867d8e3619f2641c67d0159320635081b698e331c43414c7f8cc6018263ec1b50d4a1ad632b866700d11a4634887110d6931ee0958c7980c231de3468c758e32198a639c6a30d131c6c3444c71842231be32e86b698db15042d04c6b8d6e02b432e868298d302b43608c678e3219ea632c04b012d268e10089a28c5311b428c41d7855217720eac1d503ae17fa271c60109c618a262ec60718b9318e145837698c3134c3124c5f890e129a62ec2b705b1316e30086410c51316630083290c5d30b6616802a98af0d5408a83338c020ae419982d898ab045c0c04c5186a23142629c1b106f131461978c4c989f01d42084c4d8c0a0ae408e82d8989703d407985fe989318043144c47868e0d24162824e988b0d6c31f4c438a060f5c22245618c061582620c487094930fe00c802707c1073e0e781cd069530f61a58c3b839a093a609c3a5182526a623389a7874a10aa4d1c60706560d5c16b49a19342268c2c785951351268e4d78591134d26864d189a10b26267a318c6430c6130e61a9834a8d971c643654c3786b218fa1fcc05d07f130d636e8c338e221a42618c35105720b5a617c0b7005530b60e781d10bfd30ae02e846707f130a6234842a984f1754612c4710175308e27f844a984319143184c1f8c2a18ba16ac02707420e8c09382d50bfd307627f844e983713a43184c198c0218c260bc47b0dae305638c86e69827119c21145138c0e08042b3450f8a2602e42874c11841207dc0154c0f8a0e18fa606c41909ed302e20c85a4981313fc31f4c078bfa17d40cf81a10621301620c84fa980703ac07a8180980303d40b34bff97fe272c26889f497ff134c26a89b897fb18343124bfb892e12640154bf98c4a2fde2f182cc97eb13944264bf383a6088a5f8c50b091613da5f7c8b309a622d25f6c29304b5) (q (ReplayFast.packedGroup 6 0x6c42954ea983ce0b4a752c5e3059d07260e481c70bd53a8e2a485629cfb181c75246db80f21b6a2c6c6491cf916262c685f30b113a7600683f29a8f05c46a34ddd8a063772716c095089d385e0e08e9c9b1f064c7164d89891212926a3c0851a8e041266cce1700c12fae1938ea897bf004c0028d8897bb0ac472f4bcd9b1e02125e0c6170646395a5d3c05d00ae104218ec617063a3a8a5d2ccd905312d9635583bc8e830cec7558ba500b2017402d8bcd17822d945ce84c10c5e18543a0856f17a12e9605b80b50a2d1a4610c8691025d2e8e5ee8ba5174615ac5d34bdd97d62f742b68bde97d715bc2b98bea9d5713bc39b4ea980b6016430b82bf062537f61b08dfc9d4f0ac42438cfa9d4b0d7c6074ea380b6016415b83129d43017402d8e9f8a92162a676c6690dba33b274ec27918d5194632882129d3717e42fe81dc9d33093c74bc2bf1d2b0d4c1a347a38f46134c3d84e9383823a4614382129d1f11ec333c6670dd53a3605985be9d1710fc211c39f08453a261aa8c0e82bf13cc0af4e8783361a0a742c1d3049d3a0e07881389d030c841c44dff869e37fa73fc4150b4139f61a7863e986f192c61b4e7b8bce0b4273cc5410ab139de2f084a69ceb140429b4e078636381a739c55b0bbe188a250c5e509421572738c5490ac137862b1856100aa3782737c5ab0a8a1682736c361012a09c2735c3c307aa00aa734c32f00ea054a733c04f013d399624285ea8c5b1914273862c9aef35dc0304e6380ea0902730c1e704b5397e30885450bd53976145825a9a9f062c6a74e5b866a395a72cc4750a49395e322862a9cab13b43164e5380ea0552728c3b70949393e20c8bf09c9b141c2254e4b8402158a5a4cb4b169205b458f4e49822e0612723c0f91c75391626e84b29c8718343114e4185620b3a71fc5410ab538f62fd82dc9c7713546de4e39883216826c6c4190b4d32fe22d8d8c8e2700bc0308cbf0e2538de26a8bfc9c6b1354719c489094d07660ec81db0bfd38c60e0864e9c5f15cc1f84e2d81c63262715c07d08ba1c2a5edc285033a19fa5bec51d0a192dee5bd851d0a462df25bdcbdb0a422dea714c0d504ca026a713c48909f138962a0855c9c4710c42178b229c430a4c1bb4d8788aa361c1f846bb8b3a1aea70fc02f0862021270ec4f30839386e2c082229a6f00fc69b4e1981ba038c5894e178ca61992663c19302b6331c0964e1580aa00aa709c1c304ae0922708c54f1c1f18642ff4e0d84ee070c129824a9c17118c2b583ee9c13067c07681389bcb119c6f24e07856e0d7c16c4e05810210ea701c36304860d12700c0d5013537fe1b582bf068937f62838095030d37ee27686309bf313f429d4df7890e133c2534df58a7e156a6f9c33105b137c619b8c209bdf045416c4ded83f20b5a6f5c4fd0c7d37a627e84b29bcf17e42b04de5874a0fea6f1c6410c7d0fa60f3825e87bf0f7c00e83e89bc30e7c1f04ddf80fa01dc6d184b69bbb0f5c25c4ddb8c920aa42eb4dd989aa18926ebc3d109753756323863e9ba7191c29d4dd18bf2158c2b0805507420f826e7c2b705b537361eb85649b9713342984dc98b2a188a6e3c4d1094d37162a6802a9b8718dc2ea4dc180ea104a6dfc64905520e326dec4a71b7717843124db98bbe15626dbc121097136d62a6854b005536ce1a9863e9b63182c3124daf89c214c26d6c4cd0c4936ae2668da9822e12d26d3c29304b9369608081769b470ec421c4da189a218926cfc20105ad367603e807b1b31366e0d881749b3315042d34d97891213ea68ac6df193e31bc68a867e9b2b01f422f870a9b270e7420183f89b23109c215839f1839363e33886d89b1b0e5c6c44d8b819201826c4c3ef1b0f343c0304d858086026229cc4eb0a6714e431a85329b070c9409c4d118332344235dc25303861aea638c079050a065463840e9804e03a4075838b1b0315dc2be85fe9aff0f2c2224d7d87520e9c2ff4c8580f60a046424d7b89fe11126bcc56f00ce35de63a82129aeb33dc1f04d738382333c63a82109ae30adc16b4d6f88ae1c2a6b6c059034a02ea6b5c02f086a01846b4ccbf0109359e1b883551abd359605f8caa9ac70a0c33f4d6186e2357e15f834a836b1a6435181b49abb06a46124d5b8a4611ea6acc39107d9355e07281389aab009c1fc4d53836e02146a8c6710d45353e017816d1985353623885bc9a970c2418085fe9a9311b41ff4d478d1619ca6a2c06919ca11ea6a1c52319a9350623683f89a7f10d40424d3d8a4606da69dcc330cb109ae135863e9a730e741f04c818e16320269bc4a3020934d60d485109a670e741c54d3184a2026a697c569071534b62b78d2b87220fba35dc2770d76092a694c6e708f533e61ce83e499ef0e8c1d085fe99c7018463b8c8899930ac416643158c823062186c30d0bee0c5236dc0c10db50b5602982d4993b01f467b4c91831a324260dc0cb08f51c6e22b8cc8853b09ec14e471988ba327238bc18d02591c5622a83ee8e2701dc67c47118c02306a0adc07902b5021e03b8086849701ec125415d80f205720afc07902bd020e03b8082883f01f420f441d80fa1072042c0770109022603b80888e1b11d421b46558e2e1952383c7170e0d1be638b86f88d5b1c5c356468b8e2e1a2a385c71919c5193e38c864e8dc71c6438646cd8e32) (ReplayFast.packedGroup 6 0x25471683c71e3a02de05b842a9e3b141c1e383db00563c060b281070309371e32385d48f2f0ec471645a59e02169a0edc3ad1e8506ae0ed8f60811b06ac78e8243082a02344f089dd1ee23de44a5408d9e5206ac0468f1d048610547aa8dc70f2e16942d385ab0bce3dfc7bc8f310f193dfe79887c49b8f28943e684890202371c5084f558486105452c85a70f9e14f42f285e702023d52794c41503563c7444f88a31e5221447bcc3cd1ce13dae0cf80ed02cd3d7e08085a70a7a17942f38f5585a212a40ef83b10ac93d0e1cf85609e3b023412184151e863d7c78e4f43913e1e5c4ee4f3588d616ea3dfcd990b4e1efc2ef8dd8887b165431341d59d4a188a046c1ab1352090c046846b087a3cd47a08f451e8610540ea89809e9b2fc45084f439e86227a7a2c3cd1e4d3d0e3218f4c9e8315247a24f358c86191431a8243082a3d0c227807f1ed63d0479a8f1d1b323d527b5c89f13ba24bc3e48a37020205e60d881789e8710541d88f431e823c746cc87c11ed6287a7a1c89f13ba0ec47a14f598a7e163c2ac4f4394463dac3e4443d8c020d4c4d484150c7e13fc21e8f2704863d647a18d9912e53dae080848909513d665118f57946e2fc450641d59dba1692046c1ab1eae18d4215839f089e02344d485bb08560eb41d58027003a099c1328f45004602ec300833b04722fcc0ea82bf0c2e0dbc1884f5788560e7c1d681ab0b7618041a989a90486105431f84ff0ac23d147b5889f1e9b28dc3e489dd1eca28327a2c6150b093d0e277840a835727140d54f338542176a48dc91b139924fe269893e969f2fc44de49c588d6247615085d89237286451e89f71eb21eda3d6c88117e221e23cbca2309123d5a0d5c2a108560e7c1d685610356099c4e241ab882a3ddc2158023073e009c00e81270f5a0d4c7bc82750882023405d8f7d048606ac1b1836f1e9a24bc3cb8f4513911e5e7a28c530f2d06ae12682431d3206ac7a18f491236366451889d5169a24740a28b4f0f81246e799891b169a36644548bfd12553d662448f589e2f0344678491d9e2e1f023d6c2a10f59246e48d891c8f5b1eb44e24f7b890e3d6248dcd9912353de632085dc938b10ac1cf89c49bc718046f149c5889e18d42ee47ad88560d0c0ac839f075a0eac7bb8243082a01fc13384410aca3de47be8f7b1b3224b43d689c51b361e523d6cda51b2e1eb27bec6470a6d3dee2ee86330c8224bc7bd87971b3627227bdc5d90b7e38447a24f7984863d0a7bbc64905461772767c46b1d9d3dd62438dc69ee7135425546518ca205527b8c5a50b5627627b7c60b18c13db630785ea9ed736645258a430b5616927b4c1cd0ac93d9e30588789ecb04046fb4f63820238ea7b0c1cd0ac53d7e7a98f5b1ebb13446d84f5b9b3229327acc1011b8d3d5e7ab81010f913d5e5068dc714b13d567a98df702021f027a9cd9914013d465fe876e9e9f04047204f4d9b3227547a5ca4d146238dc47f4f499e8a27727a3c101094d3d1652c8a371c6e24227a1c89f1e83366444a4f3f840e159279ec7cb0202277a79dc2a31d9d3ce61ed844e9e6f077c1694f359b3228c2799cd990b4e27143d885e71e6304041674f2f8ac214f42d34f2d82020b4a795c1fd0ac93ca6737889a9e4f07f42b347898b2a1e22792c4d50f153c8e26a89709e4307f42b14f1f8bca169a0b9c1b102e53c766cc89d49e37121c7624f1980ea053a78bc10103622d2a5a7c10103622d3a4abc4d5099e255a5ecc10109552dee15085dc96f3129c5a8c5e9059d2d362668b4d0a3a148c5bd84a316a12d365a68bd90a3e2de278ac60d10793c4e5fe883c96bf13544524b4d89462d7c28f8b4c9d1f032c7474c85832a32126a1c0cb1a85100606584009e23032c76b4f0f8b223b1a6a9c0c11aa533b60658cec9e1b031c0db4b7d88ae2df26c3c0cb1b0d03a623780e89d5f00e4757415f832e057a717c4631c5d34fe0628d3e998f038c6634d6b818a35aa38dc0cf0e350a76066829c9c8b13f4722441d88a61072766c1a31d993c2e0d181669bdf0d7c6f74ec981aa3b2275bc0371d6d38b62838e2c8c5b0ce43164f098b1e37d2783c1a906e11c4632187109ddf0ae47774e07822a381a782c07508193c0e2b9829a9e03179427d4eff8a8a169a77ec46d1b253bee08b84b89df303e41694ef7857e0c3a77ac33b18313bce19d862a9de3185472d4eef86a20d12776cbdf04293bae2fd858a9a630ae41a883468ca3355c0ab429b97be19420d7c6eb0b8e09f433f848108fa06bc2168d3105353ba62388d349dcf01440934bad97922f542ce8bac9dcb16542c98a3e9dc70edc7124ee189fa12d276fc0d504d20ab276ec9790b5625f276dc34b04c630f276cc849128604043c24ed78a4612026c2c0d31b093b562ff8cf71da715440154ed189aa1882767c6490bb510761c9842f083901060208557077d3b36234851483ab0164185830303aa17fc1d6802a9d97072c1114c158b923052764c26519d53b1e30486229d8b0ac42f54e918ae63a426a9c0371aa53b0e3588212802f008c00b844b07c13b060cd8c929d7f08c42b14ebd893a0f8275dc1991935330e0c68cc29d6f05c475b4eb980f607143294eb7818202126a9c1711aa5351e01b80c11a8d3ad62fc84b89d67140c1eb8eb19bce12e2757c259010d197632e847e9d5b))) (q (ReplayFast.packedGroup 6 0x3d92046c2a306a63c74046809503ea09ca3b1c21f1ded1a7e4e284a9082a1d8c7b9869f0f9e29344128f5b06aa079c1218cc91b2e243c0ac8d5e8d3f12242e08fc518da36647f8828301fa13dc6cb8465032e056c34f86fd1e1e16ca7e2c7c114620d5426a86250bbe18346cb85a711fe05641218d5e9ee728645138a1f101a3d8626a8e6d83ce2fe23b1c763112a220445283551b323fb471ac243057e407a6b3cd67188d271671a89c5084d38d6151808d0bc9372e26889f6948b142c50045e5854239b2254c5e50952076c215846b1f8a227c7e88a588f6300a412744a98bca12a444f8101148e3aa440f44a982d2008c15184290052009c1d68a4502d20a8c2f284a88c9305bc21c44a99446291c44f89ad091204041db84a88bcb405c0b487b10546372c3248e352036040420a8ddb0b5231b42d08a4d0bca15142538fd9148538d67b08649203638d27b0c649204138d620a81011c6a390475488ff143e3d847e04e35901a38d44094dcb882a372c81281db08563ef47a986471ee540966e587b1082a40947f59021082a3e32812c6470c823dce51e8a271ebf2fc45094dcb8f62405c0808ff11ebe11ac21581db204a372a7afd01702021ec40b482a31fe2105481381db085602cc05c8f530c6a18dc323810102d23d7c121891b00320b1c04b834b089e05641d88d971ee62862813d0250ba93f2e15f834b1e92059a6e5c1011f9636f427f8dcaa04b191c7e547b1884e10a42358029004e1ec41278ddb08d602e40b490188f6310a4013842708d602e480b816906a63cec48d82430f62175420a86411ebe3d6a3d8c169084e11ac79d8429004e02e41a9891b1b8e090c20a8f5f0c3a090c6cc81690f61408627f8536a02f405c81050238bda17bc2c25021882a408444a8c6d0b52175432088a4a043076c2158fbd1149407e7b0834aa03b1354446501b83b63d4c2155017882a405c6cc8c6d048616a44408d970baa056431b864706960afc7f650199b86246e0b3891aa02f22540ed842b1ea6191c3d6491b92360d2280ac4c71659404e2f482d086470afc6ff836b0c2e0c8c742830ea02313bc6f8500f9c8223f2806c2ab0bb9221626a8884a01716a42ec500586fa40141304dc58ace158c1ed8dc4a0130b342f382af0b4e168412185a9200f0d142ec836318c540160b882d2a00719240eb500183620df27ffcf2b19913ff62fd8c3c9ff7077c2b14ff989a225327fbc2ab0bb13fd60f38f2c9fe719047f44ff185a60b3c2f485e30952155c3114fef855602ea7f6c88d09aa3c4a7f3c6191fcd3fae20a8fc69fd3185c7f3c3270c553f9610f8cb69fc7079c1664fe1893e0b3a7efc04d013d3f7604081e718da09842d48fdb851617627ecc4cd18b53f5e0f38cc89fab128c7124fd3876e366421c82571dc53f467a98f630c8e28da7e7cea30b1208942ec4fcd83be3a8a7e5cf6314613f2631a85d49f8f31b42d485d49f8b19042ea4fc388d602ea7e0c34f057e0dac1a34ef78c323bda7dfc1e71dc53ef63208f5284bf020412f4fbb810210e27dcc2b113e53ede150826c9f6b13547d9c6090c493ec672088f49f5f191c5bd4f2b83be159a1bdc2a11e5509c60d8835318720d140ac83631b360dec03f828b04e13eb608087ba9b4b05646d24f718c16248a7b2c027075a29165228de09ea711ac2ea4b518c822dea522ce6b0ac2159c1d68207005527ce0ef82cc8f7f01d411d47bb96a212a23d8c7bb04861ec44f98f71145d1eee52289fb1ef61eea3d8c2430f623d2c5178f6513fd1ec63df87b09e9704046de4d61890e39424f9c4d509a227cc6cc89ee8edb11ac2df42a38eda0a8c05c842b075a3582795c1fd04d935861cf8f2a8edb02341a9876d08823e8248dc1671ac11db67be84150eda246c4e64ecf85622d3624585ea92372d3c4e1476d811a0d4c15180b908560e7c013801d024e378c20a87ad1d9e246c1a98de31e92113c5a6807f0eda06841a582af1e9615047d5848917e217ac7a98a129f5723ac5fe8a268edb0d4c7a4834902b21db27d4c92517e2248a3b6c76d12353e9e26887a08edb2d346d28d970eda2ff43d74ecf811a0d4c7678f49857e0dbc1a24ecf86a6378c7a447ad882a1eb4446482f97fa20ba151c353011a0a8c7678d6106913b3e0b38027138a10aa151c3530c920a8c13682711d9e1104135842b0be2009c61c8fa5868a3e8e0d081669f430a841384f9f816610aa7cecbfb096612d41cf810f00553e5e1cf84af005605940c24f918c423e3e3058f538c1a239a05bc24d0046024c5fd85031ea60f5c25c810b016d3d4e2818353049a090c20a8f971f1e3dfc7c884cd1ea53e3e7cb82431f1d3e6e2ca884c9f2f3e5c7ccc4e512f93e5e1268f918046024c5fd850309663e4425a4f958c2e3162049c50307b2024c2274f9381720dc27c8c39f021600aa7a9cf5b1b623d4a692c4b3096a0e7c6924f8f882a36647c6ca3114022fc450f40b7816e00aa7c5c019003a1b0e36181669eaf0e7c7ab4db78a060f646db4f8989ce12d27c3c4d317f93d5e27384b29e53288c20a8f56811b3ca40464f8589a213544f74f8385620b427c0c5e909f53ca612680231bfa044c0838f29005502de1d685608047008c05b4f7f8c02190c31f4f71899e27fa7b0c1591b2d3d5615082749e8720cc71b88829e530e7c7164f1d86c2) (q (ReplayFast.packedGroup 6 0x133434f4a1d8a060f5c25c80230bf615341d689110856039c05c8d2502cd246e305862291e3077c13046c3811a3f1c36147ad9fae23c2361c0b71e511a7e08b84ba8cef0f5c2b045e589a6254a0edc5bf0bb102de04680b70d3e140c7de842b07563d5a05bc08d1f8e19dc45280b708520e7c1d5808d1daa02dc213846b03b63cec1a98429004e02e433b84151236090c7ad80b7084e11ac0ed8f3b017210a4013835312360e7c1d683ab011a10542b281df04c6176c31a84b901f239ec81441db816e02340ed842907560e7c76a437b845a1622168c1e705a1076e05b86770852076c20a8a4d136620947ee87ce816f19dc05b888b10fe10545f88876816f02dc1bd8095011a024c28180230bca38b21bdc0b706aa023433b837b0f5a17f42428355082a1b0c474cd671b311eb62fe8485011a19dc20a8a4d07ae3d841a581590d8713ec513437b8a061b0c1bd8a4d0a821eb46d982d08f5b0ac4487437b8f5a0b141bd46c386aa140c20a82bf06f629342a08d99048620941a581e702b20b447c08a268b1b18642a885fe86f70d5428183d71ec212e4227817b069502de046858d0a0619dc1bd88e9016e1b0c7d084b9089e03e403f8dda91d3163420a8c6d1b3216a412188e9092e126480c842a91d3287477d8503082a12e407c88e91ebe3ec2474ce4111d1287620a8d99048631b42d48a1d1df70ec47128db383ce209250ec503097236cc31b844f0bb6012c06a809686f719dc0468a1d016e1b0c7d083530a0612e407c8db306f6403a6edc7cf147a05e44984a1d811a163433b84151e3a28745178bf113fd19de33b842708d6376c33b842708d6247433b8429073e0eac0138029084e023412790251dab141477d4db78a9a15826d9c2bf1f96039c1a54d258a0636dc015839f089e05ec25c4911849e0d2a3d6c3550b1a140c01183d703b63d843d6844f08560afc0488f648f5b0d5428183d703b63d84227842b069602440b28c2e8cef19dc046901b0f5919de04689110ced271e5fe88fe92233dcc2c6c6050a06163233bc67708520e7c1d5842708d602347e490088cef271c04686771a4a36cc281802313523da41ec839f087e0f2c76a842b08d63c3c7ec89109ed33dc44d48625099a102c48a4db386aa140c0118605082a31b46cc85a904863c3c7b48db720120ec41cf843f07963b54712842b03be079c05c8db304e61fc27b4c3550bfa401a2f2ced5049a17926e1c60b13d9349604685031a4a02dc7d090090d8717f424c86c31f4630e2692cd250ef917a62f482d09a4b10546cc824318da16a4046850300463f442668f6906c6370c3618349068a3e2c1628d24938f023480d89c69f3b045c7584f8d8c123cba4e3c08d082a3e3428183d7138e3cbc7cbc6090c162822797cde720413b561aa8f971f3936ce01282c51daa0d1430c83708cef10540b48db30a8219dc21384290172009c79783532053246c12185a69e5f19dc2148027084e02e41cf83ab005202341278169123618f48044677811a406c0468db3082a31b42d4891d082a3cbc7d4841518da16a42a085a70486140c21681690362314c1be836305161b0c33b8159069218dc2ed46c38bfa125c24c86c30699402625984b9099a3a9607c8ea49e5f105463685a91252204c0f38dc3201136ce0468db3084e10a48148f2f1f8f13f47e34f2f82d202e4013835312360e7c20a8f8d0486105479750299b6605a42148029084e093c013902588d6406605c90189b67023430284150a0640946d98647016e0dec7c64fa186a610fc7d0437b86a60dea813c44f0cc21032812c08d02d2406c20a8f1d1f19406e2818fc69e3b140c80d83d703b618dc227842b016602e47b080970032246a168c2d11e3a1572810cdad0965407e07c8e40a02f15340f985629d4b3a943124fed8c1226aa709c54d03ea158a33bcc6d1b320a0c6cd817301f203fc25a84b9099a0ec47568e25018a079c7098677010d3fae1d88e249fb70c943b14fd9843a16227e8cbf903ce1d6a7e3c6471b5d3c761d880f90971293e27284b4940739045fe80f9099a12d2046c08d13ba293c78e8a029f8b19047794fb58c020afc30b85fe9ec33d841274f73884e11ac6ed4f699fb60dda527c08d14063d4c52789e2938f26a42a48fcf0ac211ac1e3842a936f26dc4e34a4f811a26a40ed842b08d63f3c4ec8609149e0f344a54f5383b610a2501cf530c8e3fac5014f53811a270c20a8f529ecb02e4210802b06e20b1c1a24f53969e2732527c625099a102c4a549b789a626da501c08d13a926ee24589ba938b18243058a028f93121c4f545df91962f744d544a98a823b143ed408d811a271425486410c021f2474485de938b12a404689c50c8e39d43e449c5811a27144d48f5303b610ac2358fcf149d3d862a68f68949f296451b8fb5149d3d4e5238ef7913e207c52c8f61146d023604684a91dee3c760ed8fbd08553bde3208601082a1a7c7448fc70f811a7e32085de811b023434f8e3589fe3df234fc08d0c8e177e7a98426811b12a434f808d03b610ac2358ddb0bbd359e0ac82430695177e0ed842b1ea618dc4d4846b08523f3c05c84150bbe1f3c5138a530a8a169c1218d9702b2359a2efc9a90bbe133426a896b079a102a2efc415054618942ef86090c1a169c71a890485473ecc510408d8d3e008c04684290052) (ReplayFast.packedGroup 6 0x3a844de48f19b7621fa461c0170c2a230a1e1c0170c2a152415183551f6a230c28a8165078615247da82a31ba1230e2a48091118502d605a88f09b770d5449f8159144632f45064cc79316270c4ec89e118b310647374b4f86e20d1a1eac3d50ac926fe12b843890ff0d5443f872f12ae23dc15f8fbc92af3fec6644515857e185c48880290a2924fe3978fbd0c37158c15789f2816b02d41b8861a91e30d547b083db12ad21fe00b82a302b221fc32287b1146e23c40ac893e90ff0564151887f146e24fc47843c39ce20f0c24d493f933a3a8450c48f1937e261c602848b136921fe00b83550a0e378c78f8a3b0122141c0ac89290e9e204c50c829317c2365c20a887e918724fc738488b899a316243fc44b0ac601fc478487790563e1c42e485f9eb60b3a0e4c4690849005e0e4801710fe0a8c42f8f5d10dd005e15181c9118621ac00b88591116122444e8877181927165fe88389187072415188c310da13544e282bf1e252716151801703923f1c43648c3854621847ae88708bc73ef47b082c5058e39aa0e4c0170392178a35ecfe11cbd178e2f18a268cb308742c545e394b228f44e289b2839307242f142498386195435e82488bc7196446184d51b76135425283b10c4a178c3048a210a923da2461c2a31385196615189bf1eba27920e4c017169e072426a865917fa230c484841917e2239a461c4d517fa232a32cc4d50cb20afc2448d890762230c0ac8cbd180a283232cc2bf09aa36241d888c302b21962461c3551f01196665e8994839328dc7e588c30912301403c8169131a134466388f70562183417582cd059e072401e8658931b2ff447b48c3918626345fe4fcb857e28dc244899d180a05641aa8fbc931b13444c64fc9866a055a5a7cfc91e3e0a8c4ee8419169d3f26151898a9e3f0a8c4e64659981a17ac60281970a8e037c32c4437883210dc21c851d04ae3c7c27b465982b61a7432c4fc786aa3f1c6c4815907623e063978f809f8f365c42d8419113d3ce63978c3d1222006c01483e10ac93bee6cb89b308322962750c4891809383e00d802907c1169620c85a49b6f18942f084a4988f180c2a48e0e97cf080c2b34be18a9a152c77d493f878e24fa4abc3550e5e15842b183c7039e3bea49fcea11b6e158a39ac60d0c12234a048c50701223ce2397c5fb0a9a244230dc355188d0e0e304889a802f0a8c38f83cd09e21ec430d872f002e0e0c39a401787b60f341e3850705460d540d5834506923ac40bd8023002d1cd639a873380ae01640aa47318e66255c49f89488e5f1c7c398861b066a141c1aa82a3079a1cba5c1cbe1170614845f3472f89e21cba28ac025093614524a0ceb106891cce4a08ff912d11cbe0c08e0902a106ae0d5824e8c371cc4151871f079a0d5430d80b50e660dc43978c468c370f6c1e386031d623bec012854d093617fc30d81f31d451cc615f871f079a0d5439a80210e662444397c1590e5e32f43984db783e63bea39ac3db078e405c77d408d811a1112395c60d0c12241238fc71f0a96158238fc507088a141c2278091004636dc77d42a38e3e0f741e883c907ae0d5415182b902460b740fb8efb0e561cd4399873108322fc439742a38e3e0a8c1e888509f7b24440d5834a9f63213c7d5c4d310893e8e43f84d310dd3e862a285ab0b4521de28588769f3b220428588788e3f0a8c28285610bf215342a584b9021e0484091871f00553d7e75883469df70d54758802b02ca2442758c2c5058e00aa33bc10518e606da28ac603058a15342ff42a38a2a0a8c33b83d112be3bec1e883d7076214141aa89831bc63ac4285848b181a24f2758ceb107ae265234fc5050d3d3cd62828cbd02b231524e2c4191ebd19de2828f9c8547271433b83b107ae0f241e883dd1d4a0a8a758c4190e1a2602752c4d312b10a8e282861d06aa3a947588fa10e960a8c79a8faa9f43106421c807f030a056431285e109f53ac67588fcd17f134962828d248cef141433b4eb19fda18924e2cefb1ce227147584f8d8a0a045c27284ba9ee7186410f85490b0d3cbe26684ba9d63141479745158a2a0f444b54515946e286428a850506aa3dcc51e89f70916378c51d8eb1133a106427d8e6f02b228d42a4856503be30f415782cc9f1718647f24f81987a15927b9c5051ce23e3451a4f6993e61592758c505089a0d547b0817b1d613d862b08ffd0acd3d0607c8f369e6b0afc30185490c3217fc5fd82211e53162c2c38a1d88de0fe233bcde7201114561aa867708d23b3428a81a9188d19de16486768f63180c7444677943a26a479486c3082a1ec433b842708d63d023d8c6c31e5228743d884151e6a2fc45138f8711d53cd6282867708520eac1cf84b901f23904473467786aa19da3d8c9a9082a1ec479a8f419e823d347378a2117e228227a6cf4d14491ec63d8850506aa3da250ec6c31e523dcc3d88415143a3bc451d8e6f146928762828a3d11ee18341588625059e133407c8dd712d51ec66ff8f610f6210a233bc6770bf228727b0c3d71ec237fa7b9c415147639bc4d4850506aa3da451a8f351e813da6301864d0c7d1a7e273869e9ecb0a4c8024f5b81f206027abc4a30c4d3cee2778c1e9e3b0a4c80045cf8526173a787c5490ac93bee1e8897c9dab139c52c4e7b84b20b4a6edc39f0851359e2698a0c9a4b)))) (q (q (ReplayFast.packedGroup 6 0x141c4c188e902b2389c6cb8509088e023452d48e983ce0d2c61e82431d0a096c14587be919f06d44f148af83ce222e7548fd517f1217e65c847a906f13545fc8d890aae189a417ce6d105d1a7e1db8ee3124a12aa316c2430b52168a271cbfd106d106e0f38e2509460b4a191cd61132d06d619181b5002e28c2191c1b5146e06d420d832309c5106e0da8355083618b415f8527943227dc4ce848b0832149a316c1b509c7315c271441b836a315c1aa850709c60afc6f189291432204c4fb841b0916149e47484fa89c7204c47b8fd71119106e4468a3b03ce111a19ccfd7119d06d600b841b06460ce462b816906e6280450f8a47112a23fc245850b0562397c5218cbd0c2a06d431689d486731a7c20d83390a0a138a19cc32306aa0dcc0b48339144628344ee8cbd0a1606d219cc64506e605a42a0888b10be0ce41c6828b125e12247138c0d02b206d4403899503ce141c45741b5899e37dc29385251a06062c06781b4925f26f443f88da9117150442f850b2022256242fc9ed11d63a9c4e1469f86aa315c43c889f11023e742458c0d10b632f4283899902b20602271c62d0bea279220dc0170836138c50f89a5148e393c50044e38836222c62b885f0d3e24bc271889f14ae079c3208cc91fd22422271c4191fa62fc47a689bd10f219040f38cc911ce185c27189588e5b19047f3469f8c020d5442d8995135a1fdc0f38cbd199238940ac88cb07620afc30b869f0e592f0620c8fd2924b03e40ef82dc9117106c62b888b10be24943fb892f903e393c403492586aa0a4c492892f113e28340f38cbd04b633240ac82431abe2422497c41917e21c347e983b10d3e26f2492c85b132a079c65e8bed199205641218d5f1195217e62b885f1019222e48c8923124a393c4974447882a0a4c130807f1c4a0ec4223485f9102079c664885e8c5f0cec317441b9116005c20d8159140232f450f49a387621572445c41b02b2222c4038cbd1019222e62b888b110232f443c488b83ce332442f8cbd11ce185c194862f09de256242fc8eb0db7185c194862f09f313bc4af441b90be005c62b83550a0e378c2168601125a22545258a47102e280450f850b091613e427b841b0db6222c47f46db8526184c7628cc91c420df42cf81e506ca1b6c6d3485f98ae141c42f89a293cb045c7c4485f86aa141c6f1860110be222e15f861718aa1cb242fc88b13ca0ac442f49e5921a1f9414981e7115f098403f8182911722bc4928923111624ba4d8c5410bd5268e1aa88790302266607c81171bee21b24c5c5410b4524fe09e818091e30f2c7c648c380ba3462445c54110ff0ac42458cfa8e5b24441a580250e591ec62ee823308191d2e6be838a8e5b00a424d81d88bc70edc6c44023987a008a1e1c48713c90cde1b18eee866330f408a82dc8047391c16e4017804618741518016863b0c6416c42a3857202d61978dee8047008c52c872d016a227a011c023144e02d439688808047008c51e80b50e5a2232011c0230546005c15c89a28547008c808833680470cdc05a82a30a0e0f34048831d002e111401183c2863b0d547b085610ace05940b1854b17c20c747ce874085470cdc151835506621d4c4f18efb02b2178a198c0b505460d543a5833110d91d2e05a84890e5a216c7ce8c0c8e5b0d54198c2b906610f0e1aa82b907862f842f185610e5a158a397c469084d0cc61988d9e8e5b059466245158402159219bc96b0e5e0cdc28a801705461cb43a5472f866e257c4c184d50e5d1d2e1aa82b91f7a05941e18be10ac2158c1e38c108e5f362431283b10c121c9673889788e3f1054315c3b10889186e34486d88a2b0a8c4a5895f06aa0a8c19b801705723ce40ac851512790c760fb8c11063a177e12783711ddd1456750897c8787047c10482dc866f02d462b8850816b0b2400b80b5066e40444be43378a2a0a8c1648017016a21fc1aa83c30bbe1cbc72d83371be217dc61e8911069615940e984090479177e32287b102b2177c6dd89c28bbf2f0470481591d4227b46fb80f909de0ce40a843c385460b2400b80b50c8a1ec41e182c9002e02d41aa85df066e36fa2efc15905460b2400b80b50c8a1ec428a85df1de2331a2efcea112bd145615182c9002e02d432287b1135a19143d88ef11782262c4cc84890bbd0f0e1aa872f0c363ce20d5c04f030902d643f88f10c5602d42a483c3118606ac4ab88ea835715240d5851508321c345f883b10aca077c66488e68a2b255c46541ab936210647a640b58c5623c443f8017054602d428a8cc703560d54244871f1356241475081590e5e255a38fc72505621c7a392ce5f0e3f243462c88ca8b9f39ac2b0451585460d5428a81591b7606ae4cc8a251442203449284750b56173a05ac8f106aa1d2c05a81630e3e0f342b081ab0bf624fa38fc2a3012202d438f888b078e058c5ee85fb1d62158c7dc872497bb06ac1aa893f86e20d12445c94b091222fc5ee89788e97024400b874b079a15845f58be08e971c7c1d880910546222c4e1874b17c224fa445c94b1b12185c445493f8c2e15847da83b1090a222c252462b802e0a8c1aa8de30c82141c49f861518b639c4751862b09de01542a483e1073a089c2c5493f86aa005c6f1850711e221fc1518ff3127e05646dd8a21138623ac4f685450c223c6a6ddccbd132a) (q (ReplayFast.packedGroup 6 0x87c66282031a71331630c858a995f180c62bc823002d2636282898d005531260758184984700ac0b28f5e9823041c6904bd7856e3842411c35510452f061e4849709712ece74685d8970306a41a34a9f86be059408681848baf3a342eb4a5793c636245134a37807634fa4f5c2b905b127161cf802a93830374096424b8b3a092a254c0b1095126ee23683fa935b131c6c7499797022f5c1ba8bb283b730bc0ed47c980461f244e0498d821e0d54486c165030123a630c88670bfd233e5fe88be91970e7444348af8626227607885fe912f219c18742d78ac617ec16b488785760af4015487b8e561892433c2c110cd21de0d3815490cf0b0c015485d88e2176241bc99d083228621e1c4a51b120f0a417c50517f600ac08784b4904714046ea481d812a3932407c11505bd202e0d3830c90133e5c31140b7899a02da403c46d08211c7e48d89bc8d3f308c6c884211851177e325853a8117177c34f808b0c4e022c2ca871f0c491ff631287df8c1a24323d6c5910b2a225a34fc017016f191c280853a811710dc52c808b086e02dc2ef80170a0222946d98cc7016e10dc4528db31df119762e3865c8bbf005c270808a887b0e741fe40b781160d5415c812305b20cac04582b906aa048c16e8c3d02c6177c16c40b5802e192c1aa80b6811b0cac6df408b811a022c00b85010be20d546ea408b811a0afc15c808b016a39b45fe843d0fc102d621e89c4811b02d4045808d0fbe1eb2046c0b501161ff4046880d0bc61fdc00b869f101a140424488371b11023604580b50ffa1a7c40384890bc636241d888af10b6005c280808c900f022c05a87fd0d3e39b4440469f802e191c1aa86071d121a7c31288058c1626523fec0b50fbe200c0458e6d10d91f7e00b864706aa1404303863e816b022c05a87d3087a022a3e9c8a31cda208a3d6c89f1cda207a38fc60b1421149e1db893a89d313ac6e9408b811613a415f82b911d113a600b85f70c8613b462443239042079c45040b786d63a02045c08b086e278c19185e31365022e21b80b70115111e03a84eb082502de00b864b0a0234744c1408b94b2005c4128a1313c6121c22386471cfa22940f380b71306022c00b87530c8e3a2428084e902c6309c7be40b7984602dc2348d9089d3005c1aa8c3d09d62a7a223c8251262005c280835514b6289c25380f9036a056427d844703be079c16e88a489c7185432184e9189112a60598518886f005c1aa85011efd0c8e19189ea8673150476241b586aa0602011c4891375005e0118017146206d4011801706633dbc50042d181f212d20dac017004606d4526402385a2008c15c8331110e203c15f87ac8663008c2fe83390a0a36ac19885268673138c21b88cf05a2008c15f83390ff61f6c404860d091212a219cc41b0671138e467854105a2008c15f82b9055e20c4430860d195e21ea21bc8cf06630b4401182bf13190b4601185fd086e14146d5802305a20cc427182bf055e0b340f387de89c70cc416881b5103a10dc28280230bfa26b2198c2d100460ae40da8331113910de1688023057e0ae4467843709aa219c46a8fd70ff910de01182bf119e0b4438f4331857e138a168c437100a1414293854100460afc15785fd05a20cc42698806886f008c15c82bf0a4e10dc3e984d3182110de402852700460afc15c81b5105e10dc7894805900a149c01182bf055e3f8c3fc8330900b149c01182bf057206d442e88cb10ed1f8e2668bfc8a4f06d4293854100460afc4cb87e3100a184c767880a932f149c46785050a82008c15785fd05a1149e01182b9132d008e0118a37198a315c52b82c9004614141aa850f0a4e27dc3058dc914762f044b54cfb8a9e3b4a663cfeb097533160da80231479315e0118c57146d316e0f3855a98af008c52b8c57119d19662a8865898af2734457881298ab01d411e4be18b1a00aa52bc023016a2232497c3c509711fd66d889f68047008c4978d6718ad008e4978c5709a6133462a8be10046141452b850506aa1fb408b88f11a4e12d43fa8159090a301252bc4cd03ce0b4c71280f914ad1f7e5fe87de98b31bc43544c5798aa24bc7368db1100d10de2a084d31f62349447883b110aa10dc2ae4c5597c202d401183551e6a21e2608cbfd0fa121762698b5f10b92fae1b18f8a8ff3134c26a87f897c324bc5eecf6f13d92f0605b8d7e905f3e8c41749ad83ce268e16982cd01f2179c4d184b891d322944748824925f06d449780b5114a233c4d68159036a32f45094a57876212ea4d6c50506aa0d2c412824307d201fc724499999921f8a4cbc1b5114924be0da8a268bbf07c418c85de921307c40ff802a87eb186410f854f07ea162a41bc3b101190cc65fe87e48047233c0da833109aa008c77b8909091220dc6c485e30762216c283808d087a228a046c08d088a142420a84f692132034457888091973c4c5fe88af0fc9008e1988e0709aa008c38fcbfd1211008e26a83550046056434f8bfd11d6232c6c48d970a0e1c7a198c803066221b40f38bf9124b134c4de433193860cc40ac8cbd13790cc61aa8330919f06d400b8a4d036a209446782a3036a22940f38cc9121e37fc1b58321048639741c348cf836a20940da82a3119e0afc45288e99fae243a467c1b514b206d446782a306aa22944988a2703ce2f0471289b30762) (ReplayFast.packedGroup 6 0x40c611b8b1ea05f03442e48480a05b001c597502b85f22c7a814c74b1649338603d8ce08027004c7484c6b82962c7a19ec5c50ada0cf419fc07b00f22c6c1a08b12867b09e46358c69037e07141288b1b067a0d0419f8910a04b08d458f4d778002002c6bb502180fa114c032501988a633fe6158b268e1f10b460946df80d22ba2360ccff1621001e2b5827d0b8e115400383ef0dbe1bf42d940078b8e09f42b58455000e1c3c2d940078026001c2e3827d01a21b0414c82510ad6329c359806104262ba458c8229162e1b8e1298e8516351b062b5827d0b8e115436086e30b653c0e58e827d01a23c0c58c90192037089c58f5019963a2cbc2b585c708aa034458b803300c2361c335866d0df61bc42cc8f6f0901404622a8b28a01f2c540c58e0916252d260a08b1e96672ccc5a44ecb9d9609023fcc7f91025247e532837514d11dee48f877b020220fa804c50708892d768048b5d08662ca2804c435085e2c9a803c0cb0cce3a9a76bc4551dad1c4e05f8712a00b012c0934fc7809e180c3028fc6a003014c0934fc7873e3f1a753c42f1d4d348e30186050036348a7fec0cb0cce120265cccb908f920c600883ec8fb720c43ed81e711d93bd63208ef49ff7242416d415b81c619bc34b815a9ff313b428744e98a0213a27f6c5550bd5360e0ab8d83029d27ce4f98ea29fd7087c11f4de780ea379a6e7c31b1b9d391610f823c9bcf13941e884129ba713746e94dd787a2379c7224afd89fa13746eb4af189ba3b82577caef15d72bf4575825315e12bf612a825715f93bae2fb8eea9a1b2c5c2ab8b22960305b40db4afb843e162c2fd830e8e331c64686815e95df2bbc57d825916013fa631b8b7a9fcf37942254eb58a060f5c75a8dcc9e7f0f7479f4fe584e6035404c4fe18a9a07d46e642b5856a03ec1674a978b922a5a448cfe110d5223e31985dc8f5b1eb4447859311213f8e3018607109216444254fe1876e21627eec0cb01922ae20e3c1c1038e0b327ecc1c104293f562f382cc9fa7343c7084fd19a1e019a7e5c6d70d9d3f1e21f83e6979b0314708843117993ef60658cb08a6318e431985309f6b0c945644fb1928616444a24fa7928616544a349d78b22275a438c8710c02284a7d1c6330baa11bc2084871899a18e431986010c0a21c429d873090e303e47d184d5099a18e431d863300ea055c0a783251c12060468e88709f4718144de4def8c7218cc29d49b5807e37ba438c6050c0e1e844388101136935fe1458d7e9ce7079c7394f9d849a30e27c4c50307ae12ca5c0c1a317012be606480cd01a22be20dcc52103713e1e014802100360d544a04f7d89c212ea33bc0dd031a19da73dc5051cf5359e0218d669aa3014c2594b339efa35445994f818a0a12e27bfc3191ae13df60b88b329ed30a1410b4f618ade3b0a781c4631e053d7e0c780cf0d093d6e18f821f04712cd628184ba96672cd40b58b329aa305bc5b541bd818205c475b8d5103793d36071812c9e73038c0ae4f35895202ea78fcd6d02a93c6e142870a9df7130426b4ef9872e116c1f74ef78c1a182c4594d3d8d8e0a722afc55f041532ee0c68cbb02551b5636a86789483033c69e49cf9452273c26a8a409da7119c1d2838a9d9f15b474986b90e02165a761cd1507de00360068eb9802631aa757c39f03913aae75c8ec29a7734ec1744ea9863e0c3c189823f054e35b25d2c0c9174a0182753c45308f9082e02a820a9d3316d42c342eb865e0baa740c8870056042416c4e7d86a20b72175c201202e144c2b182db0746014c084802a85d30ba4175819902592f5e3038bd69cf72fec2594e6d86da0e1a72ac3571ca939767d38792862f0c5c62e4e55862e35c26bfc5411afe156a725c055138934e601880df02d6031c0ae8d3900c1392621780409383066c25f89c09c8f11846ac4e3188aa13046ac4e1188b60e5c1f64dff81be062c0ae4df98a3e06447864df1832604b26f7c39116c3128c1de474196c21d4c755874096c31d1c7b7874e8e831ccc3a38741067636c43a947418e9e017402c84d30ea61d0425f84bd0a3e2d826f6c1df0475132e068837c891f037424784ca9b5314146d44a4f8a0a045c5274de380b2015c07c814c9bab0cd40aa4dc9806638c463f4d7f9316077c121826c93d70f4473841d983b23a6218ec35d056e0c72407c35f101d02361ab808c93cb14144f246c58a0635fa061c0c31d5d190e1a889ea8653185c32183291ca906be36281ae99db192c6fc4717831a2702031cced18661c5c008800300c5363e03c8d8e9b7f39ec1be4dbb83fa3a8a6d9c35d1bd936ae2b090171cd5369e02983e085af138477041db8a92392a0b0c0b90b7504c61af8201065e0b5a07bc1db01ee0d8404a81fd1ea903de0ed8507002e04c439b80f68263191c2ea8e710eda111207bc1db0a0e005c4c69017078e00ac32385dd055617540838f7d184e11c40b0813101ee16fc7518549044a3ca2657c133062503de2fa85f701ed26361ed8be683b7405c3018caf06c207f41508ea30ace158c13a85fb0be6152c0278d7503b6007c4c64d9f8a92364630c821f1e51359e069809a9abf152c1e485609a7f159c2b1854b07c1086e1ee8be683e715340f9821b05820772357c5050d5e061a69cc6990cc9349e2df85d49a4b13444ac4d198afe17fa663cea30a92))) (q (q (ReplayFast.packedGroup 6 0xfe45938b23071e3924597424b8506092a2dec07b04a631a210ccb2f1a820e94593839d16460e3c594844916ba114c6358b2904c62c545958523126a11ec37586d300822c5c1198b1d0b9205fc49c40a396922c42010cb2904c6028c22b8b2d0042405457440219652028c2298b270b7a2c940108b2b041f101c615402180422c6459480a308ae2cb40d48b21034e2c441728b15034638641318523129a32ea051cb290312028c59081a5034206a45888e19165a083c59584bf025a1a5437f8b7c841f1b8c6358ae881472ca4131820f0dc62ba40518b1500422c640c48285015a1a9c10c8b11034e2cb429081bb129b0dd4819421980422c645948263014606241428d1e81472ca413185bd164a008458c80b900fa01e40518b2716260e940cf81a103462c445908b2d043212fc1fc840716551b8e594826300422c64371807900020024589819f03422c445908c791a211b8e58a8b2904c6083c0108b19031240540328b2d050a09e429080690cd21a9c1bb81ba84c7033c58a420f8ad216f45928b29041e2ba458a894d080a101c5978b231656148c37185bd164a3b4c5948021163206245938b5d072611ec37586e70da61c2c724827f04f22c5c58d8b1d039a098c127494d8b7a2c9405c83fe841f15a42de8b25031202e4107894d07f637941ce8b27164601f4674420f80422c64142820f164231dc66d494d8ad225345958bdb0002324a4a6c5bd164a06242018b23006a323c371c07d0dc516f60108b1920622c440d28b21050a2ca458a80cf0b7a2ba422a829b0ae62cc4594903116222c54067819f162601e40c48021163206945908285034e2cb467385c1017237c22ded031162216f40a18b2920622c4458a81a7165a14845958533097a25322decb2908aa40c4588819f162601e40c4802116322c5406781a516420a1433f8c9f034e2cb405c8ce70b8234b459584bd07e238bc2b485bd166140c6594845500422c640c48b15019e40c42638b2d0352068c5908b131c320a141728079192934b62048b2f1a5a2c8a818cb29162a033c22a818920822c840d08b1300f24114818867f193e0fc2818c021163209e458e8b29162a1154067806320614116010903d163141065948b1508aa033c0108b19050a40f410c5031a0622ba26f8c5690b7931de63b806897b7008458c9015165a01a43318ca70d1a2f6c59081a503422c4458984bf1c3237c2649c0211632062464780791626067c0d08c92a02b008458c8189034e06a45888e1b99362c82649c6c116411b8e7698b2688cb033458a4021963e08bc37190410d1a40540c481a50342324c5888e19164a11940968b310042386a649c189034a06840d48b111c32324c59650418cc63c5c63f902d819201a280ad01b162e31fc3648ae900660b8406480610cc61a343718cdb834a068466d8b109b1f131c1f844659b1e119458a4f178d922ba26c7c6c90dc71b8c58a4c7f9e222c72232c6c903522cb423281a1162601e40c480b915d2031c6c78c7e8dc73c443714cdb99122c4a371cb1d15d22c841ba827b018e406c58b8cdb04a21b8a788c22b163d31fe4d68c7f1649363e144827d16422c740d2822b029931fe03c8d8f191e12fc01a8b2b1b262c8a17fc70b000a31fa0e1c28708a216ca014c0cb191d00860e98b1b03962c5c01080290b02070c80a8b248053074c58d81cb162e00a40108ea7164a131c5968d5d05fe0362776c5811d4f11bc1c54d87834a04e26b9c56f1dd9343623a81bb1a030d941bb4c9180b60c0c2ff8cf701e22fec24d441f88a60e4c20f45b988de16e244ec22d205a2c72364c22f163d1a462e48ea68aff0e4c724421983320b942bf867f194a1acc00782188aff00240058690860f171c78b429996220c1459041c380f616045928b2f017a02cc05881c315d2085c5948b15163a11542e4827704a631a414c86c90de2410476b8b2a838702f401980610cc62ca40e1845508b22c942c08b3083872c5459480bd016602c434686d7006615a403d8a7903862c946c38715206a004433486a7060e029c140828316422cc42bc857f113a2c44263812b165a0b84783851706e6146c0dd489d860a04e4077889c860f32443858b110316063c5898b21060a38220e1cb15165202cc01990350ad2077c331866b0cda321c37d86f103862c642c08b31165e170c2cb8f111a1a364c59541c3838609fc10942ff9652411405e80d715d22ca458a8d73163201ec0598a791a022c94823822319220a0459082ff060e1d2a680cb1501ae2ba40c6807b165202f405980b100c6131c6678b2d0cc619b438586f105062cc46a685c11a02145a823c02901660e2a822c45308aa2c9c7698b249ae701ec0c6827f1ae6324464d82e108ae2c7c5908b2d1ed30e047834d1783222c52673c45719cd31d622c8b28912f409458b421780ae345a036c06d1ed205060a28b1e80e331d410b406d9652050402c845508a611645928b2716620e947698c2b00e218642c0806d112d3da60ab82f916322ba417080a108a229e40ab82fd05e20bd45908b2908aa2c94034874b0cc615a46438f6880e3114422a845708b22c945968b31074a0fe40388d5c9c2b33dc70a5043963e0be45885041831a050c588503f87de40f62b78b2ea07700cc81a5039806632fa81bc459166140566ae9014a06b032c0305033963a) (ReplayFast.packedGroup 6 0x2c940098b1103b201e40c98065163203c458e80ad08ca15a40508b2d098e118434286e10e1102860788b1d003e008423280a11e6903c60328b1900262c440c98079000a2c940ec80db16922ca422a8b1f135a325459682e105ca3da459040a181422cc40098b11032601e40028b2503b2114423584710d0a2c9c59686e101e502b60508b3100262c440c98079000a2c940ec8b1d08ca03c434286e1015a11ac2388b27165a03ce1cb8cca815b00840508b31003e02b2078c0a11662007c0108451015b3a3405d40a196920014592846300ca2c640098b11032601e40ec868318de028458e80f11d220bfc57440a180262c440328b19163e001459284630326076403c868318de15cc1188e93162d01965a4807900262c440c981d900ca02840568c3301b6009411182e1025502860028b25003e008422884611e6a2cb2032c005164a40445a4856900262c440c98079000a2c940ec8b1f045e195c574400580262c440ec8a79014215a41088005163216045988b2f00ca2c4c03c819316921a0c37e8f11163a17142d9406581e603d42bc400580262c4436c8013162200141728b2105c2008458f8065163a0e041b84065846e2ba410880a10ad207642328d7700c908de002801316221a5434980a10422004c5888b15031a2ca4131856914f22c7c11b8235163a2c5c5978e17067a01e45988b130afa15dc625469596420b94349c6c9163108461088ae908a2007c01080bb00e6086459484571659084602f8451000a0b840098b111652115c596821116320b943498b21163e3da406c4693803e117e01080ba8143009c050838a860b07645f98b1b00f6323a050c0131622076406d845108da119c5968b271652066c03e826319322ca41318013162211442368b2d033607642338b2700fa1c2c3318027097e0ff45958403080e2c8c6588ae8800b00142368b2d00262c44228819b1652098c06d81d908ce2c9c03e8c94800b009c1fc869d186619a434a8ae9000a2c640508b1d08ca01a2108c4590609028622f8c750609001634a8ae90d3a30cc334869318de07641088005163a028422f46958d3a1a543788405080e2c545948b231656148c49c894d163a117c3719036800b076400280608423362c002c00504211a760098b110d3a1b660c68b148d3b004c58880db0255160e6bb86e488bf004c58881d901b6007c01080bb042e02f45748b15031a04ac64a8c33000219a4030437b9e222c62182c3051661057e172821081e311942b98e17112d004e00980f1164e009c21540f181e22cc422f801f0042004c05d80bd01da2c4c0ec80db02be2df2078c01301e203bc0138a790b7e15a46c08b2518f2007c0108013017602f41bd8b1901da2c4c0ec845b0db23b0a0afc07902bd15ee17a8b1e80272d24009415f832e02b434e815e802715ec5908013163e0bd4807401388a20dec58c80ed162601e40ec80ad0d0619fc34e8c6f193e160c5988bdb08ce2c942b9801308a20fba5edc0ed162601e40ec845106f62c64056869d0b062cc433f8c9f01b62c9c0af8b2d08da2c942b98cf28b07036c635457b81da2c4c06d858317b61a742bd8c6b88e211ac6358b2c8af7160c5a480ed16260d8c1bd8b1901e203bc0128a7918ee15a46c08b250af606540ec802719c2116c63cc42b164d31de2df858298d7057c5934bdb8b062d240768b13032a01e407880ef03b229e40568b2908aa114c5928b271b023b4a38cc4571651160e5a485828af715ec58d45838b062cc2384ceb907e5160e1bd8b190b0615b4597458381da2c4c0ca836306f62c6407781d9004a15ec58d8c7519c115ee74a824e86f740ac07880ef004a29e4111837b164a15e62bd85830bfd0dee53c80f101de00941118579166203b458981d907d61c243648ae916921c640cb8b2d08d22c9c594837b1e052d261318b288e3329e42bc86c915d22cc4231856900f2195a384ca7901e203bc01282230af22cc43848ae9113a2ca2384c01f004202ec05e8a7901e203bc01282230af22cc4231856901da2c4c03c81d90cae1b660c58b1486f72c9411182250ad20dec58b903915d10c160138eec83b31c240ec8b3104fa31fa097c305025d076638480db004a1c64237847108d62c945968b270db2088c17081d91622131c6458305986a38420ecc0250e121b641118a7901da03c41858305164207645a446d98e3211bc592846b164e0e5c2388b2d0e1202ac06d80270032007c53c856907de1b6434c8eb102be15e407a8b128e33007c3848027003229e475887190b7e15e62bc8d188e33009c38480db004203c407a8b1108562c4c59385bf0ad21604592871916fb14645964709803e00940108b19050e09e413f8b31163a2c6c384824f054a16ea384cb19050e2cc42358b2708de2c941cb8471165a09fc58d8285164202ac06d83411626057c34d8c9f207d1ae60c88ce6838715b414382130d721c240e14b5d990e198c6674b4985022c6a4a6c6e11646098c2418b2508aa3b5c1c88d590b82171c1f784bd166215a46a68b2c8907148c1318b2f0b921c3c241493984c62c9c5ae845308f51b8e2378021042d0fee13c8b15019a11bc0c684070dc615a41fd8de51a920e3c1ce8b27165a2c8c7158e230d9e010459746e384f203340e082130d6231bc35586e3165a115c743807d19fd1b8e2378c2b1dfa)) (q (ReplayFast.packedGroup 6 0xd740fc8f7e81430814004405b80b63f0a006c00d167e2cdc1298b3c80e7142c508406d87962cd2032c68b020900b62688d60803f0334051400d801a2ea412b8b8a801b096412a8b888017033c6b7400786ae0c5a002c00516323c44039800a800b2c7c002827f16360a145908007165209e458e801f162201cc5748b150156029c05e800d162e00cc66786690cda1a9c378802d1ed20d045968b130a421c6c6718d0d1d1d00b60028b2f00e62ba400380bd001a2c5c6678663190e0a1459080ab016629e417082f705da3f646b9856920510036002827904622c72002c073000a002e06c8006800b003400280a9003e2c4400380bd00e62ba4594845700162cb458c8b1f1ed2386a006c0050152007c5888007017a01cc57482e1001a1adc58c400d9652002e8088b2500e62ba422b8459165a2cc42c080f080130ae473e4005800a0cfc00f8b11000e2c540c680bd00e6335c5744005803e2c4400380bd00e62ba45908199001a31fc00380bd00e62ba400f8b11164206640068009003e2c44590819900e62ba400380bd00161c2c3318065164601b40168033162e072c00380af00e62ba400282230ad200ac4e2839d164e3274592406d803e2c44590819900e62ba400380bd0016323a032c07315d200d4036400b9642007c58880010016019458b806d0cc6321c0af901b163101b600380bd00e60184574406596422c540398ae9003e2c440cc8007017a0dd466786630d960da2004cb2100ca2c64036800900020b8400f8b110332001c05e807318f62ba2036c01f1622066400380bd00e62ba43858663165201b47de8b2280db007c588819900e62ba400380bd015e001453c8b1f05de0bec0368c67162d01b60e58e1480cb007c5888b210332001c05e807319362ba2010c5210a19007e00280210272007c2bd8b20803f007c5928005004204e403682e100ca2c6481e8007017a01cc5748285162a063c2c14065800a00848158138803f05040028021027201b41708007017a02cc0398ae914f2007c58e8b1502ae08ac17a82fd05e22c64590874b050a063c2b48582803f01cc003828b01b1001e0328b25000e007c2368d171659007e0328b2500ba117a003c0a100ca2c9402e801f000e2c6413c84650042029433f807d164e119c05d40a580e62ba4056801e81432ca438c8b2d003e001c58c827908ca01cc57480a501422c840328b2500ba11646ae8b30814b0014010806d02710196594801f000e2c6413c807315d2119422a903d0535001e594805b003e0a2c0398ae900422cbc05d806503b22c940038b3103a611c42358223165a2c9c17080f52086131c0978e1100061b84336903480cb01cc5748b2f003e11940028021014a2c942c0846d08ce2cc45968b27043e087409c806501e502962b4801f08ca001c598846b014901960cd8b10803f2c74597837b003e00842b6856f1662230c592401f80e62ba400f805900b601745888b4916322c94032814b0e4e0b945908b1f04622c5c0e0803300c2198c36b8c87042602ac7b48d8f1659052e00f807315d2016c58c8b4905c2052c58b8231163d01960398ae9003e017402d8b1900b22d24775806505c218641898231162e052e5ae8fd880cb2c7c00f814b00ba01cc5748b2500b22c447b48b2d08c201946c7414b80e62ba402d8b1900b22d2459082850141007e1bd814b1662008405d828700e62ba42288b4905362c94236846716522cb459385c32042070c0cb819d038a2c4c00f8b208297008459480bb04c611bc2358b25014b2c9c67a86e10cda01cc36f40a384fa19fa039d03316521a4c051827908ca2cbc58a818d00e62c9422a8f6080e7052c58a818d04f22cbc2e48465014a01cc595840720321a0c363829d16422c7c19e823516620fec58b4073814a2c540c68279165e1724232805719ce2cb410c8073041a11642298b31164e35742418b211a7a1bba106c2791829029613c8b2f00fa02940058b27074a119c81786eb0d6634bc109414ba04a2c542918b2b041a0a2c0a58238842f11ac10b421188aa34aa0e9cb3108d62c9c2388b2d072e01f41318451041a072c0e98b17163609dc68b85bd0d0619fc2e486bf193e38341f683ef0b3e13142ba41d9963a1724232846f08ce2cc459381d90396074c58b86bb163507662338b2708da2cb42378b3108ca001411180f501e63c5a07ac19b033a0a62079c07d04fa11441838c8f1c4600b41ce8c2e81e33c442368b1d07160e745918035074a2c9c80385c9165d02b623286b481432c440cc86c080cb1b743708c330cda3b04001806680270644715400d99362c62002c005164a40445a4801316221b640568b19001a2c840028b25207a02b458c806516260764670801f86822c6a006c005164a004c58880ad16320b940068b31014240f40ec80ad0dca2c62006c0ad1632001459281d90ae61b940068b2d003e008403e8b2708d23cd2056c00d165a007c01080ad166211c479a40ad965202b45748005164a3c4478140ad800a2274592400d9692001459280db00262c44006819b098e07643a48ca4801b003458c80131622066c0028b25098e07641708f11163a2c7c232822f044e2ba458b803300c219b41828c8f0dc215a474e400d96920032050c02700fa33bc593400d80262c440cd8005164a131c0ec903d1a2a00341f94065800a) (ReplayFast.packedGroup 6 0x1d40ab81550226041c09a8b2b198a0fdc05d84a90a650cc61988a30982b087c60a476386d60c7c3b14c2589a627f260ac6190b0e30546624c23998a35f46c84c1587ee16ea603c13501752fee0ff80a897cb0ec423a8e0497c70cd45eb47478e8e250a5f0c64709fe14ea5eec73117f92f6e1b080950a0e060a5ebc64b07192e161438b848f0734944a5428792e60a1c4c047818f061e025d8cf8f0c492ea64258fd70fe12e9e4238f6f10892e2e4b18f6f12a1072e27081ca97130ec407c8f2e970b3bdc3114b7f83623ab42e4837c96fb04746e74b5d819632fa5a4c3b1147114a62858528967f3dbc4aa473f8e7e258a59ec21d1d3509ce1b0827281e317e40784b3b834206024b0c9611db238ea598c2a701751e0e3c584d10f0512e606a809c80af015c25c4b2f80ae309240cc057103115ce02b85728d67015c359468380ae1a0a35bc0570d6d2cb602b8fee8397015c0e5423780ae08da057c057015d2cae02b8cfa8387015c0e14b2980ae3852593c0571c9523a602b88e8964b015c6da4b2380ae39ea4a0c05712810bae02b82ea9643015c74040d980ae03622c6c0570b19271602b89c4905f015c417488780ae221a433c05710cd242602b8908963f015c7584b1d80ae371258dc0571cd50a9602b82a49633015c6ae4b1780ae309a05dc057017500ae02b802a962b015c5fd4b1385720cbc6d949779c8203e46fe49539ede254a3f7c7ef1ede1fb2499cf6f126525c60808c5e929f3c8c4b0475383ce0bb2139c09504e517366bf85cc8e9f36e4311474789a2253a3a0c4cd1b11149e4a4852712e11cfe4bb870d126d11361268507012a1cfc1d083ab08991cfe02b83550b1a00ac1a08c488e730f1417e438b8c320e2a39bc39107791cce19683570e53192c1c447238c960d6c1c6471d95ee2c2c2908b088e2311541f640578e220c9439b80570e461ca438e873f0c1a36b45d3471d89ca2e9a02cc361012a09d202bc711065e1d1c39187410e220cec02c805709d6053c07c8f5d1c821c72391c7530e451ca619d87108e471c8c3a7871106763dbc39447118e661c44589874f162a3dbc39c4b158e6e016402b84e502a92c4e39b875389d62e9a388c7110ea51cce6f187328e8b06440db47338e221cdc39984cd1b7a1d142758df70e9d2c46091835f1f0217f416c47118e6e1c443a04b0189fa374a0d5c05303552ba64c0859512e529e61968c4c9473141425d4a0f8c6617524d6cd7b1b0925362788731179d24e65c2852317c924be75183e491970e7420280b307f122be603819c80271484009446388c60fc20d7c459035d22761a98344912f01ec03b807d167520de26e882189fa12ea25ccbfb0971206634184b6900b11642e384808feb3b9c80085648f7b2ffc51c8a0f099e277a3dbc0611aca00c4002442588d61092348c0d10d21004e22980cf002634a23cec50b12b1147e28f8b7f0a3a2e0a28fc51f17051e2643c84d110d91c9e5f185c517611c665298a5b0b1e2932384c8191042163c40a46fd986a0e12377c07b04ee19fa371cd59006a3f4236fc64709fe177422580d50dbd1ade35b8e131cd51b862fb85fb0b0d1b7e2258ceb08891b6623584228dab13746e046cb85863482364c4e500d909be1b18c5282ef03e4137807f02ed1b063db84d50f391ade35b85608d7f009c00e81268d77370c31146b79b6a081c2b346b383de07ec015469d987e400234acf9b109d0a06142828117191a4e3c487bc81df03bc6c346858c26243a341c10b023600aa2adc18b0ab5195e0c58d388c6300d4106415f850a057a2e8c0cf1dad107e217841e87e713f41f941978bde065a2e7c4551ab116e62c085b88abf140c49741d183a2157a2dec4eb1bdd16d625e8e468b6705ac6ff459f864239b20d7c0cd035d16361aa8c228b070b0c457457d89c233b22bdc2c10b190e9e1ce83a7097115de615844a8aeb3b2c11f457380a230b22adc0c116010e160c98f4c86ff0dfc1c2863e8a1b16d41fb8fce832f17cc2fd819689bf0f3422244c589a23102241c59112e911962098d330821117e2778ef487fb11b462743fb844207721f9c4df09690f567418d5709690eb61e084b2870313846d4437b985611121bac5491b990da6276833b0c610d76301863e867f331c73840f58c0a03d219eca5314b616ac52c431b80ee02fc66f4317924204043be430781020982182c35304e90bfe1e6856085fb140c25942fb83420dc217bc4750ba10bd622a847c85e300ec1de86d501090bb67ea855a85bb260c14dcea512d50a662828355030d0a1e2ca898284c70a9c1c6406388aa018a11cc18d036d08de2fd82c30582173a117c3cd0acd017602e88ca843335f41fc420d9bf232a46664205948231cc69b41d988ba38720e9c183009606020e5c32f09fa047425a85fd092e12647fd41c3856e2f5c5f0419d81ce059a0a5c04b013105060a0814b09ce284a0a5c1410a06052c27389b2832f35f41fe414b8296050427e819709ce393c513419789ce28f20a5ced502833e642818141029620146d6414b883213f42818bdd106d050627e84cd0fea13944af8bf112b104be1d68428823f191c60440f58c8e37aa050c11f014103ce0fd8f5481e3125c6c840d99b56405c6da8e6b17cd02be1ae888705b902b62a483d481530adc18d811905b502961b081808147))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe40ef884c92333ee475147659e5a33243b248cf808e233a484c10120263d1a426c84d1e1d21be25284ab090e0404416484d876236da413c7831033011c5d8441b92e625f420d87f28fd72ff447d47578fae3f5c3f58f4f0ead1f5e4138765116e22c47fa87d68edb05241c4472584820bcc11d4499909a164c42541118ace126425940478eda011c6f381110b261db402387250792367c4bc4725808e04442c9872482231db40238de70221126624b8499046d1e0603a84e50825044608889808edb20643b685930f02276240cc76d0b261e047cb8da114111e0608880471ee6186410f8cb31d3d179628085e48edb04444f081111eba28422f2c64b188914362068ed30e964024685844888173a8c11bd017040600aa09bcb15062504ce4d4840a8223011c099811102fe08dc43a82ab01b21864751850d043e08c409b80ba86271a0c16b4111808e04cc0888d5f0436405c58a8d9f1f2e1a0c6d68ee0822304cc3238b7b0221054e2f98c3316490446023813301ee054c3b6881903be044418985e510a23cb44a545e58c3a1e02189c04702a6179209bc13706252066023813301ee054c3b6811101ee191c69380b90ace34fc024869d187e17942668d82881f04d40a643c78c8e075a0a9c6191ce2152410f833f078e3ca2099c153008e0364099832500ea103c0aa84cd0bc9103e0a9804701b2006480b82370c0639c430c821f1d3e100c207479f87a23e323becea70ba9144e68280d517650c866c48c4110de3d2c3cf430d86420db409a830c85ab24944e64111a02e0c6415b82010a26158c16d854b0222369a0a9c047202e0c9416a8d5f04361a0c015813302a213340a985e485ab187416a46df92c61e1c4a28f63109502a610480a88d27357c2b085f90a9a206218bc3c70ac10bbe2b383c716390b560a987310bc908a66af83d71d6615842a6868282a7187402380f71ce23a8c34980550a9218640a98d5f1e52088418b415380aa152430c86031c1e0f846e884f1073a3a7c1148c4705aa324417781528d27011c7388549078e36420e8cdc70efa1b7a023c9090d26011c0e8887512e524260e880470d26164443a897891d3399c6b3841290eb191c2758c4f1b8234cc23785d48edb371c3b686de85a318247d985eb059e133424282d08f4b3b4c813477d8b5239fa3b1c99f147d1a567ae87a48d271a5451886950d2618246308a008dc30f0441746958b221a4e0238a091ede28d22f2cf970c49167e2728c4e8ae717944b243a78f82205c04089a4862f181458a88e8861f0f4c209804509750c1e1b780ba824b0c3c6b68312822304940884299873a28720a0c50301e212d425983c50d0503c62818497162a1a0c1ec84ba80df15442fc854f0d0612d2035cd510969011e02382990281011e0e880470532245403781d1008e01ac14c84cd0f060c9410f8619186603c2037c29903a2011c0358647043e1864192869506c61a4c18b84e1028601bc18986e11632252c6de81011cea1e3214cc1d1008e01ac19284eb0d2a01d46278feb07ee0aac78f4047863e0aa47f58f5b008e087c30c8c330b3e01bc3b141418ae62142035c06b122a07441928299043e01d47f5823d05160a840ef8017124224a43be87e9060e246436284151f5101ae0e8861d10ea0b7443a869506c60c9430e8619043e1a4c18b84f1028e050c03583131dd6219c0a083a690eb1a541b1832500ea0c5a420c8791ede223214cc21f0c3207441928c330d2a0a641b682a91fd601bc035876381762cac74c42998532187424e84f10e62074434a869312291a56192821f0c3232dc57d830d0dc211bc09a80bb165a01bc7f54573864a087c30c8c330ae51a4e1928ac5043e18646198363062e01ac5958d91198a0afc6be42998532074218bcc631fd50a6624e83f5043e1864192807518663fac11e82a10556242414c8363002e3b9c18b84cd02ad0c5e145831718c6210218bc377093a0c5c6de4299864a087c30c8afb061a0fdc6034287835202ea0e8cc490b2a07442c88a5083a30a640e88c490c3a0a1c192821f0c3230cc61a86950ae7181c15b8bfb1656308a14cc2991896074214cc1d11892165414c8c3512a90a6614c8c490b2a074410f8619064a30cc61a8f7b128e1384078c0f105ae37a408d8b2b1b220e7466242998ec60744624859505321e9c61389548533074414c8c27185a3d747d3429983a231242ca8c350d25074662485910b2a07445028f6f1465074657482990c32087c1fa832500ea30cc7f5823d12121acc0e882ad016221d430284e51b063704256857290eb31242ca887513ea22247bd89ca83a30fd430c8325043e30cc03a823d0d66242460a85fb03a23aa41fb840c90eb31242ca8a1713723d8c43a4a179892165430e87bd1b611f4e4448f6f10e91f362458a16853331242ca87cd043e0c9403a823d1fd61d8c76f87d3022e0a623e9cc490c32087c1fa861d0b2a1ef41928c3300ea08f435989090fa5103e03a8325186608f4594802b1afa103a088c111005531265258593148631241988c4b8c3a0a1e1438619043e0c7c61983f5182a13ac03a85f90bde08f42b981569893187462482868387186410f83251866181c5fd81c298930cc461ac3f5043e1864192807518663fac11e86b3055a12a429c4c33858632ba616c0f10701309e192821f09d6) (q (ReplayFast.packedGroup 6 0x21d400a4009802a00246f3801500120bec01685e7064200540048499008e1cac1758591074e291c40b892d14621f0444a854503620ac41be81751992287c12984f51dfd0bae01685e7064200540048499148626ac3e282eb1135179e02388ff0b2224122a3ce8d1fed126628183cb0f4a1b12004c02d002a011c1ae86c105d2125406c901700120b5426a8f4f111900261638008892b0fa42c884839f0a27521f4c9d909aa28d2004c3510402244407380088773221443243b391de13544694321805a00540238075066a0c821aec047005a21ea190c2a90ae907463578a38816f048c1af8b1105b20f4c1e08886805b00b40e880b710310ba647b84d511b5074600b802d83a200b4023832f05d10bee1978075023a13940ab42e985720d4461882e905f630f2174c2b906a230c461d834483a30234016c047002a00b44f581d1107a0a4630682478f1218920e8c02d1d46077c02381d119921de20e8c015005a3a8c0ef89eb1992077c0238f2d11b500b600a802d03a22c0442041d183a2091c3e08fd70eb50746123802d03a20a4415885690b82005419085970e0a1c0c167868d01f603fc1668b0105d2078440b42e985620b343068a31148e1d444d28a1f1ede194c20c82e90a8e3b3c2d043219fae1fdc175cfd7056218345fe82cf099a03e407d80ff059a078c2aa85eb090a3b846ef87e91026207c4068f6f18a610642488d3b06ca3aac6cc4291802a0aa412382b105d60b32123c04711fe011c3f28047002a00b40f382d3059a03e42f3855d076220dc47b8f6f11cd086e4768f6f11bd00b6016886d005a011c10d87690f2a3f5c3ac421b805a275401681d10ad20054023821b048e3f5c4014247856a1f6446088a711aa1c840f3808107d209845fc828d052238941218247051613341dc83b311d23364755807515da2bcc1138aee843700b400a82a905d6332410d42eb83be0b7619a8e62805b0b740e88047005a0bac5fe84d110e50bae17581d105ba227c771885a85d70b743c488950aae36da016c829106600b441642dd85ba074402382eb19920b743ad81e70f810bae3b3876f0ee63efc3aa42dd9e9e04040238f4b09a23fc446f41d1802a074428183cb0d8a113c33089a9081907460e8821b17fa13345f082d48437011c46d41d183a20ec416e8db7099a134426a8be10f41074610d81d085bb07447a7821b0762131443c421b802a086c33087e30825074602381d105ba1d743b7877311161d5216ec1d1008e0b741d882eb113e389441942eb808e3d2c26684d109aa2f8446e42dd802a011c10d8661082613347a58db11059074602381d10fba1f443aa85571f59074602381d10eba079c3b741d1808e07442ab88fe83a33eb444f88330a8207443ed84d510dd086e22489a91e0904ce1e581330d89005600a821b09290b46312860b0c1a238210dc2010ac617ec175408b86c2243200ac2dd002a126404580470c3a2e1410d81fd0ace0f5c1d88f210bf222d41688593167e0d744b342d192ea24dc50184fd0e7e10644ae421b8116005410d82dd0932141445a80470c3a0c845c2421b8116086c27e82dd002a126445a861f0b26127c4bd421b85ba005445a8b8b0b26249200ac01501160b7442585911092086c80b8b151abe0c4c5d3801581160b7400a850501ee120c34982b112f215141684693808e22dc2c888b8893f0ac472f84851405005604582dd002a127c24ac2dd0d2625e2241c2dd090625ba00ac6df0116005427e87570643280c2fc8956802b00544a98964802b0c843ab82b101161b7c6af861f093a2ff41678e5f099a03e40708485199212dc0ef803d08520ec473385630a9a093c44b87650fde078400a89bf1dfd005620c841712b600547b784948ecb24cc49a475781161b7c6af821b202e2c541898047104d0c8619086df8c3e1a4e2c889728c3f022c16e804712ea1fc43c3861f0dbe24dc3ab84cd12ba1a4c20c83b11f751d5e16e804717fa22e236fc04705ba0c8430f449f893e144e1508fe91e4e07f42898274893f0f5c793435d89fa280a190c2290117022c190859313010c8616e89788117022c16e832108360d744a2859101ee250a20dc8230542223a1aec0f705ba011c30e872b06ba164445b894f17f90d766ec89628643022c023861d064222c45bd864717b90c860458faf01160b7430e86df0b22258479383b10e620c82045c2dd093e005c0458fe310461262045c08b05ba0d7445984d112a2164c4aa435d893e005c280835505ba191c1ae8fb1093e005c28083550c8e0d7420d808a8c3f22e45d4896c893f022c3b2808b0c3e011c4a5849f0fae1d5c7a7878481170b740458fb31095022e16e808b17fa22d2045c845002e0d54280808b0c8e0d744b9484585ba011c7d988b9128a3d3c3c3484397fa24023b2c84309a2211224fc76503be159c2b183b10a7a1eec24f82cb0bd522d602388b90b2622ea459c9450b26251a16ec8cf1b760b72413c8b51ede22ca16ec047104e233c45f860d0c3a2e141a980f505ba1892492c96717fa134c4aa48cf919e3a8c1008827119e3a8c0ef89f5124a272a4fac047117d272e6648ba6919f233c41381cb12e6011c4fa88be919f209c46789cb12e631444fac7f31fae21424e5c04717dd26e67b788e2933f011c3fe4929948a287a492ce7107ba357c80b8136909b) (ReplayFast.packedGroup 6 0x36cc1568574805b03fc00481db008e00b47ae89d70931086e00a81e18402078419782db021203620f7c01509d6011c399832d00ea07420f2c9b911e507862fd82bb057a2c6c28a41dd84d238020edc9fd0b2228120e8c15505fe361a07fc06d01fe0054275801500ea0cbc023835105722c4c6188c3d1c1205520d2c32f0e6619440d28dd481ff01b40ed83a6815b00245ff835c80db005401e80ad00da375c023844707620a4441584c5105902b603680ad0b2a2252056c06d0012228a037c4eb0bbd01b603780ad0b2a164c036803d002a13f400480470c3a375c36a8ee50f7223e41d883cb1c82280c4d0848514361d8c3248c0480df00f400a806d09ba02b42ca8dd709fa0c3c023859f07ee23fc00a84dd09fa01bc0048a030bea2c5410e85bb0b0d02b607f803d00da002400a8dd7015a195a07fc06d002a00f46eb800909ba13f418786d507820ec4023859f013a02b61588047001200546eb87df09fa280c2428cc90bd61554525409d89ba13f403787df0c0a241c47d85411c4a077c0f387e1013a0b3c15780ad062615e4070c24d03b902b60f78b14813b03e41658e6515e101b6036809d0b2627642c9803d002a111c34a809f87623eb204ec04700121f7c036809d013e3d3c3e387c305621af4312409f8012278204ec015007a111c1d880470012235c7d6877480db02b4266809d03a236ec00a8f7900da027c01e804701c2246435740e1802a111c1d88c4f00ea3de46dd85691f5a246400480470e42235446087d901023eec70284170b86172423b826104ba0ad40f281e1048a3aac66c8aed0b722bd2056c015007a011c22383b1015a2ff419040ad83a2011c2b48692813b07446dd80151ef2154c2b4803d0012011c2cb8705088e0ec404e87991eba1e9a04ec2b51f5a235c4ed873d13121ffc7208cc91f7603fc0f084170ca501b610180ac807b005401e8de700da00f40708595002a220c3c088730796134c42b8e590a1621f2036c03d002a379c0238015007a03842ca806d01c2165404e87a3013a1334023801501c2165410d88ed133628ac7208a151b8210644f783b1091610e40b784fa8437027426684d301c2165400a8dc113f6263c1d882138e1a10644f3409d808e005401e80e10b2a3d442418213053e0a9c04e8bfd11da1f74462808108ea13945a342138b2a002400a804717fa23b4462847509ca167c03a83350e4e16e411f403d81c2164c023803d042620d430683b90c49084e070803d0b2a0054023821b1ef2084a10dc03d074e1b1401e80e1002a0eb42a342139e86218a01ec0e10b2a164c00a861d007a084c10d860d0c4a13344e783cd1b81084e01e80151ef2125201ec0e10b26011c24a803d042618341588625136e135479887b28427234c3b883b30bc100f624a80e10b2600546dd821b05622ff426688e9075a12444e487930e76261c3fd8081199239040ef803d03c203ec78783b100ea3eec70284170b9211dc32d825d19b231bc1228af315d6084c1158aec89233cc472e43ad9b76134c26a84cd0ff21e444c28be51b810c863b48c410ed5086e07084950b26179a0bac17517f9038600a80e1075a0f4410d80090642005210dc491002a03841d683d10a1a086a248c0e1075a00541e88f0f03be002402384f517f10c865fa8dc081c300243e980e10012195c1908bfc81c3005427480e107961242286c4cd1b8112463c0801481c3143436f800917fa0ac43068e41199207a40f185550bd61cac07082b10c1a15a400484908e57134c3e64491941626443a189e9083212446cc8c6d1a760a0c75546df8012011c4798009008e26e2286c009008e143210dc04700123ecc421406d80da086a27ac3d11ffe13d2362c0471e251abe3b484d10ed51a4e5fe85e11b6223322a3d01d10c10eb60048047075a151c41c43ad8012011c1d68bff17f9195e02388fb0b22240230fc13317f9179e02388db0ef204042f08f7509aa23722f0c86f020224241d88f7503be3c3c470454790d238dc44443ad91e60eb446b406d97fa1334036450d893e1faa036d01f00d90d661ac829f17c513d647984d311c51256004817509d216540238bfd092913a6004817506b90c861908591093d120e2ca80470905127e6128a2c8933274426889fc892b23b446888331ec61dba241c6250c1a23b44548b7f0edd0eb67b18774874f0024023817506ba16544e3435d8012267a190ca0509a628ca17fc15701ca05520fdc5f50cb22c520f7c24d16790746004881903a227842ca89d483a3011c268878911ce3d3c3d5417597fe1654241400983f605d40048015008e0a847f485dd03a218d40f741fb80120a842ec85dd0c6a00540ba82ff03df07ec0f78b1505d7139417584b485ff1efc2c0859e85d713941d6868285ab059401541d18f7e2fcc1364175801220647d7813385aa13546e5412396de2ed45828bb716ea2d54279865681e70d8404780f2812336ec7a28512805b18942f0860d0c121cd44638e5111f1002600a80090246024401680470a8e036400c8107013621ec2668f1901da05f2048c0150012048c301802d079a0bfc04885fb0be601d42864123802a00b42a385e700120bac282835d099a04cc09181750b22291c24f889482eb05d440d412386be048c0e842eb801200b400a835d09d212520baca431fae226a004c02d0012))) (q (q (ReplayFast.packedGroup 6 0x1741a8835d05520d7c26983351cc61fb472181e7117e0d5c134435f9ce6204a1aec2a903e20b7442843518c4e011c2ca90030ff907ee19a829f1cc5017602e8e5506360d442be81fa86a301741ac8e550afa011c1a887890c4d0bee17d862286af0aa47ad405d878e0c6c02e81a5866a192c03a84eb03490d4673981d5100604043ad434b83ce020459b424587ae091200ac55100290b062a882c085b70cec16d4333892e1ce2197c0cf0d7100561628014865b142428f410d899a2d22057c027021a02ba0fdc7c1112a011c4ea81e103f50cae1db894a864309f432e431b9d460024404414f8d3a053a087c5f9021e3e0218cc0751c890b0616083fa81171414417802b095e022a0d2c1a5059618f429a41fb820207ea18bcfab108d0c560048626862716fc152c2a50bb1046604088008213042408c802a83bb01340ee430f861e23943078902861f18443098a0686031ed43cd84cf0f510bfe65085dc8547006c04b41f1854607c2174c80708c907c615c8351065e190c61881f11b660ba2155c9ff13a637dc517415b8556056a17eca0d09a2277217dc60b0c1227e20adce8d02b50ba6488819d049e0ba212ec08104b90ba61a281a106950b7e495829310290b6e273831485b308cc2ee42d1962a0b5a165c8770ca108062a782010b090af62c785cc857712ac25084a4856f00cc5ae42b59702145a148cfe504d909a66fa897884c3002438c4115844608f2039c11500e5074605d83f70821071619e8be8822b04540e2858f12510716510850b1411045651a858f146101b651e8a270a16284a003c1d1038a0cac0e8806d000e1c8c119880e800f01b41348115065607441ab800705be0b6411982bd070e361c0a841d180da098432281d084c3098403682690c960742134ca7909e1098603681151f9109264bf893b08ea25a20e8c11503a101b653c806c848b2c5417e42018bea0eba014c029191e02fc5a041ff83fe15b42b78bc483ff2e542b58ba083f3032c034408d84ce0d2a036c08d00d90746196835704920e220e2c32d06ae308472b81470bee37ca036c06d12f906960e8838880db0714036832d18620cb4004861d06ae08cc5eb894c80db0714196835703f235c40ff81a5099a01b20ffc32d06ae35c4004861d0e623e420fcc201038a077c196800903f22f3c71f874683f307e40f881ff038a0024196861d06ae13c43258bd70e6632841248c3b021209141ef826909fe14dc3408bac848b0d5c196861d09e2091402e8357065a18742788733099a0db413084491642108405d4269964e0e7c0fb83e484c7257c3ce896a84c3252c4b9893d0bc6257a124c2d901c20532002c031005e0012123cedd1301091632582628437098c04b421397962f1c2ce8baa80e701cc51d41c593060cb46108ef1038901ce0398a24838b16dc322832d06ae0ccc15c8c31028e04fc3b6838d1db63284112834113023b745ea8b6917422ebc5bb8b0f168a06340e2827f063600bc6bc845107fe2f1202bceb507ae140c5e0844f009a015c7f08097016610ac62141fb9cee18820f7c3b10875079675a83d71fc2081c02b41db8926076a0f0c9d509a228020edcd9d18da36641418248839736ec28940f19fc203c47c4402d8c1600b20e1cc290d85043e090810f164906e671689c5103901b6036887a8303093474d417587ae159a0adc6470bb50446068880481ff182c342402188ae0082056c0cf0159028e06780a280c7031c03140ef8a960c5a070c30101dd036624b855e816f06540ad400b8322002a010c191004102b622a8d5a814706440dc409d99ee014c1f3406d80da028c01e406d807a0c646188351063231740f882b71c0e070c457891080bb18745c2403d80123e3c311402d8012188a00ac21d01c1002602380090b2600b404e801511a63d744704015802a01b401e809d01fe011c02e810701b101b604e80090b2600b4023806d07660b42036c047013a00b401e80ad05d201b2056c01503c200f204ec03d1bce0052036c0470c4a36c478a884d119900f60168009008e165447f402d8c1a189401e8015015a01b47c683d3149e2c542fc85f5076200b4478809d0012164c2ca8111145208742c385a9016d044626989fb0426263a05bc8831456266c50a8cc91816077c1218e9a815b314401e409d807a005402384dd09fa072c0ed806c807b00b4004859513aa2ff4016800909a21654500402d805a00544f5803c805b00b430f403d802a00b410d803d013a0f4428287e3022102760048593005a0fa45fe402d802a086c0368dd7008e017407c860d1c82091a004c009008e00b40f280b7015a0274306802d001200540c08a4f090a1f4c1588bfd093e17ac2aa82cc816f02b404e802d0012005419780b702e902b600a809d0f3e060204ec02d002a01b417d80ac805b002402381ef005a235c7ae88e2805b011c004802d002a01b40f782450cae20e408b883705ae0ec41e983c1013a07ea122c02d00da011c00481ef002a238c02382451eba235a122c11715f907be00a84eb008e00b403685010302076e08b8f1907aa069c2994181801227840048bfd09a2284202ec0750a0213ac78c81571c1224fc31b853a805b00542758047005a0454280835f03023824734402d843607bc00a84eb0012011c0e58075065e03fc0168dc1189e11941e7805d0166) (ReplayFast.packedGroup 6 0x2dcc056843103922e5a146cd650cd21b4414684d7172e12b628e83c183922e72175c2dd189e0b746e08117173e0b745cc8001079612b425883c11a0a101459c8aff018a359433686f105d63b4c7538b97174210c40ec42eb95fe359433486d105d62e6c24e8aa70af60b2c5ce851d007a136a272c52316e50b7627284f5085a0b7227acb99095e2e4c24e814715fe00d47de86650d561cdc1de8b95072613a66158b9685e3051c57f42dd895e2e4c5cc849d05e22e540a38c2b15fe2e5c01a8fbd085e0e4c16e42f1895e2e4c5cc849d00020e4408b814702962bfc59c80351f7a10d416ecb650cc90a367e98d6483bb077411e4217818a32e404240d3886a19cc16e40a3886a0bc2044cba1042e2e5a000c00101a500e60c8845719a61bba000c4a9173a2dcc5cc852108ae02f403b800108f61ba437386ed0ce21a9c27480a3010a00e4017800b170e2bfc1198b8f051a0222274c4e916a62dcc058819c89d32e642548b9d16e6148422b80bd006e05c42748b9309ea217c04244f5973202cc216843108462e5a274c43510be28da273c18f031a2e440708b6289ab334457f44d188a62e5a000c001173210b42188435172e3abc5c944b9898212de09d8b6289333abc5cb422d896e2e62069c0d31671076622c8498800300045cc80d7973a14845b94001973a00045ca80d316722dcc03b8b9908ae02f40c881d9065e19fc2738aff01ae12dc5c741d9845a2e6422b84e915fe035c5c7827b04ee2e445c684d10dd219ec33884b9172e0e5c21881d909a912e65cc80bd09ea030c5c38c3b04a20d0425c808889eb10b421a8425073e2e4a274cb9908ae02f405984e70dd611ec2168431086a2e5c2118b92845b2e6422b80bd174213d45c780d715fe08b41f4cb97086213a423d422d974213d45c780d715fe2dcc5cc822d07d213a438d43e989ea2e3c06b8aff1732115c05e80b30b620fa45c984e70dd6144e23d850d885a108a116cb7300ee2e640058663045913d603b8b9904fa171c1978b72896f17245cf40d381aa034c11f4001973a000425b89a9172d13a637584e7994e359225cc16d16d912de5cc8457096e1bac3748ca70cf612e45c780d501ae08b459c44b9973209ec13b8b91171a12e459c84e7172635944658afe89cf107427984d586822db225cc0d3205a2bfa25bcb99017a11ec2188b3901aa12e45c7400197322e7422b84b71672034c06a8b8f09722bfc5b98b99017a1bac3738ca70016000403044d189722e62262c42d086212ee6098b96896f12dc5b944b9a05e2e7a25bc07717322e7422b800b173202f433186e708f610d42188b93172e30ac2028cab15fd0fee0a18b62833b05a40b6819d16d90f6e7858b6c85bb1c4c061825104aa2e1c61d8b8c845b359457f42078c06303a0e2c1fd0635054e7bc80f681df0d4c0fe85670c0618fc22180ef07f60f6c79085f316f610b412881531de607120a9c009007a0c940a9822d05b907160fe81751b763d14036873109e2143c0e241959e7a22820b2c18f032a2daa077c63f088609d2057c0ef012a141c1b08f01040d023605082b906aa059454f808d015d01661bb828b1bfa3d0402c44ab8f3e03da250c777020223621abc357112501ee03d8d62893f031c63e44998b8611f224ac03d121509fe57f8af7160e2c2c584871d160601f40c880cf04fe3202249c4710a6d04860908b148923188c30589588907077c23bcbf70c45096e7108e0304b5118630a8fc486bf0cec1af43018d820c0221dcb1f06990a3e067848103760a3c1bb422180fa116c33f41818af608840c0410d8e9e0434313443983aa227a20bc03d00d90ffe3be840c879b0f3407b42bd8b560af21d6c3ad0b410fee3018c0887d310d460b821087cf1e0c4c143d588a610bc60d43d18d1a1b5c263846110623b02195c973065624f21e4c50f0b6e091c1318bd28583093416042ef89660f2434142079c2600ac10382ee879f17e479f8b14826f13f42708137162a0f2425943c78a02045c1eb8f7c809b025c00c804d05dd0ee658c880b162d0ede33084b91fbe09021d9c60b10e508de30b8e711d461524300821f1d3e160c1ce8236875f121407c82d6838b16dc0e243ad882a11121abc8a10b1e2262186c07503e2186410f83571fd60c641868b3107ee1964105840c874f1fcc0f38850871b26cc1db89e2870f140c222435f89ce307a1aec4e71f290d6e1268f8686af186410f8c3307ea1acc18c4351817216fa1a5c6e116450cc62808d1c85ef339403442dd961a1c4c5a1429b86b60cd41c6426f87961e0202ec31b00ba00f4023891b140101760f8805d04de26747b7899484df017413784fd007a011c14d86270e9e2e240ea429b808e246c42a426f83e2017401e80470e9e09bc14d81d50202188c30589848537214c7ae885484df1d7c3c78f5703a901760f8829b007a0174023874f03aa0ec407c82dd0c46189c30584cd097612dc27e85fd13ee3e5c3d5826f1f150b76023874f076e1c7a14dc03d008e3d9c311405d80ba00f40238f710c4509a629f8c5a80bb017418d833100120d4402e835d04d20a7c16e829a84d30d5c134805d03e20cd414d82dd18aa0a2c25c821f05ee390c3f2834b0ef10bde45182f711190a6e02e829b06a10d764ce84d313290d5e1a8835709a63b1c504435780ba3b1c51a42699eee)) (q (ReplayFast.packedGroup 6 0x369a029c03b03e21afa017c039173600ec001851b193e329c70884b915fe35945b981131671009e01c803b000202fc013839f06662e5c6828b390862014c0178afe817f12745ca802f15fe032c0c180cb00722e6c22a80030a36036c23d8b39085a0a32017c49d172a00e45cd84550006146c25c895909ae0f2c37a8b9f0dae38441f88b970db207fa00ac03917360e7400a8aff080a04ec5b184b112b100565cc8015167200bc26280539aca19b437886690d4e02fc01d80030a3611ec22b8b9d1e16045c5b640159732005457f80cb05ee036a00ac03b073a014c017802b0002319401c8003080a1acc2998015137500be1ce8053007200ec001851b000200940178b3918ca052c5cc80d3028214cc1f28dbb1375036e01d8b990002052c001851b01960302069c40515fe032c069402f81ce2db41ce80030a36036c2028aff173e2e64017816d16e5036e0728b6301ce2db40c980db00722e6c001851b096204b434786a5022f156c5b940398006055401c8117028e2e4c257839d1b4e13fc2bb41479732045c0aa814715fe041c22984e88073000c000803b029613fc0aa803909ba12bc1bd40398006000401d814b09fe055401c844502f713ac61540398072012c0aa839d080624bc21e40398006000401d8c65028e2bfc5538ca104ce05ec5c78b8d173a2be45cc803916e50556001814715fe146c5ca8117173211540658107172612bc0aa842d08f6060e2aa86ea82f714b4297826a82ab041c5c980cb0076000c28d80011a0a369c59c839f07d1045e2758002820f00ec001851b0a8e3ef46728c1a8077000c28d816900762ce40bd8b7316da062c0838b931732033c0db86a5194e3ef457f8117028e2e6a08bc00300762ce408b810717262e645b9817b16da062c28d8169019e06dc3528ca71f7a2bfc35486f1193e05545ca84b90b9d05560aa8c1308f610bc5cb415588a612ea08bc107173200ec59c8b7302f62db40c580030a3605a406781b70d521bc42168117173635ec05689a91729045e0838b93173200ec59c8b7302f62db40c580030a3605a406781b70d4a329c7de82f0820f00ec59c8b7302f62db40c581690006146c5cc80cf036e1a9465384d51732041c5ca845516e6000c28d8169019e051c0cd8b9a820f00ec59c804b00060e740aa8aff028e101429989bb022e041c2058cf882ab00ec59c8b7302f62db40c580030a3605a45cc80cf19a90306216843f09a211ea055c0bf1aca02ac3348b9d0d4e1d1201dc0c100762e4c0b4800315fe146c5cc8b9f005f00bc05f80631aca10b4218866d172e1bc421186d908a22e842e1848081832dcc5cc800300762e4c0608147173601fc28081690a3614ec31b818302aa2e5422a819b896e063411c84c100421a820aac405022e13d201dc03b018303045b9403b82aa2d8c0b485350076018c09d8afe82ab000c01d81690a3614d404286750d4e08e45b940639aca02fc6b4400b81ca07c480240039732000c00584e51735000e28f80750005008636b868d07da0044096400397322dcc0018b9d00422e4c0058aff00c6044c59c80ab02aa069c0ce4113819e00040a580d3885a10fc5cb84531a89018e57f8b9916e6000c5ce8021172605a40558063167102ae067802f1aca199433880851c3e10b424c406382d22bfc0058b9b173205ec5b6818b1a85000e0058b9b1732018c0b4800316c604ec57f8b730322350a001c06302d22e640058b9b033612fc0698aff01561a340968b7300060832069c06302d22e640108b930a3e10145ca854f16e502ae0658d0880c7002c28f8e5300422e4c16e80e50a29014606782f68043002c5cd8b990a1e2e7428e845716e600845b1813b15fe3ef4318866d02d21bc42a38c1a8043115c28e84bf0042033c37986ff0dda1aa423d80510471017e02f815480172e6428f8001099a051c09f8b7315fe2d8c0318b9508062e4c5cf8fbd0cd6329c36380ab173a01045b6807900162e3c2e480d3053a2ce45c8804b035e2c645d040ab9f7a19b437886690d4e033c29084570472306c028c1690a8d010623681a30a21002e7de86650d56198c3468035172a06340678aa700f2038c1c28c890c2602ac005870b08b2114c5d08b9701d20e941108653037e00ac0288113170e151c0204221872a1322055cfbd0cc61a34644866d0de219a43538035031a0004055822117220a3c2908b9d07d711b4143422180020d941408cc302d205b459c826518c9018e5b9813f16c606340a38aff1732033c22a8063098e130c5ce83eb00a608845b680790aaa19cc34d867f003e2e3c2af8b3902da3ce470f84f6803f000400f827b17422c645c8455f828e2bfc5b9813f16c606345cc80cf00c6131c5ce83eb00a608845b6807908aa155433f823d19a2198c3468c890516063465081691a02127a2aac6b515fd08865cf8aff1d9a068c5cb86b508aa00043758221017611c45d081d900f609f42168431171a2e3c7148b3887d7051c1f5840d0a3d154637e85ce8a9f033c29083d10d4208e22a3c001085a10d429fc14b167114d621a8b988a3f143c1318b9c8a2b07c480044f580a633e40738b25073a0f8427a850702f6102c7f344f580a633e40f887f4896312fc6a08b9c85d73ef433686f107aa13a216ec2dd17362e641758b730a4625aa146cd650cda1bc414684bd173a) (ReplayFast.packedGroup 6 0x1be40f581ed01fa01d40a18b9b1302165427284da808300440018b53006e010403b839f010a2bfc0318d65085a19943448105093a028c11e805508220f82051c00316a600dc03b808501ce2bfa042c01100ee03a4042842d172a00440208b9b00ee0e7c05184bd0781028e5cc804100ee00441cf8085085a028c5cf80ab0b8610945d040ab97322e5422a80411736031424086eb0df2002426c40a3885a12b45cd408597322e540208b9b018a000c5a98037010a19e437880ad16e501de0208b99018a000c5a98037172e10c404286730d160414008800316a600dc5cc8b9b172e10c40318aff0092127406280850cf21bc4229807f08f614742678b9d179a2e541ce840513760f8460f8e4d1e4901065cc80c500062d4c01b804115fe01dc5cb8cc11c3d01de0208aff099a2e64062800316a600dc03f87b70cc6199434b8689020a2dcc5cc800316a600441d880bf01562e7428d8ecd1b1216cc5b64041899a00441d88b99018a000c5a9804908122dcc0a18b6300822e5403b8b97073e028c0c680371aa619dc2168ebc814701945cc80c50a3614845ce84691d9a2db405184751301028e0018b53006e000404280b7050e2e4203bc0c5006e10c40428d470ce61a3c38b84c3094901060088b7302862d8c0c68b9900062d4c77e8b9d019a14845cb84311aa500465cc8b93146e19bc36686730d1635ac57f843500062d4c01b807f00222e6c051810300ee2e54203802f185625645cb8449083a24d43bf850b02fa01045ce4077946e19cc3698c9f0cde10d403b80db072208441df864f01af078c78440a380062d4c06e83fa802328dc339868b018a128c69b8011014501965cc80c500062d4c01b80d7173603945c984a3146e028c339801100c903962e08b9900062d4c01b80e5172e10c4229821681cb039406b8b9b17322dcc29180ab15fe03a62028c2a81cf1c3c03140e581ae2e6c2e08b9900062d4c01b8b9508aa085c2188b97073e2dcc22a800316a600dc10b8431172e10b406285230ba21bb435381b703220f0206dc45501cd035e06d85c1173203140018b53006e03945ca840718562e5c2188453010a19e4378847f0a362e6428780d681cb17045cc800316a600dc22a80e51726039e21a821681cb2e6422a85c100062d4c01b80e5172e10c410b40e581b61024024839f173211542e0800316a600dc10b842d1ea60f8a06dc5c11732000c5a9803715fe35ac5c98d6500c619b421684310de22e5c06d8eaf1739036e38d8b72819b100c61540bf80062d4c0b885210155017e0668d1280a716d430d8d36807300bc5ca8b9f12b200e401d8b9d08e207fc2c48978807712f426383fb173500e65cc8455173e000401c85c10b862e840b080ba807300e41cf83a30a362e644c0864700760f7c21684ff02fe11e422582a1165a1bb43308b7303121a9c0b480cf036d00ee2ee82330ac500e65cf80490a362e641f283e10aa610b401c803b08f2011637587070012166a01dc049173e00045cc85c30b922e845c78233017624bc1a8403980920f845cf8b99007226042e185c917422e3c119892f0b6d00e627f864709261752017cb99005e0e7401c8405143a371c5d08b9f1bf600242e18a5a807300bc1ce851b1732000c5a98aff0062032c01c83f9017211445cf8667007500e65cc8aff0196000c5a980310a3600042018061173e19a433686a70de200e401d8451017500ee00084810b86230c5d040398a3614cc0018b53034e068c5b18b7316da05ac11c402f8a362e640018b53172600bc01c818900762bfc7de80cb0cd21a9c0228457173a068c5b98b6d02d606da022cb9f17322bfc7de866d0de2146c60d902f085a10d45c781dd167100ee0c48b930a362e640018b53080e30ac5cb807d08a610bc5b98143019e354c5b18b39135a05a411c8c810d461aa433d86f1083e11fc2d785c102c22e8201cc02f1726146c5cc8b730072101c61583fb17262e645cb842f08a601f4067851b00062d4c000818d1aa62ce44d681690472320435186a90cf61bc405d841f08fe11bc2d78ba080732bfc01a817b172d00d67de8ce507a900be0018b5317262e645cd802f16c603745b98533031a11b4102816b16da00560d185188017104c1754003800600e40058b95002a2d8c017c533034e18a200acb99006a2bfc017800b172a00545c98aa7020e11640748ba0806b00bc03a800b172a000c01c853308da3552017c12900162e5400a80390076000c553802f15fe01140f8812709fa12cc2fa85fd0a6611b403a8218805f00e402f4027965e2e82010c0351999002e00a8039173600ec001851b0016127427e84b301d600845b184c11df61bd434683d1070a0f6c5ce40218006002c00a849d172600ec28d80011ed62dcc5b6813b15fe00d406380610cca19a435586a70e6e156c216853e801700ec0108b39004e002c5b140278076000c01c8b9b002a2e4c2608959173215445b680e71e1614e2010cb9900722e6c00a8b930076000c28d84550a8e0314083847b15fe1bac09d8c9f1c622d8a00acb99002a2e5401c8b9b0076000422a80270dd61b9c653802f172e014c59c8d6515fe04ec5b18b73098206340104053887e052a013c015172a009c029803908aa000c28d80bf15fe032c23d842d0822369a05fc015172a009c029803917362dcc056842d00ea)))) (q (q (ReplayFast.packedGroup 6 0x460078b990a42033c0058b9708ba000c5a9801f172a00445c9803f072610bc01a847b15fe1bac20386d316c22e6a008c01f172a019459c800f173214840c8800316a600042028aff0022034c683401f80ca2ce40078b990a42033c0c8800b172e00041cb8027172600845cd84bd0e221b7464f86a70dd6007c520402780162e5c1cb800f17321484067845d085e00d423d8aff0dd6005464f87108043019459c800f173214840678191000210242aa86a50dd6007c0db40158076003a008c031199a32a4786400f80162e5c00784531731003e0078ba100222e740018001165e069c0a8400f801e019459c400f801e2e4c00a8b91051200445cd8b99031e002c5cb807d0002033c2918f5f19021bc400fc1690182341200cc16902d63dac5b6400f80222e6c00a8b91001e033c5cc400f80162e5c03e818f0512006457f839300062d4c251803f0cfe320c6ca868b0da6325c35083bd085a10cc59c80431b0a359c0b4825100be34dc5c7800f1c52092c5c64019818e3234010401580222e6c5cc8001173a2c645d08015172a002c5cb8397173e170c7058c9f0dd6174200ac00107d500460018b53173a00bc57f8031018e018433686f10cc61a5c6538027002a2e545cc80651672013c0088b63031a006400f4011973a009c0328b39009e2e640088959002a2e540058b9708b60e5c0018b53005e2bfc01880c700c2198c36b83ef0c1e19b43788ca7099a01f455381a7003e062c273818f16da2e440768e09061233dc01581bf091e193a00fc00b172e116c1cb86d707de01f4000870b003e02ec5c78471174201ec2d88b8d00a611f2017c0270022143c2708038804f143c5c9800b172e00545ca845b00062d4c28d8b99019e10bc01a847b15fe1ba437686710d4e3adc59c89ad02d2050c11c8b628023009c2758010804f002c5cb8015172a0e5c22d800316a600042048b9915fe2e7c067803100c21554331869b0dae0fbc0ff8b2f0033068c6818b6c802300545c9800b172e2e6421780cf172a2e7c206801116da068c00c82f50dd6327c1088cad03fd006600085c3004d00460058b97173210bc067800316a600fc1cb845b00fa000406f816b00222ce4017869103b200645c78ba1170e2c642bf8b910d9e32143278b8d037e0994127402f82d6062c06f842f007e0e5c03e86eb0dd2327c34586d30caa1a64708821102060efc159854302ba122c7b6401980162e5c3488233171d0056017850e8017000c5a98b730016018c59c400b80322e645b98037173a148422b8015172a033c216800b185611ec203805115fd00de00a8037172900565b98019173210b40018b5300822e4c00a8b6d00f2037c0c5816b0112026403b8085000202ec0d48b91050209ec5c782650546093a04cc003002a006422081b4811311541c880cf007e1c2c33f8cf10cfa1a1c3678c9f02060efc06b8210802b021400a807780322e640208b9308aa2dcc067842d173a148423d86eb00a2327c03b8afe810b00645cc845516e6033c216800316a611a45ce8085032214840db847b02d205ac3738b6d07a23dac5b1401996e6000c5a980011732033c21380b908d22e7404281910a4206dc0b4816b01322db400c8166810b01045c9800b0d4a329c7de8aff010a083c5ca408580822e4c3528ca71f7a2bfc64f8b9d00ef00ec2e74053885a38a2020c00316a6010403b8b38808310fc6ed400b810a2ce4029800b172610fc609400b801605a4044400b80a6021459c800b0086028c5ce804116da2e6c0018b530002026421f8b3517322e4c28e84a3015a136c30e802f01560c02056c00316a6037c37b8689015634da029c0851672002c02180a3173a2e6c0018b5300022e5425e8053013210b421f8b991726173c7e589b480a7028c5ce8b9b172a12f40018b5300822db406f8085167205a40298b93087e2e6428e8b9f0db207fc2c4853313e1002e0518b9d082a002c5cc40a380062d4c0208b6d014602ae0b58b728147021459c872f087e2e4c044cb7300062d4c5cd804116da037c0c58205173101060428b3900822e745b984691d162e4c5cc8b9b011210b4614800316a6128c01f838f074a0ef45ca86d30dd602b2044c0410e5e2e72020cb991736000c5a9851d01122dcc0c880cf036e1a9434789c116c6067c067851d032206dc35486f10d4a1be4350841500021c6c02080ba8113021459c84151732002c0218b9b0a3a115c0018b53000205a46c2842d087e2e4c01f84a3011211ec3758c9f0da61be42da83bd09b62e541c7803d08ce0e2c433812481132e640678b7280172bfc065800a810b000c5a9807780c62dca032c00316a6018e0b88010806f11b44d3400b97362e5c0018b5315fe00c45cc851d08ae01847fe86630cd21b5c3688041006e2e4c2da800b1729010636b851d172e119c2358b95174212f42e184630ae2188c26c403797362e6428e8aff08ae000c5a9803100c219b437885128023010457f801100062d4c5cc803700c610b42188b97073e07245ce80bf16e50106020806517322e7c1198b8f0b9201d44c0404180062d4c02080dd16c6037c5b6819f00ca2e640008b87047a01dc1288259171e0ab41b98075173e000c5a9814317362dcc2918981037a170c218808880ef2e7c11e8b8700062d4c02080dd16c6003c0328b99018a00dc04186730d5a) (q (ReplayFast.packedGroup 6 0x194475805f03e2220403b862f067617d460c8635203e12d202fc1f11102018c513806511d60ac44af89c300be138c51089ed090e397c511405f80c6289c4af89c3143227b46fb80f900bd01de03184f9144d019603186db144d018e00486ba80c3018412b82591559018654c82551535017e19d84ef00ea055a02ec06d1746294a02ac009005a189a029c74d00f201f427d848b0e910146449886b11220aea027c98b14b100ae0158b1f1f3901361ad8016809703fc50940418b1e2602016c03d00960104004802d009a0c6c0ef847710f2047405481f705a1004e07883c7002501360258041099a00245068a011cf238fc1d881df10422df407c81d510f1012e01681f10096002417e878903c226f473c84a303a9012e0f8804d0f11010602081328027140c199805707ae046c0094041807a07c4004804b01f210e4027804b01f207c400480511c7e077c31181d500820e0a028c051009603e40f880090c4607541d94051809603e40f880090636077c028847710f1014626982d31119013e02580f903e200240ea8316809713340048051009e077c02a857312e639e41d8810d0095013e0f8804f00a62232028c1f1009e2234026c0090099013e0f884d312b2014418d81df009d0146269895903e2002402a81df00a1015636484cd0c0a002402e801714720f4c1a58181021a0bea029c00908ed014623b889f1c7e21ca027c0090c4611dc4f58382809b120c18d404b966a0172024c1f1114501160ef80408087141429284cd030e28e403f81ee80830c9418c403f8586304201dc04b043500de1aa82d5122100d64b988bf005f00bc7f98327046e0ca41e4402f9306011c248402998da172c2178558804f079c7b240218a06079200dcdbf02f10046183803c800b00d401f801b09c217cc2b08005076213b42668325007a03dc0f880410f9d001600d85f30ac2004401f84e1006a30fc7078de10ac617dc6e8803b0042180c0138c4701ee07c40fe824f02b60edc7738897029a103c7b58d4b061602ec599812300021144142816504fe00140144027807e138400d85f30ac200f427687c907621334013401b803600bc3238ebf0bb900be3018021007e004401a84e11ba2006c01d8561187e07c42b184ed006e3b9c0a68f6b03fa383c1278de1076e225c2a985c10bfe0384021833f081e0c0c599812302b602ec0b2828108a200bc13f80310051010e01e8042806f00d407b401b806a03dc01f84e1006a152429e84ed099a00ec00d80451ed605340f88325007a1f241878037109e3b147a388d8803700fc0a4813f0022180c2fd84e1006a006c6ba8549032e04bc01d8021009200245868bc917a22f0c5df8b6708ba131c3714049807e03e4270803509da13343e484a71291011601f84e1002200d400d854d0a963744276802b0d9600f402281f1109d01164a4878b1e9e22f200dcbe7006a03dc01f84ed0022015418d804f0a9600d42708da70076006c0a68f6b00872ccc3e7401b80aa0c6c01a803f09c20ec429e84ed099a008432385370c7a006c19280370083213c5ec89488037007400d8209021238f42b1403f804214ca01dc0350042004430186470076158c2b385fb0be601246ba84fd1b5d00ee32382d8806f1ea43b087af10fe1dda01ac0210a7100be5ac8b5716b62d2c022871a8043191c0108dc702fe403423885bf1d4608941198231077213ac165402181ee191c010802f06a2371a017c0110396191c80b824f005e07c47518e71040600840d181a9034e00d401b8d5f087500de34e8150806b080c0f88235026e053a017c647202e1774150824f0baa11c467e8d27034606a47518e71044a3bf4775834c804312a458b40118c8e008407b83cd02a600441174021806a3a8c3238037004200bc0264039894220ea01bc0350c8e38d475184ff089611a469340359c6a191c17f869e805f191c0774027894a278a010c0d50bad007e4988a3d03621f3a00cc90b0b1e23f200ac1b3099614aa009c44f012e3e7c1c340118bba08cc2b087b107520ffa007c7ad06ad002e0648e0d00663372001c32d12722e0a000cb730002003c0c88b9900ca033c2908b39003e2e4c005842d1a0a05a40db86a50006019459c801f17260004005842d009e026c008839d07c636ec21e400b801e2e640058b970026019459c801f172600440078b990a42033c0058b9708ba06440108b630032000c14c8ba104fa0a0c5c78b8d006a3b242e0816908fe31640db4003972a002c5cb8397194e327c5cc80cf00062d4c388801519462bfa00cc00f17321484067819100062d4c3528019036d00860328b39003e2e4c0078b990a42033c0c88027171e00bc2e080351742008434786a5036e06ec0b48ec905020dda010c00316a6037400f8b9300220084007403580ca2ce400f8b93009e0004553828905062e445c68e2904ca110c1bf82ac805f000c5a980dd003e2e4c0078b990a42033c0058b9708ba064423f86eb0dda1a3c353812b13823b040dd82e117362e541b983651b263e4c5c8402780062d4c06e801f172600440078b990a42033c0058b9708ba064403e8321174208b423f86eb0d1e008676082991729007e00880651672003c5cc852100162e5c22e819100062d4c1c9842f006a2bfc0f8803f0762033c23d86eb0dda1b4c35383bd036e04040b489ad108d) (ReplayFast.packedGroup 6 0x1bc005858115ba2b9c006c00d1546089c564400d8066180430385c7114609f43018605174a362c0f3866d1492274437887df1da20442005c01500de3f7410e8057007615a4301860715ba2b4c811806708aa16a41058bdf154600cc6c586630cca1b5c32f8ef915b23f1c7428ab1001a002c63681ec80df00ec53b4067881a001a030c27515463f1c0198d8b15b2343c67a40578076005455e403b80ae005401d82271565015e02b80150076299455c8569153640ec335821f0df6019a02bc0150076299455c8007019615a431d86010c0a170c55f8581156a10342088455099a01841138bdf153640ec01986630cca32fc36b86710cbe2adc38a8fc7073229fc13a8e8500ae07b40f58087010616547a3811880c30054559803b8ad2018401d85c50b922b7c2c08acf000e103400a8fdd00c600cc6678cbf0cca2b54338846b1f8e2a0428680c2807715a4030821f0076019e01e859880771c0401d4063953a089c5614061800e087c53885c90ad201843fe8a7314e2172400a86030c761804303859914921c0c36b8a67044e298402d8323080609d45368fc71df229ba030c6010c0a16f43de405b94c2155c5354057802a018453f8a7b04a629f2021c015047500663018601003100ee336902c806b09e40388d8a802b0054003402d9bfa1d8200ac60100ea00d401d802d07ee0054236846f008e010a016c02d008f00f40048fb4805b00b42668075081a0ec4300860514ad00b603a803500763e8c1fe8c4f0c020fdc237802d008701b419e8ae4805b00b40048ae0807702e405984eb03a20ba429840358b7a00d401d860100d9010641f8043115900ee18a8605026500d601d803500ea0102021cfd70fcd01062f8863b0a2e29d40208371159a2d3c05d8e09017a2a2c75d8aab04562b1a020c325158d00d62f685f10c0200d4192813515920c4402381a900da2b1a01ac0b1007601d4020822b0462010c6b68035035206841b186030c022a545458a7515c62aac5508a8d018e334401981c101c6198c332866b19c601ec346865f0df60b8c1738385091a00f402b4043806a010a02bcfed03da24ac710859a808717c431d8b810be218ec5668a7515562a8401981c1068e019c70486631516321c0af4041806a17c431d8b81158d00ee03a863b0c660cd40208b3107120db40d2803a808318e4037833515920aa403a86030c020104186804700ae294c560856b0b6e2b2a020cac9054e0a7c15480410086015e301846d00e62b1a021ca67158607e433686f10cc6032c05c8ac91582103402180251a4604e42168a8903b20f445658471158d010e301860704160452020c0b90bde17b42b483f70b16408c112847100b600d453a8ad115422b6c15b8ad680770cd4153829f06e618ec3198b3103120e2469a8d6d0342053401a8a9514ea2a3424f8d4f02d200ec54140358c02105a017c5b7067a2b2a00ac46f141d001e04883690082001c1ae8090800f01040f8802f12e600d400a888d12b62734170800701220c9c10f8c1f000213340e38d891c6608541dd83b501fa01e43584015806a010404880150e5a260200ac04103e22144021891500be00d41708091064e087c60f8ff9000213344ac826317a2071c2928015197a17242398c7106ed010e04c8034805f00bc020c1f1012201044c084610069010642888bf05620b3401a885100821e34021805712e622fc4bb83a68087214401a896b00821e3402b8973117e0ac4048893d08ea0b3472083a701f2010c19583df06762eea021c36104c6010a02bc8bf056227cc01a4041917e0ac40488f3106be252a01ac00712f1004627e8062800f00d445f8611000e25f42a281f110a20244762848513ca252c2438958800f1e3401a88bf002225cc0038981012207c44288f4f05b6252a003c97d000e15a42c78f591dba0af47378029076218f420a84451279004604b897d012200444c08569048e16dc01a88bf0c221e342a282b11c82168c2f58f3101f2090c242894b1cde015c1f98415127a25ac19d8475042500d6170803512fa1514003856901223fcc4c08041048e3d6415e8029076218f41d6893c800f024405180111302001c3f980a9086e1e32051c9730122025c3f980ad1fe6028a04bc1f110a1001e48a8097000e214204bc9150fe602ac04880ad12e600d404b8e5a815b010413440ab812219140eb40a981223c741b4896a81473f5c45f40298a8200a204ccef1012301544c1405d849a07d4148403f83e2000a008cff308be07c43208ef30be6158c0ef8851199222fa001c01106a6000c5c08dbb0542217418940118bf63c82001cf21007e024401f801100ba384c7bb800516a2072c15081fd131a028c04c80030012244c036899680bb00fc709800516a23c9c0e583b1131a08a405183c3139900fe008854b1c2603cc2c6401196f600441a986c30c6a190448e85d3007e07144c1403f8bf23ddc7c980b309be1adc0fe856704da0c141a0803f1a0900462fd85490be6384c00286030b7e1d2c0548641054a16fc058836f0022088c02e40a98a9216fc79940a3899a0914398409b83861b0c21082b4813305d427840978be6255a044c3cf03ea0b02042c2af0699014e0298f1a80ff014c197407d80a619f203dc0531b9101e6029865280ef014c372406580a631a2031c3cf05de12d202fc063144e))) (q (q (ReplayFast.packedGroup 6 0x2c43dd806e8013007420d850101420d542fa85fd1872090c126803302c22cec02681d31806048402e802b0012013c0178200806717f461c82430bf217d402f801d08360d640508355169e00cc02e808f0742125c027804107ea02aa020c04105e632d2027c0550152013a047c5fd003a0d5461c824d0a0202bc0478c03005502be2808185024203ac24d405d875610a2019c5fd187214041aa8095089a06ac60e402d80f2012c5a6401d80ba01ec019801d0c9a00b4048c26f0121028602f80bb00ca02bc6dd80b30152151471c807a813701f423a8072811b3a8c059404d82c62f6a00ec0330a0e1904001804d003a023405081b8803b00cc3208003009a0d8440e809b03860b1c00e81b88197016c0808068819301cc2858078818f3e5432840c584de001a061cf4f00e1030607c831c813f07c402d4099813221fc04f40b783e201aa001c0031f5e07c40364003816e0d4c7db81df03e2000c05b80650182056402f806f1d4201ea060cc39055e02fe166805a800707c47d78065000601542a080bf03be0a842ee85d90c6a3ba42ae86c30c5502fe1a98fb7016f0a8405b40bd9b1a01ea05dc131000502de12181f100ca000c02a85412016168a036c01300d7000c03280550a06143c361844506a60ec471281df054215042ec862d04d9017603c806500be01b468d401380ca01e402f806d0916303403d401186a61384009801100d6017200dc1b10035015602a8a4c805b0154016404b80aa012a027c055009d007e02a801e8167015452940b180aa0e32056c0551e7902ae02a852680db015403640a980aa0cf2053c0550ef5008e02a802281470154493409f80aa232204ec05510b1026602a8992812f015448b408b80aa26ba044c0550f69021e02a87ca81070154408407f80aa24c203ec05514b501ee02a89b280f30154509407380aa28f2038c055121d01be02a89e280d301543e7406780aa277a032c05514b1018e30981b10562332462982cf03c607a41b3836501f60df414a805f091614a45f885eb08e60e6c03e406180aa209202dc0551149015e02a82491795014e18f8052808f0f14023405386d60d3c3944051834a001a023c3d90115010e12681f280630afc0448c46805b00b44f1803101f204046fe87ce806300c44f18a3d1bee284a018c4ff006101065de8bb909e62dc2004c009013900f600485e4807700241bf40398012047a01bc00918ad00d60048822806700247444031801230da017c0091af900b60f888a480332c040034015801202bc62b400f9c820ebc19c400d813e3c9a005c10f0a9615341ee80368013001c03a8009002a223a004c015001608ec023800d006600640208007064a0cd42de86010012077c00786030c0a0aac14986050c06180430382d30faa21ac4468b5f0362014415d87970ec1003e3008607007a20fc7c188ac8013006419a80070b7a0c940198009001a002c00780470082077c0188601002a3f74301803904a200ec0168035199223f2016c0f90c0a180c300860710d6223401781b1005a014201acf0905da17245548cc90069010654b8a92807701a433586c70c0218143038921107e0a5c08080a704f2127c54740398c02181c01c804103be1804303829313321f5201cc6030c020b7a019c015001608fc19280330c021252019c015001637b43038cc91145006600a800b047d002600c8a710016298c006827914be01fc53a8009000e005411f8413064a0cd40a28a5d1e0e29a448f82e5115500660068a710b9229da004c00f03be0ec4538800d0c06180453b85c9001229547128a48801f002c021400d801a0054532800b154a005455c8fdd1566052409e8abb150e2a4475d818d06ee1002006c015150a2ae4532800b154a3f7403486690da2198c30086050c0e00340078019032a00e4019879b15660cd43bd803b08e6314c1b380528077001c00a8605139a136c01d4033802a29940058aa50066181400686070c0200e400a8fdd00d219a435386390c662acc19a877b06ee3aec1b38a8706fa05140db853b0202223201dc4eb157500ce30086070c0a0054532800b154a3f740178abb1566051419a8a870ef63aec1bb4019801e003400a8ab914ca002c5528fdd000e18cc198829b0c0205a403486690d4e006449388f506ee0d9c0db837c803300545598169006200645438ebb15220ddc661402f899e21c200cc015028a2aec2918a90801f00f4006c015064a2aca005c00b002a180c3008607001a2ae456e800f001200ec031801903ce094c5248aaf05262fcc18f892a80330054005800d15ba00ec113863b00ae00cc136400d801600bc01d800d0066180c300860700b6003c0048a5300c20c94664801880c3002430386030c02003c00a81e7149217242e185b7157d016e00a8abd1546094c558400d8076002c0068033864a2fca006c015001618ec017826d00ae2af45588277001a2a8c0198ba50b8e16dc57340578c0618040048708807700bc00a8240805f002c1138ac90c020024017400d801a089c533400d801629dc00486010c0600545328a710b922924303800f01a218ec1208a6100b60c8c0f3827504da3f1c5f98a6f0e4a0be42298a6914ba09ec0cc8064801700ec53b80150016015c01d85690c762b740068ae70b022b4c0338ac9044e0182006c21f0019002e10f80570076) (ReplayFast.packedGroup 5 0xe0008003001e0afc44e8243001a056403285a500f5003e0f8800900b6003c000835301ea01b2006c0650002000c006805506a634c474b834900b6090c00880f500d60072008c0010012000c698805b06a60d1c1578025059d003e012802a80030004025800e80030afc000400f802201f4032807103e201e4004807f00d2003402a805b001e018c0394001801a002402a807f00d2004403e806505c207c402d80210486262c7d080a90b5a16bc10f8fdb06c60ddc1bc8295035a01dc0004021801a0154004807f00d20d4c7a48c39113a30040ac836306ee0de4145801f09fa268c16b81df02ed004600881f1004100061928000802301f4006806500aa0d4c00882bd01650046004806903e2016c0378f2d008a001a006c09f001a127401f8010801b0024034800d00dd0086017806e802301bc0f8805b00fa0194004806900fe0b2401082bf008600c41e780b31f42090c138807309fa0042010c02f0012016c034806f00e20ac403c80650056332407c81df004201ec02f802d0916106429e8c050aca05bc6d1402f8012016c0618068805739040384025819601ba011c025058a073c0e68fa4802b3894032400b802e005402f800b00de1224019806500e207c402d8cc90562077c72f808c802f002401b4015857e0d5400a834706c600bc7e08040802b0564005806f00be00240198355002e081c00a80b50c9a389c6cb8509082a40241d887410a65005e0ac81f1001200dc00b803d00ca017c005806f091200bc1aa8c05012e0274015808a801700cc01181df0012158c2fd800a804707c401a803d004500d601984ab005e0d5402d807f00fa332403882bf0069011e0f3809e808301f4710807e8067008c0178055006601c47eb809e80670afc0f88032806b0a4c12d4033806a00f4017805500b601fc03e87531fae38841308beb00e100be004806080570afc1498e2106c60d141218e6100aa00ac0598fa100c900ae7e68bec8047002400b401d8a82366420c8098801301940f8805b003a0d6403f800900be01e42458159180a01ec011836300b1008e00e8023005612141c0402b8046028402a835500560d1415782bf009626c4032402b803a017c0508055048601942a080bd049a02540238c1c804700ac44e824301420154004805f004601940ac8c050a82169c20a881d00f500ae02f80230572016c0048343055e017c0ac8065059a30140ef827300f50026050805506aa017c0048349048601942a08bdb017900265ed801d01420d6400481a900be01540158f930a3100ae0328541057e30e412180bc80130074004838117b6007428080a501f2028402a81f100b6)) (q (ReplayFast.packedGroup 4 0x6e0328055003613dc0f481da8017105400080050022004c281806503e2016c1a780930856017c064800b06ea01546cc8243128200ec136400b8002140c00581df004630bc58a801b0216377200dc065000201542a085e909ed004600080c50016400c000807300fa01ec030806917ca1e040034005a0060194054800f000a015403e807b04c200a2002c00f000a02a42db8001066a379c02b400f81220002002c57d0003027c005806900f201bc00081011bee01ca000c00100a60144000c005001600040338087009202b47d68b79076213346e08006800301fc0058069001e01ec0f880050002004402a801780b6009c030401183e201bc00b822f03be004200bc07900b60f9c4b840119e5a016a007c06f000a002c034807f00020184149808104ba090c00780711e9e388419b805a801f0afc71083631dde0d346d2805a800b0014007806f00f231042678072800b01bc0f8805b000a003c7d6803300d1003e00b81f1001e248405389231bee0044051400f802e000c0378011076201840f8801b00b6003c034401b83e2223404480831fea3cb4795805480230ec42238006801f040400d400d8a52017a004c00303f6001a001c05f000200241a9800d02b2003c0018039002201a403f807302e60304012401180020d4c0018039016d) (ReplayFast.packedGroup 3 0x8003000d000619d8000800700042778f3b00ea119405c80c6800300040018de7000d000e007800500f201ec019800b00e6007c001809b0019000e002800304a200cc002800b003e003c008800906f1002e003800116020014005800380060182005c03304a2002c008c00500fd002e0f8806900aa005c03e400980d2018403d80810012001403f836300020064039825f0486366c0ac81f1010a02fa004c061008e0152002c0010afa000400880130a06001400481df1886111402a83b10029001600080050022004c28181f100b6094420a800b071e125c06c805f01f2032400d8f3706e9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25367 : (runProg 6 (evenMask 217) (s25367,get4 s25367 0) p25367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h80 h84 h87 h93 h104 h107 h109 h116 h117 h118 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s25367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5275,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1817 u107 107),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z267,(R (R (R Z5396 u63 63) u109 109) u127 127),Z267,Z267⟩,⟨(R u7 Z1143 7),(R Z6082 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2055 u36 36),Z3386⟩,⟨⟨Z459,Z5500,Z459,Z459⟩,⟨Z1379,Z6818,Z1379,Z1379⟩,(R u126 Z2390 126),Z3757⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5706 u36 36) u63 63) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1637,(R Z7483 u80 80),Z1637,Z1637⟩,Z2658,(R Z4992 u36 36)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5310,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R (R (R Z5831 u63 63) u109 109) u127 127),Z958,Z958⟩,Z1898,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z306 7),Z5415,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1221 84),Z6390,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2145,Z3469⟩,⟨⟨Z484,(R (R Z5616 u63 63) u127 127),Z484,Z484⟩,⟨(R u76 Z1426 76),Z6892,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2463,Z4331⟩,⟨⟨(R u71 Z745 71),Z5740,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z7596 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5351 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5855,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z1959,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z336 7),Z5454,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z6542 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2198,Z3545⟩,⟨⟨(R u76 Z580 76),(R Z5665 u36 36),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1487 93),(R (R Z6996 u28 28) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u57 Z2512 57),(R Z4602 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5766 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,(R Z7751 u28 28),Z1740,Z1740⟩,Z2878,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z5375,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5974,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u7 Z1995 7),Z3328⟩,⟨⟨(R u1 Z396 1),(R Z5476 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,(R Z6694 u116 116),Z1341,Z1341⟩,(R u76 Z2281 76),Z3651⟩,⟨⟨Z626,(R Z5687 u36 36),Z626,Z626⟩,⟨(R u126 Z1546 126),(R Z7195 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2607 u116 116) u118 118),Z4950⟩,⟨⟨Z869,(R (R Z5787 u63 63) u127 127),Z869,Z869⟩,⟨Z1760,(R (R Z7844 u104 104) u116 116),Z1760,Z1760⟩,(R u57 Z2940 57),Z5219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5285 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,(R (R (R Z5810 u63 63) u107 107) u127 127),Z910,Z910⟩,Z1859,(R u57 Z3020 57)⟩,⟨⟨Z271,Z5400,Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z6194 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2089 57),Z3413⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1386,(R (R Z6843 u28 28) u104 104),Z1386,Z1386⟩,Z2401,Z3799⟩,⟨⟨Z705,Z5714,Z705,Z705⟩,⟨(R Z1655 u80 80),(R Z7510 u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2662 u116 116),(R Z4999 u36 36)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5316,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),Z5838,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z3118 u116 116)⟩,⟨⟨(R u7 Z315 7),Z5437,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1226 84),(R Z6430 u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3475⟩,⟨⟨Z493,(R (R Z5637 u63 63) u127 127),Z493,Z493⟩,⟨(R u76 Z1430 76),(R Z6896 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4362⟩,⟨⟨(R u71 Z751 71),Z5745,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z7641 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5357 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),Z5860,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R (R Z1973 u104 104) u118 118),(R u126 Z3305 126)⟩,⟨⟨(R u7 Z340 7),Z5462,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R (R Z6562 u28 28) u116 116),Z1288,Z1288⟩,(R Z2210 u171 171),Z3551⟩,⟨⟨(R u76 Z588 76),(R Z5670 u36 36),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z7058 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u121 Z2535 121),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u1 Z827 1),(R Z5770 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1746,(R (R Z7757 u28 28) u116 116),Z1746,Z1746⟩,Z2897,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),Z5379,(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,(R u71 Z2018 71),Z3355⟩,⟨⟨(R u65 Z421 65),(R Z5486 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6713,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2285,Z3690⟩,⟨⟨Z652,(R Z5691 u36 36),Z652,Z652⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z7256 u28 28),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,Z2613,Z4956⟩,⟨⟨Z884,(R (R Z5793 u107 107) u109 109),Z884,Z884⟩,⟨Z1764,Z7850,Z1764,Z1764⟩,(R u57 Z2947 57),(R (R Z5246 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5296,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R (R Z5815 u63 63) u107 107) u127 127),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R (R Z1869 u104 104) u116 116),(R u57 Z3033 57)⟩,⟨⟨Z291,Z5405,Z291,Z291⟩,⟨Z1196,(R Z6306 u80 80),Z1196,Z1196⟩,(R u57 Z2100 57),Z3427⟩,⟨⟨Z476,(R Z5593 u36 36),Z476,Z476⟩,⟨Z1390,Z6884,Z1390,Z1390⟩,(R (R Z2449 u107 107) u109 109),Z3823⟩,⟨⟨(R u7 Z714 7),(R Z5722 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z7588 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2668,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1928,(R Z3123 u116 116)⟩,⟨⟨(R u71 Z320 71),(R Z5444 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R Z6486 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2180,Z3500⟩,⟨⟨(R u76 Z520 76),(R (R Z5652 u63 63) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1435 84),Z6900,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2501 u104 104),(R (R Z4482 u36 36) u109 109)⟩,⟨⟨Z774,(R (R Z5751 u63 63) u127 127),Z774,Z774⟩,⟨Z1712,(R Z7723 u104 104),Z1712,Z1712⟩,Z2832,Z5036⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5362 u36 36) u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5867 u63 63) u127 127),Z1076,Z1076⟩,Z1977,Z3318⟩,⟨⟨(R u7 Z344 7),Z5467,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6642,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2245,Z3633⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5675 u36 36) u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7079 u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u121 Z2548 121),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5776,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,(R (R Z7766 u28 28) u116 116),Z1752,Z1752⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5193⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5383 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1126 u118 118),(R Z6010 u104 104),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u71 Z2023 71),Z3373⟩,⟨⟨(R u65 Z428 65),(R Z5490 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,Z6720,Z1370,Z1370⟩,(R Z2289 u107 107),Z3696⟩,⟨⟨Z663,(R Z5696 u36 36),Z663,Z663⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z7354 u28 28),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,Z2630,Z4961⟩,⟨⟨(R u84 Z892 84),(R Z5797 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1790 u3 3) u36 36),(R u121 Z2953 121),(R Z5253 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5305,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u3 3),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,Z1879,(R u121 Z3059 121)⟩,⟨⟨(R Z295 u69 69),Z5410,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1205 u20 20),Z6354,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2119 121),Z3443⟩,⟨⟨(R u76 Z480 76),(R (R Z5607 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1422 84),Z6888,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3866⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R (R Z7592 u28 28) u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2691 u20 20) u36 36),Z5018⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5324,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5850,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u126 Z3205 126)⟩,⟨⟨(R u71 Z331 71),(R Z5449 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6514 u104 104),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2187,Z3506⟩,⟨⟨(R Z545 u107 107),(R Z5660 u36 36),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1439 76),(R Z6961 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2505 u80 80) u104 104),(R Z4554 u107 107)⟩,⟨⟨Z782,(R Z5758 u107 107),Z782,Z782⟩,⟨Z1731,(R Z7742 u28 28),Z1731,Z1731⟩,(R (R Z2874 u87 87) u117 117),Z5042⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5371,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1088,Z1088⟩,(R u7 Z1987 7),Z3323⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5471,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1337,(R Z6666 u116 116),Z1337,Z1337⟩,(R (R Z2267 u12 12) u36 36),Z3644⟩,⟨⟨Z599,(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z7134 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4927⟩,⟨⟨(R u65 Z854 65),(R (R Z5782 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z7809 u104 104),Z1756,Z1756⟩,(R (R (R Z2927 u104 104) u116 116) u118 118),Z5212⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z6030,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2051 u36 36),Z3380⟩,⟨⟨Z440,Z5494,Z440,Z440⟩,⟨Z1375,(R (R Z6788 u80 80) u104 104),Z1375,Z1375⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3727⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5701 u36 36) u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7463 u80 80) u104 104),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2652,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z5802 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1813 u107 107),(R u121 Z2961 121),(R Z5268 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5276 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R (R Z5807 u107 107) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1846,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z268,Z5397,Z268,Z268⟩,⟨(R u7 Z1145 7),Z6090,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2056 u36 36),Z3388⟩,⟨⟨(R Z461 u12 12),Z5501,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1381,(R Z6819 u28 28),Z1381,Z1381⟩,(R u126 Z2391 126),Z3793⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5707 u36 36) u63 63) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1639,(R (R Z7484 u80 80) u116 116),Z1639,Z1639⟩,Z2659,(R (R Z4993 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5311 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u87 87),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,(R (R Z1919 u69 69) u109 109),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z309 7),(R (R Z5416 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1223,(R Z6394 u116 116),Z1223,Z1223⟩,Z2151,Z3470⟩,⟨⟨Z485,(R (R (R Z5624 u63 63) u107 107) u127 127),Z485,Z485⟩,⟨Z1427,Z6893,Z1427,Z1427⟩,Z2472,(R Z4334 u107 107)⟩,⟨⟨(R u71 Z746 71),Z5741,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z7615,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5353 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5856 u63 63) u127 127),Z1023,Z1023⟩,Z1968,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z337 7),Z5457,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z6550 u28 28) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2204,Z3546⟩,⟨⟨(R u76 Z581 76),(R Z5666 u36 36),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1490 93),(R (R Z6999 u28 28) u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u57 Z2516 57),(R Z4611 u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R (R Z7752 u28 28) u116 116),Z1741,Z1741⟩,Z2884,Z5048⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z5376,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1103,Z5978,Z1103,Z1103⟩,(R u7 Z1996 7),Z3351⟩,⟨⟨(R u1 Z398 1),(R Z5478 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z6702 u116 116),Z1355,Z1355⟩,Z2282,Z3661⟩,⟨⟨(R u93 Z628 93),(R Z5688 u36 36),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1553,(R Z7217 u28 28),Z1553,Z1553⟩,(R (R Z2608 u116 116) u118 118),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z873,(R (R Z5788 u63 63) u127 127),Z873,Z873⟩,⟨Z1761,(R Z7845 u104 104),Z1761,Z1761⟩,(R u57 Z2941 57),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5290 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R (R Z5811 u107 107) u117 117),Z915,Z915⟩,(R (R Z1865 u104 104) u116 116),(R u57 Z3021 57)⟩,⟨⟨Z288,Z5401,Z288,Z288⟩,⟨Z1182,Z6222,Z1182,Z1182⟩,(R u57 Z2095 57),Z3415⟩,⟨⟨(R u76 Z470 76),Z5506,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1387,(R Z6845 u28 28),Z1387,Z1387⟩,Z2402,Z3800⟩,⟨⟨(R u7 Z707 7),(R (R Z5716 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u80 80),(R Z7520 u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2663 u116 116),(R Z5000 u36 36)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1001 84),(R Z5839 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z3119 u116 116)⟩,⟨⟨(R u7 Z316 7),Z5440,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1227 84),Z6438,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3489⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5641,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u84 Z1431 84),Z6897,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4470 u36 36)⟩,⟨⟨(R Z754 u80 80),(R (R Z5746 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z7647 u28 28) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2826,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5358 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z5861 u63 63) u127 127),Z1046,Z1046⟩,(R (R Z1974 u104 104) u118 118),(R u126 Z3306 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z5463 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1296,(R Z6566 u28 28),Z1296,Z1296⟩,(R Z2212 u171 171),Z3606⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5671 u36 36) u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z7072 u28 28) u80 80),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u121 Z2541 121),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u65 Z840 65),Z5771,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,(R (R Z7762 u28 28) u104 104),Z1749,Z1749⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5054⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5380,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1119,Z5998,Z1119,Z1119⟩,(R u71 Z2019 71),Z3357⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6717,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u76 Z2286 76),Z3691⟩,⟨⟨Z653,(R (R (R Z5692 u36 36) u63 63) u127 127),Z653,Z653⟩,⟨(R u93 Z1580 93),(R (R Z7297 u28 28) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2619,(R Z4957 u107 107)⟩,⟨⟨(R Z885 u20 20),(R (R Z5794 u107 107) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,(R Z7852 u116 116),Z1765,Z1765⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5248 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5297 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R (R Z1870 u104 104) u116 116),(R u57 Z3034 57)⟩,⟨⟨Z292,Z5406,Z292,Z292⟩,⟨Z1197,(R (R Z6330 u80 80) u104 104),Z1197,Z1197⟩,(R u57 Z2102 57),Z3428⟩,⟨⟨(R u76 Z477 76),(R Z5596 u36 36),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1391,Z6885,Z1391,Z1391⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3824⟩,⟨⟨(R u7 Z716 7),(R Z5723 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z7589 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2671,Z5014⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5321,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5844,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1931,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5445 u36 36) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),(R Z6494 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2183,Z3501⟩,⟨⟨(R u76 Z522 76),(R (R Z5654 u36 36) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1436 76),(R Z6922 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R Z2502 u80 80) u104 104),(R Z4486 u36 36)⟩,⟨⟨Z778,(R (R Z5752 u63 63) u127 127),Z778,Z778⟩,⟨Z1718,Z7727,Z1718,Z1718⟩,(R Z2850 u63 63),Z5037⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5363,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5868 u63 63) u127 127),Z1077,Z1077⟩,(R u7 Z1981 7),Z3319⟩,⟨⟨(R u71 Z361 71),Z5468,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6646 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2248,Z3635⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7097 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2560,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z5777,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R Z7767 u28 28),Z1753,Z1753⟩,Z2913,(R Z5199 u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5384 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1127 u118 118),Z6014,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2038,Z3375⟩,⟨⟨(R u65 Z430 65),Z5491,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z6721 u28 28),Z1372,Z1372⟩,Z2310,Z3706⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5697 u36 36) u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R (R Z7413 u28 28) u80 80),Z1606,Z1606⟩,Z2632,(R Z4962 u117 117)⟩,⟨⟨(R u84 Z894 84),(R (R Z5798 u107 107) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1791 u3 3),(R u121 Z2955 121),(R (R (R Z5257 u36 36) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5306 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5823 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1885,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R Z296 u69 69),(R (R Z5411 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1206,Z6358,Z1206,Z1206⟩,(R (R Z2131 u107 107) u109 109),Z3445⟩,⟨⟨(R u76 Z481 76),Z5611,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1423 76),Z6889,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2454,Z3868⟩,⟨⟨(R u7 Z723 7),Z5732,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1678 1),(R Z7593 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R Z2692 u20 20) u36 36),Z5019⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5325,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5851 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u126 Z3206 126)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z5451 u36 36),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u121 Z1270 121),Z6518,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2188,Z3519⟩,⟨⟨(R u76 Z574 76),(R Z5661 u36 36),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6976,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R Z2506 u80 80) u104 104),Z4563⟩,⟨⟨(R Z783 u12 12),(R Z5759 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1732,(R (R Z7743 u28 28) u104 104),Z1732,Z1732⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5372 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5872 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u7 Z1990 7),Z3325⟩,⟨⟨Z387,(R (R Z5472 u63 63) u127 127),Z387,Z387⟩,⟨Z1338,(R Z6678 u104 104),Z1338,Z1338⟩,(R (R Z2268 u12 12) u36 36),Z3645⟩,⟨⟨(R Z620 u29 29),(R (R Z5680 u36 36) u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1542 126),(R (R Z7135 u28 28) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5783 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z7812,Z1757,Z1757⟩,(R (R Z2928 u104 104) u118 118),Z5215⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5390 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z6046,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2052 u36 36),Z3382⟩,⟨⟨Z446,Z5496,Z446,Z446⟩,⟨Z1376,Z6794,Z1376,Z1376⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3729⟩,⟨⟨Z683,(R (R Z5702 u36 36) u117 117),Z683,Z683⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7464 u80 80),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2655,Z4989⟩,⟨⟨(R u84 Z902 84),(R (R Z5803 u107 107) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1814,(R u121 Z2962 121),Z5270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5283 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,(R Z5808 u107 107),Z907,Z907⟩,Z1848,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z269,Z5398,Z269,Z269⟩,⟨(R u7 Z1146 7),Z6126,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2083,Z3390⟩,⟨⟨(R Z462 u12 12),(R (R Z5502 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,(R Z6839 u28 28),Z1384,Z1384⟩,(R u126 Z2393 126),Z3794⟩,⟨⟨Z703,(R Z5708 u107 107),Z703,Z703⟩,⟨Z1641,(R (R Z7486 u80 80) u116 116),Z1641,Z1641⟩,(R Z2660 u116 116),(R Z4996 u36 36)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5312 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z1920 u69 69) u117 117),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z310 7),(R (R Z5417 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1224,Z6406,Z1224,Z1224⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3471⟩,⟨⟨Z486,(R (R (R Z5631 u63 63) u109 109) u127 127),Z486,Z486⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6894,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4338 u109 109)⟩,⟨⟨(R u71 Z748 71),(R (R Z5742 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z7630 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5354 u36 36) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R Z5858 u117 117),Z1027,Z1027⟩,(R (R Z1971 u104 104) u118 118),(R u126 Z3303 126)⟩,⟨⟨(R u7 Z338 7),Z5458,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6554 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2206,Z3547⟩,⟨⟨(R u76 Z582 76),(R Z5667 u36 36),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z7000 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u57 Z2518 57),(R Z4614 u107 107)⟩,⟨⟨(R u1 Z823 1),Z5768,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z7753 u28 28),Z1743,Z1743⟩,Z2885,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z5377,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1105,Z5986,Z1105,Z1105⟩,(R u7 Z1997 7),Z3352⟩,⟨⟨(R u65 Z415 65),(R Z5479 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6706,Z1358,Z1358⟩,(R u76 Z2283 76),Z3663⟩,⟨⟨(R u93 Z631 93),(R (R Z5689 u36 36) u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1558,(R Z7254 u28 28),Z1558,Z1558⟩,(R Z2611 u118 118),(R Z4954 u36 36)⟩,⟨⟨Z881,(R (R Z5789 u107 107) u109 109),Z881,Z881⟩,⟨Z1762,(R (R Z7846 u104 104) u116 116),Z1762,Z1762⟩,(R u57 Z2945 57),(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z917,Z917⟩,(R (R Z1867 u104 104) u116 116),(R u57 Z3022 57)⟩,⟨⟨Z289,(R (R Z5402 u63 63) u127 127),Z289,Z289⟩,⟨Z1184,Z6282,Z1184,Z1184⟩,(R u57 Z2097 57),Z3422⟩,⟨⟨Z472,(R (R Z5507 u63 63) u127 127),Z472,Z472⟩,⟨Z1388,(R (R Z6846 u28 28) u116 116),Z1388,Z1388⟩,(R Z2426 u63 63),Z3818⟩,⟨⟨(R u7 Z710 7),(R Z5718 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u80 80),(R Z7568 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2664 u116 116),(R (R (R Z5001 u36 36) u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5318 u107 107),Z35,Z35⟩,⟨(R u84 Z1002 84),Z5840,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1924,Z3120⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z5441,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1232 u87 87),Z6450,(R Z1232 u87 87),(R Z1232 u87 87)⟩,Z2171,Z3491⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5642 u63 63) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u76 Z1432 76),Z6898,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2481,(R Z4474 u36 36)⟩,⟨⟨Z761,(R (R (R Z5749 u63 63) u117 117) u127 127),Z761,Z761⟩,⟨(R u65 Z1704 65),(R (R Z7650 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2828,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5360 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R (R Z5862 u63 63) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z1975 u118 118),(R Z3315 u127 127)⟩,⟨⟨(R u7 Z342 7),(R Z5464 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6590,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2242,Z3613⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5673 u36 36) u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7077 u80 80) u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u121 Z2542 121),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5773 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z7763 u28 28),Z1750,Z1750⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5381 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1124 u118 118),Z6002,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u71 Z2021 71),Z3359⟩,⟨⟨(R u65 Z424 65),Z5488,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z6718,Z1368,Z1368⟩,(R u76 Z2287 76),Z3692⟩,⟨⟨Z654,(R Z5693 u36 36),Z654,Z654⟩,⟨Z1585,(R Z7322 u28 28),Z1585,Z1585⟩,Z2620,(R Z4958 u109 109)⟩,⟨⟨(R Z887 u20 20),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z1787 u3 3) u36 36),(R u121 Z2949 121),(R (R Z5249 u36 36) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5301,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z941 u3 3) u20 20),(R Z5817 u109 109),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,Z1871,(R u121 Z3046 121)⟩,⟨⟨Z293,(R (R Z5407 u63 63) u127 127),Z293,Z293⟩,⟨Z1202,(R Z6338 u80 80),Z1202,Z1202⟩,Z2105,Z3430⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5597 u36 36) u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1392,(R Z6886 u80 80),Z1392,Z1392⟩,(R (R Z2451 u109 109) u127 127),Z3825⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z7590 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2677,Z5015⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1937,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z327 71),(R Z5447 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),Z6506,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2185,Z3503⟩,⟨⟨(R u76 Z525 76),(R Z5656 u36 36),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z6936 u28 28) u80 80),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R Z2503 u80 80),(R (R Z4498 u36 36) u117 117)⟩,⟨⟨(R Z779 u12 12),(R Z5754 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1720,(R Z7735 u28 28),Z1720,Z1720⟩,Z2857,Z5040⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5364 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5869 u117 117),Z1079,Z1079⟩,(R u7 Z1984 7),Z3321⟩,⟨⟨(R u71 Z363 71),(R Z5469 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,(R Z6654 u104 104),Z1322,Z1322⟩,Z2254,Z3641⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5677 u36 36) u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z7128 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2564,Z4922⟩,⟨⟨(R u65 Z851 65),(R (R Z5778 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R (R Z7768 u28 28) u116 116),Z1754,Z1754⟩,(R (R (R Z2925 u104 104) u116 116) u118 118),Z5206⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5387 u107 107),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1128 u118 118),Z6018,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2044,Z3376⟩,⟨⟨(R u65 Z431 65),Z5492,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z6730,Z1373,Z1373⟩,Z2313,Z3725⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5698 u36 36) u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,(R (R Z7444 u28 28) u80 80),Z1614,Z1614⟩,(R Z2635 u179 179),Z4963⟩,⟨⟨Z897,(R Z5799 u107 107),Z897,Z897⟩,Z1794,(R u121 Z2956 121),(R Z5259 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5308 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5826 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1893,Z3071⟩,⟨⟨(R Z297 u69 69),(R Z5413 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1207 u20 20),(R Z6382 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2136,Z3446⟩,⟨⟨(R u76 Z482 76),(R Z5613 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1424,Z6890,Z1424,Z1424⟩,Z2459,Z4306⟩,⟨⟨(R u7 Z725 7),(R (R Z5737 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z7594 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2735,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5326 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5852 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z1955,(R u126 Z3209 126)⟩,⟨⟨Z334,(R Z5452 u36 36),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z6526 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2194,Z3521⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5662 u36 36) u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1475 93),(R Z6980 u116 116),(R u93 Z1475 93),(R u93 Z1475 93)⟩,Z2507,Z4579⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1734 u36 36),(R Z7745 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2876 u87 87) u127 127),Z5044⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5373 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5962,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u7 Z1992 7),Z3326⟩,⟨⟨(R u1 Z389 1),(R Z5474 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,(R (R Z6682 u104 104) u116 116),Z1339,Z1339⟩,Z2279,Z3647⟩,⟨⟨Z621,(R (R Z5682 u36 36) u109 109),Z621,Z621⟩,⟨(R u126 Z1544 126),(R Z7158 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4937⟩,⟨⟨Z859,(R (R (R Z5785 u63 63) u117 117) u127 127),Z859,Z859⟩,⟨Z1758,(R Z7830 u116 116),Z1758,Z1758⟩,(R (R (R Z2930 u104 104) u116 116) u118 118),Z5216⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5391 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z6054,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2053 u36 36),Z3384⟩,⟨⟨Z450,Z5497,Z450,Z450⟩,⟨Z1377,Z6795,Z1377,Z1377⟩,(R u126 Z2386 126),Z3754⟩,⟨⟨(R Z699 u80 80),(R (R (R (R Z5704 u36 36) u63 63) u117 117) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7465 u80 80),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2656,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z5804 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1815 u107 107),(R u121 Z2963 121),(R Z5273 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R Z5809 u107 107),Z909,Z909⟩,Z1853,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z270,(R Z5399 u117 117),Z270,Z270⟩,⟨(R u7 Z1148 7),Z6190,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2086 57),Z3412⟩,⟨⟨(R u76 Z467 76),(R Z5503 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1385,(R Z6842 u28 28),Z1385,Z1385⟩,(R u126 Z2394 126),Z3795⟩,⟨⟨(R Z704 u80 80),Z5710,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1653 u80 80),(R Z7491 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2661 u116 116),(R Z4997 u36 36)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5315 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z314 7),Z5433,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1225 84),(R Z6410 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3472⟩,⟨⟨Z491,Z5636,Z491,Z491⟩,⟨(R u84 Z1429 84),Z6895,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4350⟩,⟨⟨(R u71 Z749 71),Z5744,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z7631,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5026 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5356 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1030,Z1030⟩,(R Z1972 u104 104),(R u126 Z3304 126)⟩,⟨⟨(R u7 Z339 7),Z5459,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6558 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2207,Z3550⟩,⟨⟨(R u76 Z587 76),(R Z5669 u36 36),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7027 u104 104),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u57 Z2524 57),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R u1 Z825 1),Z5769,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,(R (R Z7754 u28 28) u104 104),Z1744,Z1744⟩,Z2888,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R Z5378 u117 117),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36)⟩,⟨Z1108,(R Z5990 u28 28),Z1108,Z1108⟩,(R u71 Z2016 71),Z3353⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R Z6710 u116 116),Z1361,Z1361⟩,(R u76 Z2284 76),Z3689⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5690 u36 36),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1559,(R (R Z7255 u28 28) u116 116),Z1559,Z1559⟩,(R (R Z2612 u116 116) u118 118),Z4955⟩,⟨⟨Z882,(R (R Z5790 u107 107) u109 109),Z882,Z882⟩,⟨Z1763,(R Z7849 u116 116),Z1763,Z1763⟩,(R u57 Z2946 57),Z5245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5294 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z5814 u107 107),Z935,Z935⟩,(R Z1868 u116 116),(R u57 Z3032 57)⟩,⟨⟨Z290,Z5403,Z290,Z290⟩,⟨Z1191,(R Z6298 u80 80),Z1191,Z1191⟩,(R u57 Z2099 57),Z3425⟩,⟨⟨Z473,(R (R Z5508 u63 63) u127 127),Z473,Z473⟩,⟨Z1389,(R Z6847 u28 28),Z1389,Z1389⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3821⟩,⟨⟨(R u7 Z713 7),(R Z5719 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z7578 u28 28),Z1659,Z1659⟩,Z2667,Z5002⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5319 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z5841,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1925,(R Z3121 u116 116)⟩,⟨⟨(R u71 Z319 71),(R (R Z5442 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z6474 u104 104),Z1235,Z1235⟩,Z2177,Z3498⟩,⟨⟨(R Z519 u3 3),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6899 u116 116),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2486,(R (R Z4478 u36 36) u107 107)⟩,⟨⟨Z768,Z5750,Z768,Z768⟩,⟨Z1706,(R Z7651 u28 28),Z1706,Z1706⟩,Z2829,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5361 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R (R Z1976 u104 104) u118 118),Z3317⟩,⟨⟨(R u7 Z343 7),Z5466,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6634 u104 104),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2243,Z3632⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5674 u36 36) u107 107),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7078 u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u121 Z2547 121),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z5774,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,(R (R Z7764 u28 28) u116 116),Z1751,Z1751⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5382 u107 107) u109 109),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1125 u118 118),Z6006,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u71 Z2022 71),Z3372⟩,⟨⟨(R u65 Z427 65),Z5489,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z6719,Z1369,Z1369⟩,(R u76 Z2288 76),Z3694⟩,⟨⟨Z657,(R (R Z5694 u36 36) u117 117),Z657,Z657⟩,⟨(R u93 Z1591 93),(R Z7353 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2623,Z4960⟩,⟨⟨(R u84 Z891 84),(R Z5796 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z1788 u3 3) u36 36),(R u121 Z2951 121),(R Z5251 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5302 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z5820 u109 109),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z1877,(R u121 Z3048 121)⟩,⟨⟨(R Z294 u69 69),Z5409,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1203 u20 20),(R (R Z6342 u80 80) u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2117 121),Z3441⟩,⟨⟨(R u76 Z479 76),Z5606,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1421,Z6887,Z1421,Z1421⟩,(R (R Z2452 u107 107) u127 127),Z3854⟩,⟨⟨(R u7 Z720 7),(R Z5730 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z7591 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2689 u20 20) u36 36),(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5323 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u126 Z3203 126)⟩,⟨⟨(R u71 Z329 71),(R Z5448 u36 36),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),Z6510,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2186,Z3505⟩,⟨⟨Z531,(R Z5658 u36 36),Z531,Z531⟩,⟨(R u84 Z1438 84),(R Z6957 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2504 u80 80) u104 104),(R (R (R Z4510 u36 36) u63 63) u127 127)⟩,⟨⟨(R Z780 u12 12),(R Z5756 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1729,(R Z7738 u28 28),Z1729,Z1729⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5367,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1082,Z1082⟩,(R u7 Z1986 7),Z3322⟩,⟨⟨(R u71 Z366 71),Z5470,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1336,Z6662,Z1336,Z1336⟩,(R (R Z2264 u12 12) u36 36),Z3642⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5678 u36 36) u107 107),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 Z1539 126),(R (R Z7132 u28 28) u104 104),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2576,(R Z4925 u36 36)⟩,⟨⟨(R u65 Z853 65),Z5780,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z7791,Z1755,Z1755⟩,(R (R Z2926 u116 116) u118 118),(R Z5210 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5388 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6022 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2046,Z3378⟩,⟨⟨Z436,(R (R Z5493 u63 63) u127 127),Z436,Z436⟩,⟨Z1374,(R (R Z6783 u28 28) u80 80),Z1374,Z1374⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3726⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5699 u36 36),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7452 u28 28) u80 80),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2651,Z4964⟩,⟨⟨Z899,(R (R (R Z5801 u63 63) u107 107) u127 127),Z899,Z899⟩,Z1797,(R u121 Z2957 121),(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1894,Z3079⟩,⟨⟨(R Z298 u69 69),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1219 84),Z6386,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2140,Z3447⟩,⟨⟨Z483,Z5615,Z483,Z483⟩,⟨(R u84 Z1425 84),(R Z6891 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2461,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),Z5738,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R Z7595 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2738,(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5853 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z1957,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5453 u36 36) u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6530,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2196,Z3524⟩,⟨⟨(R u76 Z576 76),(R (R Z5663 u36 36) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1484 93),(R Z6990 u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u57 Z2509 57),Z4582⟩,⟨⟨Z811,(R Z5761 u109 109),Z811,Z811⟩,⟨(R Z1735 u36 36),(R (R Z7746 u28 28) u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z5045⟩⟩,⟨⟨⟨Z141,(R Z5374 u109 109),Z141,Z141⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5970 u80 80),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u7 Z1993 7),Z3327⟩,⟨⟨(R u1 Z392 1),(R Z5475 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,(R Z6686 u104 104),Z1340,Z1340⟩,Z2280,Z3649⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z5686 u36 36) u63 63) u109 109) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1545 126),(R Z7164 u104 104),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2596,Z4941⟩,⟨⟨Z864,Z5786,Z864,Z864⟩,⟨Z1759,Z7831,Z1759,Z1759⟩,(R u57 Z2939 57),(R Z5218 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5395 u109 109),Z247,Z247⟩,⟨(R u7 Z1141 7),Z6058,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2054,Z3385⟩,⟨⟨Z457,(R (R Z5498 u63 63) u127 127),Z457,Z457⟩,⟨Z1378,(R Z6808 u28 28),Z1378,Z1378⟩,(R u126 Z2388 126),Z3756⟩,⟨⟨(R Z700 u80 80),(R Z5705 u36 36),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1634,(R (R (R Z7481 u80 80) u104 104) u116 116),Z1634,Z1634⟩,Z2657,(R Z4991 u36 36)⟩,⟨⟨(R u84 Z904 84),(R Z5805 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1816 u107 107),(R (R u121 Z2964 121) u125 125),Z5274⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25367 ok25367)
